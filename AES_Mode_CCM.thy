theory AES_Mode_CCM
  imports AES_Mode_CBC_MAC
begin

unbundle bit_operations_syntax

subsection \<open>Counter with CBC-MAC (CCM)\<close>

text \<open>\<^latex>\<open>\label{sec:mode-ccm}\<close>\<^latex>\<open>\texttt{CCM}\<close> \<^citep>\<open>"SP800-38C"\<close>, proposed by \<^citet>\<open>WHF03\<close>, authenticates
  the formatted nonce, associated data and payload with \<^latex>\<open>\texttt{CBC-MAC}\<close>, then encrypts the
  payload and the tag in counter mode, with one key for both. The formatting of Appendix A of the
  recommendation makes
  the \<^latex>\<open>\texttt{CBC-MAC}\<close> inputs prefix-free, and keeps them apart from the counter blocks
  \<^citep>\<open>\<open>Section 5.4\<close> in "SP800-38C"\<close>. This is the MAC-then-encrypt order, which is not
  secure for every combination of an encryption scheme and a MAC
  (\<^latex>\<open>Section~\ref{sec:notions}\<close>). \<^latex>\<open>\texttt{CCM}\<close> avoids the problem by its specific
  choices: the encryption is \<^latex>\<open>\texttt{CTR}\<close>, which has no padding to check, the nonce enters
  every cipher input, and the formatting separates the inputs of the MAC from the counter
  blocks. \<^citet>\<open>Jon02\<close> proved \<^latex>\<open>\texttt{CCM}\<close> secure, and
  \<^latex>\<open>Section~\ref{sec:ccm}\<close> proves it \<^latex>\<open>\texttt{IND-CPA}\<close> and
  \<^latex>\<open>\texttt{INT-CTXT}\<close>.

  Parameters: the tag length @{text t} in bytes (@{text "4, 6, \<dots>, 16"}) and the nonce @{text N} of 7
  to 13 bytes. The length field of the payload then has @{text "15 - |N|"} bytes, and the
  payload has fewer than @{text "2\<^sup>8\<^sup>(\<^sup>1\<^sup>5\<^sup>-\<^sup>|\<^sup>N\<^sup>|\<^sup>)"} bytes. The nonce must not repeat under one
  key \<^citep>\<open>\<open>Section 5.3\<close> in "SP800-38C"\<close>. A short tag is a trade-off: a forgery
  attempt succeeds with probability about @{text "1/2\<^sup>8\<^sup>t"}, the last term of
  @{text ccm_int_ctxt} (\<^latex>\<open>Section~\ref{sec:ccm}\<close>), so 4-byte tags give
  @{text "1/2\<^sup>3\<^sup>2"} per attempt. The \<^citet>\<open>\<open>Section 3.1.2\<close> in BSI26\<close> recommends
  tags of at least 96 bits, that is, @{text "t \<ge> 12"}.\<close>

definition ccm_valid :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_valid t N A P \<longleftrightarrow>
     t \<in> {4, 6, 8, 10, 12, 14, 16} \<and> length N \<in> {7..13} \<and>
     length P < 2 ^ (8 * (15 - length N)) \<and> length A < 2 ^ 64"


subsubsection \<open>Formatting\<close>

text \<open>The first block @{text "B\<^sub>0"}: a flags byte, the nonce and the payload length
  \<^citep>\<open>\<open>Appendix A.2.1\<close> in "SP800-38C"\<close>.\<close>

definition ccm_b0 :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "ccm_b0 t N A P =
     (let q = 15 - length N
      in of_nat ((if A = [] then 0 else 64) + 8 * ((t - 2) div 2) + (q - 1)) # N @
         be_bytes q (length P))"

text \<open>The associated data, preceded by an encoding of its length
  \<^citep>\<open>\<open>Appendix A.2.2\<close> in "SP800-38C"\<close>.\<close>

definition ccm_encode_ad :: "byte list \<Rightarrow> byte list" where
  "ccm_encode_ad A =
     (if A = [] then []
      else if length A < 2 ^ 16 - 2 ^ 8 then be_bytes 2 (length A) @ A
      else if length A < 2 ^ 32 then [0xFF, 0xFE] @ be_bytes 4 (length A) @ A
      else [0xFF, 0xFF] @ be_bytes 8 (length A) @ A)"

definition zero_pad :: "byte list \<Rightarrow> byte list" where
  "zero_pad xs = xs @ replicate ((16 - length xs mod 16) mod 16) 0"

text \<open>The formatted input @{text B} of the \<^latex>\<open>\texttt{CBC-MAC}\<close> \<^citep>\<open>\<open>Appendix A.2.3\<close> in "SP800-38C"\<close>.\<close>

definition ccm_format :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "ccm_format t N A P = ccm_b0 t N A P @ zero_pad (ccm_encode_ad A) @ zero_pad P"

text \<open>Counter block @{text i}: a flags byte, the nonce and @{text i}
  \<^citep>\<open>\<open>Appendix A.3\<close> in "SP800-38C"\<close>.\<close>

definition ccm_counter :: "byte list \<Rightarrow> nat \<Rightarrow> block" where
  "ccm_counter N i = (let q = 15 - length N in of_bytes (of_nat (q - 1) # N @ be_bytes q i))"


subsubsection \<open>Encryption and Decryption\<close>

text \<open>The tag is the leading @{text t} bytes of the \<^latex>\<open>\texttt{CBC-MAC}\<close> of @{text B}; the payload is
  encrypted with the counter blocks @{text "1, 2, \<dots>"} and the tag with counter block 0.\<close>

definition ccm_tag :: "nat \<Rightarrow> (block \<Rightarrow> block) \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "ccm_tag t E N A P = take t (bytes_of_block (cbc_mac E (blocks_of (ccm_format t N A P))))"

definition ccm_keystream :: "(block \<Rightarrow> block) \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> byte list" where
  "ccm_keystream E N len =
     concat (map (\<lambda>i. bytes_of_block (E (ccm_counter N i))) [1..<(len + 15) div 16 + 1])"

definition ccm_encrypt ::
    "nat \<Rightarrow> (block \<Rightarrow> block) \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "ccm_encrypt t E N A P =
     xor_bytes P (ccm_keystream E N (length P)) @
     xor_bytes (ccm_tag t E N A P) (bytes_of_block (E (ccm_counter N 0)))"

text \<open>Decryption recovers the payload and the tag, and returns the payload only if the tag
  matches. A ciphertext shorter than the tag is rejected.\<close>

definition ccm_decrypt ::
    "nat \<Rightarrow> (block \<Rightarrow> block) \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list option" where
  "ccm_decrypt t E N A C =
     (if length C < t then None
      else
        let p = length C - t;
            P = xor_bytes (take p C) (ccm_keystream E N p);
            T = xor_bytes (drop p C) (bytes_of_block (E (ccm_counter N 0)))
        in if ccm_tag t E N A P = T then Some P else None)"

definition ccm :: "nat \<Rightarrow> (block, byte list, byte list) aead_mode" (\<open>\<C>\<C>\<M>\<close>) where
  "\<C>\<C>\<M> t = AEAD_Mode (ccm_encrypt t) (\<lambda>E D. ccm_decrypt t E)"


subsubsection \<open>Correctness\<close>

text \<open>The keystream covers the payload, and a tag of at most one block keeps its length.\<close>

lemma length_ccm_keystream: "len \<le> length (ccm_keystream E N len)"
proof -
  have "length (ccm_keystream E N len) = (len + 15) div 16 * 16"
    by (simp add: ccm_keystream_def length_concat comp_def sum_list_triv)
  moreover have "len \<le> (len + 15) div 16 * 16"
    using div_mult_mod_eq[of "len + 15" 16] mod_less_divisor[of 16 "len + 15"] by linarith
  ultimately show ?thesis
    by simp
qed

lemma length_ccm_tag: "t \<le> 16 \<Longrightarrow> length (ccm_tag t E N A P) = t"
  by (simp add: ccm_tag_def)

text \<open>Decryption splits the ciphertext at the payload length, removes both keystreams, and
  recomputes the same tag. Correctness needs only @{text "t \<le> 16"}; the restrictions of
  @{const ccm_valid} matter for security, not for correctness.\<close>

theorem ccm_decrypt_encrypt:
  assumes "t \<le> 16"
  shows "ccm_decrypt t E N A (ccm_encrypt t E N A P) = Some P"
proof -
  have "length P \<le> length (ccm_keystream E N (length P))"
    by (rule length_ccm_keystream)
  moreover have "length (ccm_tag t E N A P) = t"
    using assms by (rule length_ccm_tag)
  ultimately show ?thesis
    using assms by (simp add: ccm_decrypt_def ccm_encrypt_def Let_def)
qed

theorem aead_correct_ccm: "t \<le> 16 \<Longrightarrow> aead_correct_on (\<lambda>_ _ _. True) (\<C>\<C>\<M> t)"
  by (simp add: aead_correct_on_def ccm_def ccm_decrypt_encrypt)

abbreviation aes_ccm_encrypt ::
    "nat \<Rightarrow> 'k::len word \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "aes_ccm_encrypt t \<equiv> aes_aead_encrypt (\<C>\<C>\<M> t)"

abbreviation aes_ccm_decrypt ::
    "nat \<Rightarrow> 'k::len word \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list option" where
  "aes_ccm_decrypt t \<equiv> aes_aead_decrypt (\<C>\<C>\<M> t)"

corollary aes_ccm_decrypt_encrypt:
  "t \<le> 16 \<Longrightarrow> aes_ccm_decrypt t key N A (aes_ccm_encrypt t key N A P) = Some P"
  by (rule aes_aead_decrypt_encrypt[OF aead_correct_ccm]) simp_all

end
