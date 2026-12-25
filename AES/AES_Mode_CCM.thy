subsection \<open>Counter with CBC-MAC (CCM)\<close>

text \<open>\<^latex>\<open>\label{sec:mode-ccm}\<close>\<^latex>\<open>\texttt{CCM}\<close> \<^citep>\<open>"SP800-38C"\<close> was proposed by
  \<^citet>\<open>WHF03\<close>. It authenticates the formatted nonce, associated data and payload with
  \<^latex>\<open>\texttt{CBC-MAC}\<close>. Next, it encrypts the payload and the tag in counter mode. It uses one
  key for \<^latex>\<open>\texttt{CBC-MAC}\<close> and for \<^latex>\<open>\texttt{CTR}\<close>. The recommendation calls the
  message of the AEAD mode the payload.

  The formatting function of Appendix A of the recommendation makes the \<^latex>\<open>\texttt{CBC-MAC}\<close>
  inputs prefix-free. It also makes the first block of each input differ from every counter block
  \<^citep>\<open>\<open>Section 5.4\<close> in "SP800-38C"\<close>. The recommendation gives this function as an example
  and permits other formatting functions. The formalization uses the function of Appendix A.

  \<^latex>\<open>\texttt{CCM}\<close> has the MAC-then-encrypt order, which is not secure for every combination
  of an encryption scheme and a MAC (\<^latex>\<open>Section~\ref{sec:notions}\<close>). The proof in
  \<^latex>\<open>Section~\ref{sec:ccm}\<close> uses four properties of \<^latex>\<open>\texttt{CCM}\<close> with valid
  parameters:
    \<^item> the encryption is \<^latex>\<open>\texttt{CTR}\<close>, which has no padding to check;
    \<^item> the nonce is part of the first block of the \<^latex>\<open>\texttt{CBC-MAC}\<close> input and of every
      counter block, so these cipher inputs differ for different nonces;
    \<^item> the formatted inputs of the \<^latex>\<open>\texttt{CBC-MAC}\<close> are prefix-free;
    \<^item> the first block of such an input differs from every counter block.

  \<^citet>\<open>Jon02\<close> proved \<^latex>\<open>\texttt{CCM}\<close> secure. \<^latex>\<open>Section~\ref{sec:ccm}\<close> proves it
  \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close>.

  The parameters are the tag length @{text t} in bytes (@{text "4, 6, \<dots>, 16"}) and the nonce
  @{text N} of 7 to 13 bytes. The length field of the payload has @{text "15 - |N|"} bytes.
  Therefore the payload has fewer than @{text "2\<^sup>8\<^sup>(\<^sup>1\<^sup>5\<^sup>-\<^sup>|\<^sup>N\<^sup>|\<^sup>)"} bytes. The associated data has
  fewer than @{text "2\<^sup>6\<^sup>4"} bytes. The nonce must not repeat under one key
  \<^citep>\<open>\<open>Section 5.3\<close> in "SP800-38C"\<close>. The recommendation also limits the number of cipher
  invocations under one key to @{text "2\<^sup>6\<^sup>1"} \<^citep>\<open>\<open>Section 5.1\<close> in "SP800-38C"\<close>, and
  the games do not enforce this limit (\<^latex>\<open>Section~\ref{sec:limitations}\<close>).

  A short tag is a trade-off. A forgery attempt succeeds with probability about
  @{text "1/2\<^sup>8\<^sup>t"}. This is the last term of @{text ccm_int_ctxt}
  (\<^latex>\<open>Section~\ref{sec:ccm}\<close>). Therefore 4-byte tags give @{text "1/2\<^sup>3\<^sup>2"} per
  attempt. The \<^citet>\<open>\<open>Section 3.1.2\<close> in BSI26\<close> recommends tags
  of at least 96 bits, that is, @{text "t \<ge> 12"}.\<close>

theory AES_Mode_CCM
  imports AES_Mode_CBC_MAC
begin \<comment> \<open>begin-theory \<open>AES_Mode_CCM\<close>\<close>

unbundle bit_operations_syntax

definition ccm_valid :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_valid t N A P \<longleftrightarrow>
     t \<in> {4, 6, 8, 10, 12, 14, 16} \<and> length N \<in> {7..13} \<and>
     length P < 2 ^ (8 * (15 - length N)) \<and> length A < 2 ^ 64"


subsubsection \<open>Formatting\<close>

text \<open>The first block @{text "B\<^sub>0"} holds a flags byte, the nonce and the payload length
  \<^citep>\<open>\<open>Appendix A.2.1\<close> in "SP800-38C"\<close>. The length field has @{text "w = 15 - |N|"}
  bytes. The recommendation names this number @{text q}. In this document, @{text q} is the
  number of queries.\<close>

definition ccm_b0 :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "ccm_b0 t N A P =
     (let w = 15 - length N
      in of_nat ((if A = [] then 0 else 64) + 8 * ((t - 2) div 2) + (w - 1)) # N @
         be_bytes w (length P))"

text \<open>The associated data follows, preceded by an encoding of its length
  \<^citep>\<open>\<open>Appendix A.2.2\<close> in "SP800-38C"\<close>.\<close>

definition ccm_encode_ad :: "byte list \<Rightarrow> byte list" where
  "ccm_encode_ad A =
     (if A = [] then []
      else if length A < 2 ^ 16 - 2 ^ 8 then be_bytes 2 (length A) @ A
      else if length A < 2 ^ 32 then [0xFF, 0xFE] @ be_bytes 4 (length A) @ A
      else [0xFF, 0xFF] @ be_bytes 8 (length A) @ A)"

definition zero_pad :: "byte list \<Rightarrow> byte list" where
  "zero_pad xs = xs @ replicate ((16 - length xs mod 16) mod 16) 0"

text \<open>The formatted input @{text B} of the \<^latex>\<open>\texttt{CBC-MAC}\<close> is @{text "B\<^sub>0"}, the encoded
  associated data and the payload \<^citep>\<open>\<open>Appendix A.2\<close> in "SP800-38C"\<close>. Zero bytes fill the
  last block of the associated data and the last block of the payload.\<close>

definition ccm_format :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "ccm_format t N A P = ccm_b0 t N A P @ zero_pad (ccm_encode_ad A) @ zero_pad P"

text \<open>Counter block @{text i} holds a flags byte, the nonce and the number @{text i}
  \<^citep>\<open>\<open>Appendix A.3\<close> in "SP800-38C"\<close>.\<close>

definition ccm_counter :: "byte list \<Rightarrow> nat \<Rightarrow> block" where
  "ccm_counter N i = (let w = 15 - length N in of_bytes (of_nat (w - 1) # N @ be_bytes w i))"


subsubsection \<open>Encryption and Decryption\<close>

text \<open>The tag is the leading @{text t} bytes of the \<^latex>\<open>\texttt{CBC-MAC}\<close> of @{text B}. The payload is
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

text \<open>Decryption recovers the payload and the tag. It returns the payload only if
  @{const ccm_valid} holds for the payload and the tag matches. A ciphertext shorter than the tag
  is rejected.

  The check of @{const ccm_valid} is step 7 of the decryption process of the recommendation
  \<^citep>\<open>\<open>Section 6.2\<close> in "SP800-38C"\<close>. The check also covers the length of the tag, which is
  a prerequisite in the recommendation. Therefore decryption accepts no ciphertext for a tag
  length that is not valid.

  The definition differs from the recommendation in one step. Step 1 of the recommendation also
  rejects a ciphertext that has the length of the tag. The definition does not reject such a
  ciphertext at this step. If the parameters are valid and the tag matches, decryption returns
  the empty payload. A footnote in Section 5.3 of the recommendation permits the empty payload,
  and theorem @{text ccm_decrypt_encrypt} holds for it. Thus step 1 of the recommendation rejects
  a ciphertext that its own encryption process gives.

  The definition of encryption makes no check. Section 6.1 of the recommendation requires a
  valid nonce, valid associated data and a valid payload as inputs. The games of
  \<^latex>\<open>Section~\ref{sec:ccm}\<close> answer only the encryption queries that satisfy
  @{const ccm_valid}.\<close>

definition ccm_decrypt ::
    "nat \<Rightarrow> (block \<Rightarrow> block) \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list option" where
  "ccm_decrypt t E N A C =
     (if length C < t then None
      else
        let p = length C - t;
            P = xor_bytes (take p C) (ccm_keystream E N p);
            T = xor_bytes (drop p C) (bytes_of_block (E (ccm_counter N 0)))
        in if ccm_valid t N A P \<and> ccm_tag t E N A P = T then Some P else None)"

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
  recomputes the same tag. Correctness holds for the inputs that satisfy @{const ccm_valid}.\<close>

theorem ccm_decrypt_encrypt:
  assumes "ccm_valid t N A P"
  shows "ccm_decrypt t E N A (ccm_encrypt t E N A P) = Some P"
proof -
  have "t \<le> 16"
    using assms by (auto simp add: ccm_valid_def)
  have "length P \<le> length (ccm_keystream E N (length P))"
    by (rule length_ccm_keystream)
  moreover have "length (ccm_tag t E N A P) = t"
    using \<open>t \<le> 16\<close> by (rule length_ccm_tag)
  ultimately show ?thesis
    using assms \<open>t \<le> 16\<close> by (simp add: ccm_decrypt_def ccm_encrypt_def Let_def)
qed

theorem aead_correct_ccm: "aead_correct_on (ccm_valid t) (\<C>\<C>\<M> t)"
  by (simp add: aead_correct_on_def ccm_def ccm_decrypt_encrypt)

text \<open>Decryption returns only payloads that satisfy @{const ccm_valid}. If it returns a payload,
  then the ciphertext is @{text t} bytes longer than the payload.\<close>

lemma ccm_decrypt_valid:
  assumes "ccm_decrypt t E N A C = Some P"
  shows "ccm_valid t N A P" and "length C = length P + t"
proof -
  have h: "\<not> length C < t"
    "P = xor_bytes (take (length C - t) C) (ccm_keystream E N (length C - t))"
    "ccm_valid t N A P"
    using assms by (auto simp add: ccm_decrypt_def Let_def split: if_splits)
  show "ccm_valid t N A P"
    by (rule h(3))
  have "length C - t \<le> length (ccm_keystream E N (length C - t))"
    by (rule length_ccm_keystream)
  then have "length P = length C - t"
    using h(2) by simp
  then show "length C = length P + t"
    using h(1) by simp
qed

text \<open>The converse of correctness holds for every cipher. If decryption of a ciphertext returns a
  payload, then encryption of this payload with the same tag length, nonce and associated data
  gives this ciphertext. Thus decryption accepts only the ciphertexts that encryption gives. The
  theorem needs no assumption on the parameters, because decryption checks them. Decryption removes
  the keystreams from the encrypted payload and from the encrypted tag, and it checks the tag.
  Encryption adds the same keystreams again.\<close>

theorem ccm_encrypt_decrypt:
  assumes "ccm_decrypt t E N A C = Some P"
  shows "ccm_encrypt t E N A P = C"
proof -
  let ?p = "length C - t"
  have h: "\<not> length C < t" "ccm_valid t N A P"
    "P = xor_bytes (take ?p C) (ccm_keystream E N ?p)"
    "ccm_tag t E N A P = xor_bytes (drop ?p C) (bytes_of_block (E (ccm_counter N 0)))"
    using assms by (auto simp add: ccm_decrypt_def Let_def split: if_splits)
  have "t \<le> 16"
    using h(2) by (auto simp add: ccm_valid_def)
  have ks: "?p \<le> length (ccm_keystream E N ?p)"
    by (rule length_ccm_keystream)
  then have lenP: "length P = ?p"
    using h(3) by simp
  have "xor_bytes P (ccm_keystream E N (length P)) = take ?p C"
    unfolding lenP h(3) using ks by simp
  moreover have "xor_bytes (ccm_tag t E N A P) (bytes_of_block (E (ccm_counter N 0))) = drop ?p C"
    unfolding h(4) using h(1) \<open>t \<le> 16\<close> by simp
  ultimately show ?thesis
    by (simp add: ccm_encrypt_def)
qed

abbreviation aes_ccm_encrypt ::
    "nat \<Rightarrow> 'k::len word \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "aes_ccm_encrypt t \<equiv> aes_aead_encrypt (\<C>\<C>\<M> t)"

abbreviation aes_ccm_decrypt ::
    "nat \<Rightarrow> 'k::len word \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list option" where
  "aes_ccm_decrypt t \<equiv> aes_aead_decrypt (\<C>\<C>\<M> t)"

corollary aes_ccm_decrypt_encrypt:
  "ccm_valid t N A P \<Longrightarrow> aes_ccm_decrypt t key N A (aes_ccm_encrypt t key N A P) = Some P"
  by (rule aes_aead_decrypt_encrypt[OF aead_correct_ccm]) simp_all

corollary aes_ccm_encrypt_decrypt:
  "aes_ccm_decrypt t key N A C = Some P \<Longrightarrow> aes_ccm_encrypt t key N A P = C"
  by (simp add: aes_aead_decrypt_def aes_aead_encrypt_def ccm_def ccm_encrypt_decrypt)

end \<comment> \<open>end-theory \<open>AES_Mode_CCM\<close>\<close>
