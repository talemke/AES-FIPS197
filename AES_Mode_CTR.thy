theory AES_Mode_CTR
  imports AES_Modes
begin

unbundle bit_operations_syntax

subsection \<open>Counter Mode (CTR)\<close>

text \<open>\<^latex>\<open>\label{sec:mode-ctr}\<close>\<^latex>\<open>\texttt{CTR}\<close> \<^citep>\<open>\<open>Section 6.5\<close> in "SP800-38A"\<close> XORs the message
  with the encrypted counter blocks @{text "T\<^sub>1, T\<^sub>2, \<dots>"}: @{text "C\<^sub>j = P\<^sub>j \<oplus> E(T\<^sub>j)"}. The
  counter blocks follow the standard incrementing function over the whole block
  \<^citep>\<open>\<open>Appendix B.1\<close> in "SP800-38A"\<close>, so @{text "T\<^sub>j\<^sub>+\<^sub>1 = T\<^sub>j + 1"} modulo the number of blocks,
  @{text "2\<^sup>1\<^sup>2\<^sup>8"} for AES.
  Decryption is the same operation and uses only the forward cipher. Only whole blocks are
  handled; SP 800-38A also allows a final partial block.\<close>

fun ctr_crypt :: "('a::len word \<Rightarrow> 'a word) \<Rightarrow> 'a word \<Rightarrow> 'a word list \<Rightarrow> 'a word list" where
  "ctr_crypt E c0 [] = []"
| "ctr_crypt E c0 (x # xs) = (x XOR E c0) # ctr_crypt E (c0 + 1) xs"

text \<open>The initial value is the first counter block.\<close>

definition ctr :: "('a::len word, 'a word) block_mode" (\<open>\<C>\<T>\<R>\<close>) where
  "\<C>\<T>\<R> = Block_Mode ctr_crypt (\<lambda>E D. ctr_crypt E)"

text \<open>Applying the keystream twice cancels it. This holds for any function @{text E}, not only
  for a permutation.\<close>

lemma ctr_crypt_ctr_crypt: "ctr_crypt E c0 (ctr_crypt E c0 xs) = xs"
  by (induct xs arbitrary: c0) (simp_all add: xor.assoc)

theorem mode_correct_ctr: "mode_correct \<C>\<T>\<R>"
  by (simp add: mode_correct_def ctr_def ctr_crypt_ctr_crypt)

text \<open>The ciphertext is the message XOR a keystream that depends only on the key and the first
  counter block. Two consequences \<^citep>\<open>\<open>Sections 5.1 and 5.6.1\<close> in Rog11\<close>:
    \<^item> \<^latex>\<open>\texttt{CTR}\<close> is malleable. Flipping bits of a ciphertext flips the same bits of the
      decrypted message. An adversary who can ask for the decryption of a modified challenge
      ciphertext learns the message, so \<^latex>\<open>\texttt{CTR}\<close> is not \<^latex>\<open>\texttt{IND-CCA}\<close>.
    \<^item> All counter blocks under one key must be distinct
      \<^citep>\<open>\<open>Section 6.5\<close> in "SP800-38A"\<close>, see also
      \<^citet>\<open>\<open>Section 7.5.3\<close> in Eck18\<close>; the \<^citet>\<open>\<open>Section 3.1.2\<close> in BSI26\<close>
      likewise requires that initialization vectors do not repeat within the lifetime of a
      key. Two messages encrypted with the same counter
      blocks give ciphertexts whose XOR is the XOR of the messages; if one message is known, so
      is the other. With random IVs, overlaps are unlikely, and their probability is the
      collision term of @{text ctr_ind_cpa} (\<^latex>\<open>Section~\ref{sec:ctr}\<close>).\<close>

lemma ctr_crypt_xor:
  "length d = length xs \<Longrightarrow> ctr_crypt E c0 (map2 (XOR) xs d) = map2 (XOR) (ctr_crypt E c0 xs) d"
  by (induct xs arbitrary: c0 d) (auto simp: length_Suc_conv ac_simps)

lemma ctr_crypt_keystream_reuse:
  "length xs = length ys \<Longrightarrow> map2 (XOR) (ctr_crypt E c0 xs) (ctr_crypt E c0 ys) = map2 (XOR) xs ys"
  by (induct xs arbitrary: c0 ys) (auto simp: Suc_length_conv ac_simps)

abbreviation aes_ctr_encrypt :: "'k::len word \<Rightarrow> block \<Rightarrow> block list \<Rightarrow> block list" where
  "aes_ctr_encrypt \<equiv> aes_mode_encrypt \<C>\<T>\<R>"

abbreviation aes_ctr_decrypt :: "'k::len word \<Rightarrow> block \<Rightarrow> block list \<Rightarrow> block list" where
  "aes_ctr_decrypt \<equiv> aes_mode_decrypt \<C>\<T>\<R>"

corollary aes_ctr_decrypt_encrypt [simp]: "aes_ctr_decrypt key c0 (aes_ctr_encrypt key c0 xs) = xs"
  by (rule aes_mode_decrypt_encrypt[OF mode_correct_ctr])

end
