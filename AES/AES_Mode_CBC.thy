subsection \<open>Cipher Block Chaining (CBC)\<close>

text \<open>\<^latex>\<open>\label{sec:mode-cbc}\<close>\<^latex>\<open>\texttt{CBC}\<close> \<^citep>\<open>\<open>Section 6.2\<close> in "SP800-38A"\<close> XORs each
  plaintext block with the previous ciphertext block before it encrypts the block. The first
  block is XORed with the IV. Thus \<^latex>\<open>\mbox{\<close>@{text "C\<^sub>1 = E(P\<^sub>1 \<oplus> IV)"}\<^latex>\<open>}\<close> and
  \<^latex>\<open>\mbox{\<close>@{text "C\<^sub>j = E(P\<^sub>j \<oplus> C\<^sub>j\<^sub>-\<^sub>1)"}\<^latex>\<open>}\<close>. Decryption inverts each step:
  \<^latex>\<open>\mbox{\<close>@{text "P\<^sub>1 = D(C\<^sub>1) \<oplus> IV"}\<^latex>\<open>}\<close> and
  \<^latex>\<open>\mbox{\<close>@{text "P\<^sub>j = D(C\<^sub>j) \<oplus> C\<^sub>j\<^sub>-\<^sub>1"}\<^latex>\<open>}\<close>. The mode is defined for blocks of any
  length.\<close>

theory AES_Mode_CBC
  imports AES_Modes
begin \<comment> \<open>begin-theory \<open>AES_Mode_CBC\<close>\<close>

unbundle bit_operations_syntax

text \<open>The second argument of the next two functions is the previous ciphertext block, or the IV
  at the start. This block is the chaining value.\<close>

fun cbc_encrypt :: "('a::len word \<Rightarrow> 'a word) \<Rightarrow> 'a word \<Rightarrow> 'a word list \<Rightarrow> 'a word list" where
  "cbc_encrypt E y [] = []"
| "cbc_encrypt E y (p # ps) = (let c = E (p XOR y) in c # cbc_encrypt E c ps)"

fun cbc_decrypt :: "('a::len word \<Rightarrow> 'a word) \<Rightarrow> 'a word \<Rightarrow> 'a word list \<Rightarrow> 'a word list" where
  "cbc_decrypt D y [] = []"
| "cbc_decrypt D y (c # cs) = (D c XOR y) # cbc_decrypt D c cs"

text \<open>The IV is a block. Decryption uses only the inverse cipher.\<close>

definition cbc :: "('a::len word, 'a word) block_mode" ("\<C>\<B>\<C>") where
  "\<C>\<B>\<C> = Block_Mode cbc_encrypt (\<lambda>E D. cbc_decrypt D)"

text \<open>Decryption inverts encryption: block @{text j} decrypts to
  @{text "(P\<^sub>j \<oplus> C\<^sub>j\<^sub>-\<^sub>1) \<oplus> C\<^sub>j\<^sub>-\<^sub>1 = P\<^sub>j"}, and the chaining value is the same
  ciphertext block on both sides.\<close>

lemma cbc_decrypt_encrypt:
  "(\<And>b. D (E b) = b) \<Longrightarrow> cbc_decrypt D y (cbc_encrypt E y ps) = ps"
  by (induct ps arbitrary: y) (simp_all add: Let_def xor.assoc)

theorem mode_correct_cbc: "mode_correct \<C>\<B>\<C>"
  by (simp add: mode_correct_def cbc_def cbc_decrypt_encrypt)

text \<open>The IV must be unpredictable \<^citep>\<open>\<open>Appendix C\<close> in "SP800-38A"\<close>, a condition
  that the \<^citet>\<open>\<open>Section 3.1.2\<close> in BSI26\<close> imposes as well. If the
  adversary knows the next IV, it can choose the next message so that the first cipher input
  repeats an earlier one. Then the adversary sees whether the ciphertext block repeats as well
  \<^citep>\<open>\<open>Section 4.6\<close> in Rog11\<close>. The theorem @{text cbc_ind_cpa}
  (\<^latex>\<open>Section~\ref{sec:cbc}\<close>) therefore samples the IV uniformly.

  \<^latex>\<open>\texttt{CBC}\<close> is malleable. If a difference is XORed into the IV, the same difference is XORed
  into the first block of the decrypted message. The other blocks do not change. Nothing in the mode
  detects the change, so \<^latex>\<open>\texttt{CBC}\<close> is not \<^latex>\<open>\texttt{IND-CCA}\<close>
  \<^citep>\<open>\<open>Sections 4.8 and 4.9\<close> in Rog11\<close>. The padding-oracle attack of \<^citet>\<open>Vau02\<close> exploits this
  malleability.\<close>

lemma cbc_decrypt_xor_iv:
  "cbc_decrypt D (y XOR d) (c # cs) =
     (hd (cbc_decrypt D y (c # cs)) XOR d) # tl (cbc_decrypt D y (c # cs))"
  by (simp add: ac_simps)

abbreviation aes_cbc_encrypt :: "'k::len word \<Rightarrow> block \<Rightarrow> block list \<Rightarrow> block list" where
  "aes_cbc_encrypt \<equiv> aes_mode_encrypt \<C>\<B>\<C>"

abbreviation aes_cbc_decrypt :: "'k::len word \<Rightarrow> block \<Rightarrow> block list \<Rightarrow> block list" where
  "aes_cbc_decrypt \<equiv> aes_mode_decrypt \<C>\<B>\<C>"

corollary aes_cbc_decrypt_encrypt [simp]: "aes_cbc_decrypt key iv (aes_cbc_encrypt key iv ps) = ps"
  by (rule aes_mode_decrypt_encrypt[OF mode_correct_cbc])

end \<comment> \<open>end-theory \<open>AES_Mode_CBC\<close>\<close>
