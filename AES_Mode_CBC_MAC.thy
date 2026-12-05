theory AES_Mode_CBC_MAC
  imports AES_Mode_CBC
begin

unbundle bit_operations_syntax

subsection \<open>CBC-MAC\<close>

text \<open>\<^latex>\<open>\label{sec:mode-cbc-mac}\<close>The \<^latex>\<open>\texttt{CBC-MAC}\<close> of the blocks
  @{text "M\<^sub>1, \<dots>, M\<^sub>n"} chains them as \<^latex>\<open>\texttt{CBC}\<close> does from the zero IV:
  @{text "Y\<^sub>0 = 0"}, @{text "Y\<^sub>j = E(M\<^sub>j \<oplus> Y\<^sub>j\<^sub>-\<^sub>1)"}, and the tag is @{text "Y\<^sub>n"}.
  This is MAC Algorithm 1 of \<^citet>\<open>ISO9797\<close>, without padding. It is a secure MAC only on
  messages of one fixed number of blocks \<^citep>\<open>BKR00\<close>, or on a prefix-free set of
  messages \<^citep>\<open>PR00\<close>. On messages of different lengths it can be forged: from the tag
  @{text t} of a one-block message @{text M}, the tag of the two-block message
  @{text "M, M \<oplus> t"} is again @{text t} \<^citep>\<open>\<open>Section 7.8\<close> in Rog11\<close>. Lemma
  @{text cbc_mac_splice} below verifies this forgery.\<close>

definition cbc_mac :: "('a::len word \<Rightarrow> 'a word) \<Rightarrow> 'a word list \<Rightarrow> 'a word" where
  "cbc_mac E ms = fold (\<lambda>m y. E (m XOR y)) ms 0"

definition cbc_mac_mode :: "('a::len word, 'a word list, 'a word) mac_mode"
    (\<open>\<C>\<B>\<C>\<M>\<A>\<C>\<close>) where
  "\<C>\<B>\<C>\<M>\<A>\<C> = MAC_Mode cbc_mac"

text \<open>The tag is the last block of the \<^latex>\<open>\texttt{CBC}\<close> encryption under the zero IV.\<close>

lemma cbc_encrypt_eq_Nil_iff [simp]: "cbc_encrypt E y ps = [] \<longleftrightarrow> ps = []"
  by (cases ps) (simp_all add: Let_def)

lemma fold_cbc_encrypt:
  "fold (\<lambda>m y. E (m XOR y)) ps y = (if ps = [] then y else last (cbc_encrypt E y ps))"
  by (induct ps arbitrary: y) (simp_all add: Let_def)

theorem cbc_mac_eq_last_cbc_encrypt:
  "ms \<noteq> [] \<Longrightarrow> cbc_mac E ms = last (cbc_encrypt E 0 ms)"
  by (simp add: cbc_mac_def fold_cbc_encrypt)

text \<open>Correctness: verification accepts the honestly computed tag.\<close>

corollary mac_verify_cbc_mac: "mac_verify \<C>\<B>\<C>\<M>\<A>\<C> E ms (cbc_mac E ms)"
  using mac_verify_mac_tag[of \<C>\<B>\<C>\<M>\<A>\<C>] by (simp add: cbc_mac_mode_def)

text \<open>The forgery on messages of different lengths: the second block cancels the tag of the
  first, so the chaining value after it is again the tag. The adversary needs one tag query
  and no knowledge of the key.\<close>

lemma cbc_mac_splice: "cbc_mac E [m, m XOR cbc_mac E [m]] = cbc_mac E [m]"
  by (simp add: cbc_mac_def ac_simps)

abbreviation aes_cbc_mac :: "'k::len word \<Rightarrow> block list \<Rightarrow> block" where
  "aes_cbc_mac \<equiv> aes_mac \<C>\<B>\<C>\<M>\<A>\<C>"

end
