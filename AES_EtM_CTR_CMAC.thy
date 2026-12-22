subsection \<open>Encrypt-then-MAC with CTR and CMAC\<close>

text \<open>\<^latex>\<open>\label{sec:etm-ctr-cmac}\<close>This subsection instantiates the Encrypt-then-MAC
  composition of \<^latex>\<open>Section~\ref{sec:etm}\<close> with two modes of this document. The
  confidentiality mode is \<^latex>\<open>\texttt{CTR}\<close> with a random counter block. The MAC is
  \<^latex>\<open>\texttt{CMAC}\<close>. The two modes have independent keys.

  The MAC of the composition takes a pair of an initial value and a ciphertext.
  \<^latex>\<open>\texttt{CMAC}\<close> takes a byte string. Therefore the composition applies
  \<^latex>\<open>\texttt{CMAC}\<close> to an encoding of the pair. The encoding is the bytes of the counter
  block, followed by the bytes of the ciphertext blocks. It is injective, because every block
  has 16 bytes. A MAC behind an injective encoding is as unforgeable as the MAC itself (lemma
  @{text upf_advantage_mac_encode} in \<^latex>\<open>Section~\ref{sec:mac-notions}\<close>).

  The theorem @{text ctr_cmac_ind_cca} bounds the \<^latex>\<open>\texttt{IND-CCA}\<close> advantage in the game
  of the library. It combines @{text etm_ind_cca_upf} with @{text ctr_ind_cpa} and
  @{text cmac_upf}. The challenge messages have @{text n} blocks. The encoding of a ciphertext
  of @{text n} blocks has @{text "n + 1"} blocks. Therefore the theorem for
  \<^latex>\<open>\texttt{CMAC}\<close> applies with the length @{text "n + 1"}.\<close>

theory AES_EtM_CTR_CMAC
  imports AES_Library_Notions AES_CMAC_PRF
begin \<comment> \<open>begin-theory \<open>AES_EtM_CTR_CMAC\<close>\<close>

definition etm_bytes :: "block \<times> block list \<Rightarrow> byte list" where
  "etm_bytes = (\<lambda>(iv, c). concat (map bytes_of_block (iv # c)))"

lemma length_etm_bytes: "length (etm_bytes (iv, c)) = 16 * (length c + 1)"
  unfolding etm_bytes_def prod.case length_concat_bytes by simp

lemma inj_etm_bytes: "inj etm_bytes"
proof (rule injI)
  have block: "a = b" if "bytes_of_block a = bytes_of_block b" for a b
    using arg_cong[OF that, of "of_bytes :: byte list \<Rightarrow> block"]
    by (simp add: of_bytes_bytes_of_block)
  have blocks: "xs = ys"
    if "concat (map bytes_of_block xs) = concat (map bytes_of_block ys)" for xs ys
    using that
  proof (induct xs arbitrary: ys)
    case Nil
    then show ?case
      using arg_cong[OF Nil, of length] by (simp add: length_concat_bytes)
  next
    case (Cons x xs)
    have "length (concat (map bytes_of_block (x # xs))) = length (concat (map bytes_of_block ys))"
      using Cons.prems by (rule arg_cong)
    then have "Suc (length xs) = length ys"
      unfolding length_concat_bytes by simp
    then obtain y ys' where ys: "ys = y # ys'"
      by (cases ys) simp_all
    with Cons.prems have "bytes_of_block x = bytes_of_block y"
      and "concat (map bytes_of_block xs) = concat (map bytes_of_block ys')"
      by simp_all
    then show ?case
      using ys block Cons.hyps by blast
  qed
  fix p p' :: "block \<times> block list"
  assume "etm_bytes p = etm_bytes p'"
  then have "fst p # snd p = fst p' # snd p'"
    by (intro blocks) (simp add: etm_bytes_def split_def)
  then show "p = p'"
    by (simp add: prod_eq_iff)
qed

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The adversary makes at most @{text q} encryption queries and at most @{text "q\<^sub>v"}
  decryption queries. The decryption of the composition rejects a ciphertext of more than
  @{text n} blocks. The first two terms of the bound are the terms of @{text ctr_ind_cpa}. The
  factor @{text "q\<^sub>v"} multiplies the terms of @{text cmac_upf} for @{text q} messages of at most
  @{text "n + 1"} blocks.\<close>

theorem ctr_cmac_ind_cca:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "n \<le> 2 ^ 128"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen)
      (etm_rand_encrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>))
      (etm_checked_decrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (\<lambda>(iv, c). length c \<le> n))
      (\<lambda>m. length m = n) \<A>
    \<le> cipher_prf.advantage
          (cpa_reduction ctr_gpv n
            (etm_cpa_reduction (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (etm_cca_cpa_reduction n \<A>)))
      + 2 * n * q\<^sup>2 / 2 ^ 128
      + qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
            (upf_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
              (encode_forger etm_bytes
                (etm_upf_reduction \<C>\<T>\<R> n (etm_cca_ctxt_reduction n qv \<A>)))))
        + ((q + 1) * (n + 1) + 1)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
proof -
  let ?T = "mac_encode etm_bytes \<C>\<M>\<A>\<C>"
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * (n + 1)"
  let ?A1 = "etm_cpa_reduction ?T (etm_cca_cpa_reduction n \<A>)"
  let ?R = "etm_upf_reduction \<C>\<T>\<R> n (etm_cca_ctxt_reduction n qv \<A>)"
  have len: "length (ctr_crypt E c0 xs) = length xs" for E :: "block \<Rightarrow> block" and c0 xs
    by (induct xs arbitrary: c0) simp_all
  have adm: "case (iv, mode_encrypt \<C>\<T>\<R> (cipher k) iv m) of (iv, c) \<Rightarrow> length c \<le> n"
    if "length m \<le> n" for k iv m
    using that by (simp add: ctr_def len)
  note cca = etm_ind_cca_upf[where M = "\<C>\<T>\<R>" and T = ?T and V = "\<lambda>(iv, c). length c \<le> n",
      OF adm assms(2,3)]
  note cpa = ctr_ind_cpa[OF etm_cpa_reduction_bounded[where T = ?T,
        OF interaction_bounded_by_etm_cca_cpa_reduction[OF assms(1)]]
      etm_cpa_reduction_lossless[OF lossless_etm_cca_cpa_reduction[where n = n,
          OF assms(3)]] assms(4)]
  have V: "(\<lambda>(iv, c). length c \<le> n) = (\<lambda>x. ?V (etm_bytes x))"
    by (auto simp: fun_eq_iff length_etm_bytes)
  have mac: "qv * upf_advantage ?T (\<lambda>(iv, c). length c \<le> n) ?R
      \<le> qv * (cipher_prf.advantage
            (cmac_reduction ?V (upf_reduction ?V (encode_forger etm_bytes ?R)))
          + ((real q + 1) * (real n + 1) + 1)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
  proof (rule mult_qv_le)
    assume qv: "0 < qv"
    note bounded = encode_forger_bounded[where f = etm_bytes, OF etm_upf_reduction_bounded[
          where M = "\<C>\<T>\<R>" and len = n, OF interaction_bounded_by_etm_cca_ctxt_reduction[
            where n = n and qv = qv, OF assms(1)]]]
    note lossless = encode_forger_lossless[where f = etm_bytes, OF etm_upf_reduction_lossless[
          where M = "\<C>\<T>\<R>" and len = n,
          OF lossless_etm_cca_ctxt_reduction[where n = n, OF assms(3) qv]]]
    have "0 < n + 1"
      by simp
    note cmac = cmac_upf[OF this bounded lossless]
    show "upf_advantage ?T (\<lambda>(iv, c). length c \<le> n) ?R
      \<le> cipher_prf.advantage
            (cmac_reduction ?V (upf_reduction ?V (encode_forger etm_bytes ?R)))
          + ((real q + 1) * (real n + 1) + 1)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128"
      unfolding V upf_advantage_mac_encode[OF inj_etm_bytes, where T = "\<C>\<M>\<A>\<C>" and V = ?V]
      using cmac by (simp add: algebra_simps)
  qed
  show ?thesis
    by (rule order_trans[OF cca add_mono[OF cpa mac]])
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_EtM_CTR_CMAC\<close>\<close>
