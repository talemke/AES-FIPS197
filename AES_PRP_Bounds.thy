subsection \<open>Bounds Relative to a Pseudo-Random Permutation\<close>

theory AES_PRP_Bounds
  imports AES_IND_CCA
begin

text \<open>\<^latex>\<open>\label{sec:prp-bounds}\<close>The standard assumption on a block cipher is that it is a
  pseudo-random permutation. The theorems of the preceding subsections bound the advantage
  against a mode by the advantage of a reduction against the cipher as a pseudo-random function,
  plus a collision term. By the switching lemma (theorem @{text prf_le_prp} in
  \<^latex>\<open>Section~\ref{sec:prf}\<close>), a reduction that terminates and makes at most @{text r} queries
  has an advantage against the pseudo-random function that exceeds its advantage against the
  pseudo-random permutation by at most @{text "r\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"}. Each reduction answers
  the queries of the adversary by programs that query the cipher once for each block, so it makes
  at most @{text "q \<cdot> len"} queries for @{text q} queries of at most @{text len} blocks, one
  query more for each subkey of \<^latex>\<open>\texttt{CMAC}\<close>, and one more query for the final check of the
  forgery. The lemmas on these bounds are proved next to the reductions, and this subsection
  states the theorems of the preceding subsections relative to the permutation. The collision
  term of the reduction adds to that of the mode, and the term for the tag length of
  \<^latex>\<open>\texttt{CCM}\<close> is unchanged.\<close>

context block_cipher
begin

text \<open>If a reduction makes at most @{text r} queries and terminates, the switching lemma
  replaces its advantage against the cipher as a pseudo-random function by its advantage
  as a pseudo-random permutation, at the price of @{text "r\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"}.\<close>

lemma prp_step:
  assumes "interaction_any_bounded_by R (enat r)" and "lossless_gpv \<I>_full R"
    and "X \<le> cipher_prf.advantage R + e" and "real r * real r \<le> c"
  shows "X \<le> prp_advantage R + e + c / 2 ^ 128"
proof -
  have "cipher_prf.advantage R \<le> prp_advantage R + real r * real r / 2 ^ 128"
    using prf_le_prp[OF assms(1,2)] by simp
  moreover have "real r * real r / 2 ^ 128 \<le> c / 2 ^ 128"
    using assms(4) by (simp add: divide_right_mono)
  ultimately show ?thesis
    using assms(3) by linarith
qed

text \<open>The reduction for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> makes at most @{text len}
  queries for each of the @{text q} queries of the adversary (lemmas @{text ctr_reduction_bounded}
  and @{text cbc_reduction_bounded}). For \<^latex>\<open>\texttt{CTR}\<close>, the switching term
  @{text "(q \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"} exceeds the collision term
  @{text "2 \<cdot> len \<cdot> q\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"} as soon as @{text "len > 2"}. Relative to the cipher as a
  pseudo-random permutation, the bounds for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> are
  therefore of the same order.\<close>

theorem ctr_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>" and "len \<le> 2 ^ 128"
  shows "ind_cpa_advantage \<C>\<T>\<R> len \<A>
    \<le> prp_advantage (cpa_reduction ctr_gpv len \<A>)
      + 2 * len * q\<^sup>2 / 2 ^ 128 + (q * len)\<^sup>2 / 2 ^ 128"
  by (rule prp_step[OF ctr_reduction_bounded[OF assms(1)] ctr_reduction_lossless[OF assms(2)]
        ctr_ind_cpa[OF assms]]) (simp add: power2_eq_square)

theorem cbc_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "ind_cpa_advantage \<C>\<B>\<C> len \<A>
    \<le> prp_advantage (cpa_reduction cbc_gpv len \<A>) + 2 * (q * len)\<^sup>2 / 2 ^ 128"
proof -
  have "ind_cpa_advantage \<C>\<B>\<C> len \<A>
    \<le> prp_advantage (cpa_reduction cbc_gpv len \<A>)
      + (real q * real len)\<^sup>2 / 2 ^ 128 + (real q * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cbc_reduction_bounded[OF assms(1)] cbc_reduction_lossless[OF assms(2)]
          cbc_ind_cpa[OF assms]]) (simp add: power2_eq_square)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>The reduction for \<^latex>\<open>\texttt{CBC-MAC}\<close> makes at most @{text m} queries for each of the
  @{text q} messages of at most @{text m} blocks (lemma @{text cbc_mac_reduction_bounded}). For
  unforgeability, the reduction of the forger asks one query more than the forger
  (lemma @{text upf_reduction_bounded}), so the reduction for \<^latex>\<open>\texttt{CBC-MAC}\<close> makes
  at most @{text "(q + 1) \<cdot> m"} queries.\<close>

theorem cbc_mac_prf_prp:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> m"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V \<A>) + 2 * (q * m)\<^sup>2 / 2 ^ 128"
proof -
  have "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V \<A>)
      + (real q * real m)\<^sup>2 / 2 ^ 128 + (real q * real m)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cbc_mac_reduction_bounded[OF assms(3)]
          cbc_mac_reduction_lossless[OF assms(4)] cbc_mac_prf[OF assms]])
      (use assms(1) in \<open>auto simp: power2_eq_square\<close>)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem cbc_mac_prf_fixed_prp:
  assumes "0 < m" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = m) \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv (\<lambda>x. length x = m) \<A>)
      + 2 * (q * m)\<^sup>2 / 2 ^ 128"
proof -
  have "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = m) \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv (\<lambda>x. length x = m) \<A>)
      + (real q * real m)\<^sup>2 / 2 ^ 128 + (real q * real m)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cbc_mac_reduction_bounded[OF assms(2)]
          cbc_mac_reduction_lossless[OF assms(3)] cbc_mac_prf_fixed[OF assms]])
      (auto simp: power2_eq_square)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem cbc_mac_upf_prp:
  assumes "0 < m" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = m) \<A>
    \<le> prp_advantage
          (mac_reduction cbc_mac_gpv (\<lambda>x. length x = m) (upf_reduction (\<lambda>x. length x = m) \<A>))
      + 2 * ((q + 1) * m)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128"
proof -
  let ?V = "\<lambda>x :: block list. length x = m"
  have ub: "interaction_any_bounded_by (upf_reduction ?V \<A>) (enat (q + 1))"
    using upf_reduction_bounded[OF assms(2)] by (simp add: one_enat_def)
  have b: "interaction_any_bounded_by (mac_reduction cbc_mac_gpv ?V (upf_reduction ?V \<A>))
      (enat ((q + 1) * m))"
    by (rule cbc_mac_reduction_bounded[OF ub]) simp
  have l: "lossless_gpv \<I>_full (mac_reduction cbc_mac_gpv ?V (upf_reduction ?V \<A>))"
    by (rule cbc_mac_reduction_lossless[OF upf_reduction_lossless[OF assms(3)]])
  have o: "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> ?V \<A> \<le> cipher_prf.advantage
      (mac_reduction cbc_mac_gpv ?V (upf_reduction ?V \<A>))
      + (((real q + 1) * real m)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
    using cbc_mac_upf[OF assms] by simp
  have "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> ?V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv ?V (upf_reduction ?V \<A>))
      + (((real q + 1) * real m)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)
      + ((real q + 1) * real m)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF b l o]) (auto simp: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>For \<^latex>\<open>\texttt{CMAC}\<close>, a message of at most @{text len} blocks costs one query for the
  subkey and at most @{text len} for the blocks (lemma @{text cmac_gpv_bounded}), so the reduction
  makes at most @{text "q \<cdot> (len + 1)"} queries.\<close>

theorem cmac_prf_prp:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> prp_advantage (mac_reduction cmac_gpv (\<lambda>m. length m \<le> 16 * len) \<A>)
      + (q * len + 1)\<^sup>2 / 2 ^ 128 + (q * (len + 1))\<^sup>2 / 2 ^ 128"
  by (rule prp_step[OF cmac_reduction_bounded[OF assms(2,1)] cmac_reduction_lossless[OF assms(3)]
        cmac_prf[OF assms]]) (simp add: power2_eq_square algebra_simps)

text \<open>The number of queries for an admissible input of \<^latex>\<open>\texttt{CCM}\<close> is exactly @{const ccm_cost},
  which is at most @{text len}. The lemmas for encryption and decryption are
  @{text ccm_encrypt_gpv_bounded} and @{text ccm_decrypt_gpv_bounded}. The reduction for
  \<^latex>\<open>\texttt{INT-CTXT}\<close> makes one decryption more than there are queries of the adversary.\<close>

theorem ccm_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cpa_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) \<A>
    \<le> prp_advantage (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)
      + 2 * (q * len)\<^sup>2 / 2 ^ 128"
proof -
  have "aead_ind_cpa_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) \<A>
    \<le> prp_advantage (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)
      + (real q * real len)\<^sup>2 / 2 ^ 128 + (real q * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF ccm_cpa_reduction_bounded[OF assms(1)]
          ccm_cpa_reduction_lossless[OF assms(2)] ccm_ind_cpa[OF assms]])
      (simp add: power2_eq_square)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem ccm_int_ctxt_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> prp_advantage (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
        (ccm_admissible t len) (ccm_forgery_ok t len) \<A>)
      + 2 * ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t)"
proof -
  let ?R = "aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
    (ccm_admissible t len) (ccm_forgery_ok t len) \<A>"
  have o: "aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
      \<le> cipher_prf.advantage ?R
        + (((real q + 1) * real len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
    by (rule order_trans[OF ccm_int_ctxt[OF assms]]) simp
  have "aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
      \<le> prp_advantage ?R + (((real q + 1) * real len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))
        + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF ccm_ctxt_reduction_bounded[OF assms(1)]
          ccm_ctxt_reduction_lossless[OF assms(2)] o]) (simp add: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>The \<^latex>\<open>\texttt{IND-CCA}\<close> bound for \<^latex>\<open>\texttt{CCM}\<close> of
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> contains the advantages of two reductions against the cipher as a
  pseudo-random function: that of the \<^latex>\<open>\texttt{IND-CPA}\<close> reduction, and, multiplied by the number
  @{text "q\<^sub>v"} of decryption queries, that of the \<^latex>\<open>\texttt{INT-CTXT}\<close> reduction. The
  switching lemma applies to each of them as in @{text ccm_ind_cpa_prp} and
  @{text ccm_int_ctxt_prp}.\<close>

theorem ccm_ind_cca_prp:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cca_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> prp_advantage
          (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) (aead_cca_cpa_reduction \<A>))
      + 2 * (q * len)\<^sup>2 / 2 ^ 128
      + qv * (prp_advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len) (aead_cca_ctxt_reduction (ccm_admissible t len) qv \<A>))
        + 2 * ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
proof -
  let ?V = "ccm_admissible t len"
  let ?R1 = "aead_cpa_reduction (ccm_encrypt_gpv t) ?V (aead_cca_cpa_reduction \<A>)"
  let ?R3 = "aead_cca_ctxt_reduction ?V qv \<A>"
  let ?R2 = "aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) ?V
    (ccm_forgery_ok t len) ?R3"
  note main = ccm_ind_cca[OF assms]
  have a1: "cipher_prf.advantage ?R1 \<le> prp_advantage ?R1 + (real q * real len)\<^sup>2 / 2 ^ 128"
    using prf_le_prp[OF ccm_cpa_reduction_bounded
        [OF interaction_bounded_by_cca_cpa_reduction[OF assms(1)]]
      ccm_cpa_reduction_lossless[OF lossless_cca_cpa_reduction[OF assms(3)]]]
    by (simp add: power2_eq_square)
  show ?thesis
  proof (cases "qv = 0")
    case True
    thus ?thesis using main[of t len] a1 by (simp add: field_simps)
  next
    case False
    hence qpos: "qv > 0" by simp
    have bnd: "interaction_any_bounded_by ?R3 (enat q)"
      unfolding aead_cca_ctxt_reduction_def
      by (rule interaction_bounded_by_many_one_reduction
          [OF interaction_bounded_by_isl_cca_ctxts_reduction[OF assms(1)]])
    have ll: "lossless_gpv \<I>_full ?R3"
      unfolding aead_cca_ctxt_reduction_def
      by (rule lossless_many_one_reduction[OF lossless_cca_ctxts_reduction[OF assms(3)] qpos])
    have a2: "cipher_prf.advantage ?R2
        \<le> prp_advantage ?R2 + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128"
      using prf_le_prp[OF ccm_ctxt_reduction_bounded[OF bnd] ccm_ctxt_reduction_lossless[OF ll]]
      by (simp add: power2_eq_square algebra_simps)
    have "real qv * (cipher_prf.advantage ?R2 + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128
        + 1 / 2 ^ (8 * t))
      \<le> real qv * (prp_advantage ?R2 + 2 * ((real q + 1) * real len)\<^sup>2 / 2 ^ 128
        + 1 / 2 ^ (8 * t))"
      by (intro mult_left_mono) (use a2 in \<open>auto simp: algebra_simps\<close>)
    with main[of t len] a1 show ?thesis by linarith
  qed
qed

end

text \<open>The six theorems of \<^latex>\<open>Section~\ref{sec:aes-thms}\<close> for AES-256 are restated relative to the
  advantage against AES-256 as a pseudo-random permutation. The statements for AES-128 and AES-192
  are obtained by replacing the prefix @{text aes256} by @{text aes128} or @{text aes192}.\<close>

theorem aes256_ctr_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>" and "len \<le> 2 ^ 128"
  shows "aes256.ind_cpa_advantage \<C>\<T>\<R> len \<A>
    \<le> aes256.prp_advantage (cpa_reduction ctr_gpv len \<A>)
      + 2 * len * q\<^sup>2 / 2 ^ 128 + (q * len)\<^sup>2 / 2 ^ 128"
  using assms by (rule aes256.ctr_ind_cpa_prp)

theorem aes256_cbc_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aes256.ind_cpa_advantage \<C>\<B>\<C> len \<A>
    \<le> aes256.prp_advantage (cpa_reduction cbc_gpv len \<A>) + 2 * (q * len)\<^sup>2 / 2 ^ 128"
  using assms by (rule aes256.cbc_ind_cpa_prp)

theorem aes256_cbc_mac_upf_prp:
  assumes "0 < m" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aes256.upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = m) \<A>
    \<le> aes256.prp_advantage
          (mac_reduction cbc_mac_gpv (\<lambda>x. length x = m) (upf_reduction (\<lambda>x. length x = m) \<A>))
      + 2 * ((q + 1) * m)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128"
  using assms by (rule aes256.cbc_mac_upf_prp)

theorem aes256_cmac_prf_prp:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aes256.mac_prf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> aes256.prp_advantage (mac_reduction cmac_gpv (\<lambda>m. length m \<le> 16 * len) \<A>)
      + (q * len + 1)\<^sup>2 / 2 ^ 128 + (q * (len + 1))\<^sup>2 / 2 ^ 128"
  using assms by (rule aes256.cmac_prf_prp)

theorem aes256_ccm_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aes256.aead_ind_cpa_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) \<A>
    \<le> aes256.prp_advantage
          (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)
      + 2 * (q * len)\<^sup>2 / 2 ^ 128"
  using assms by (rule aes256.ccm_ind_cpa_prp)

theorem aes256_ccm_int_ctxt_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aes256.aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> aes256.prp_advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
            (ccm_admissible t len) (ccm_forgery_ok t len) \<A>)
      + 2 * ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t)"
  using assms by (rule aes256.ccm_int_ctxt_prp)

end
