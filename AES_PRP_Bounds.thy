subsection \<open>Bounds Relative to a Pseudo-Random Permutation\<close>

text \<open>\<^latex>\<open>\label{sec:prp-bounds}\<close>The standard assumption on a block cipher is that it is a
  pseudo-random permutation. The theorems of the preceding subsections bound the advantage
  against a mode by a sum of terms of three kinds. The first kind is the advantage of a
  reduction against the cipher as a pseudo-random function. The second kind is a collision term.
  The third kind is the probability of a guessed tag, which occurs in the theorems on
  unforgeability, \<^latex>\<open>\texttt{INT-CTXT}\<close> and \<^latex>\<open>\texttt{IND-CCA}\<close>. This subsection
  states these theorems relative to the cipher as a pseudo-random permutation.

  Let a reduction terminate and make at most @{text r} queries. Then the switching lemma bounds
  the difference of two advantages of this reduction (theorem @{text prf_le_prp} in
  \<^latex>\<open>Section~\ref{sec:prf}\<close>). Its advantage against the pseudo-random function exceeds its
  advantage against the pseudo-random permutation by at most @{text "r\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"}. Therefore each
  theorem of this subsection has this switching term in addition to the collision term of the
  mode. The term for a guessed tag is unchanged.

  Each reduction answers the queries of the adversary by the oracle version of the mode. For
  \<^latex>\<open>\texttt{CTR}\<close>, \<^latex>\<open>\texttt{CBC}\<close>, \<^latex>\<open>\texttt{CBC-MAC}\<close> and
  \<^latex>\<open>\texttt{CMAC}\<close>, the oracle version queries the cipher once for each block. For
  \<^latex>\<open>\texttt{CCM}\<close>, the number @{text len} bounds the cipher evaluations of one query.
  Therefore a reduction makes these numbers of queries:
    \<^item> For @{text q} queries of at most @{text len} blocks or evaluations each, it makes at most
      @{text "q \<cdot> len"} queries.
    \<^item> For \<^latex>\<open>\texttt{CMAC}\<close>, it makes one more query to compute the subkeys.
    \<^item> For the final check of a forgery, it makes the queries of one more message.

  The lemmas on these numbers are proved next to the reductions. By the interpretations of
  \<^latex>\<open>Section~\ref{sec:aes-inst}\<close>, each theorem holds for AES with each of its key lengths. For
  example, @{text aes256.ccm_ind_cca_prp} is the theorem @{text ccm_ind_cca_prp} for AES-256 with
  a uniformly random key.\<close>

theory AES_PRP_Bounds
  imports AES_MAC_Attempts AES_IND_CCA AES_Library_Notions AES_EtM_CTR_CMAC
begin \<comment> \<open>begin-theory \<open>AES_PRP_Bounds\<close>\<close>

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>Let a reduction make at most @{text r} queries and terminate. Then the switching lemma
  replaces its advantage against the cipher as a pseudo-random function by its advantage
  as a pseudo-random permutation. The price is @{text "r\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"}.\<close>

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
  @{text "len \<cdot> q\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"} as soon as @{text "len > 1"}. Relative to the cipher as a
  pseudo-random permutation, the bounds for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> are
  therefore of the same order.\<close>

theorem ctr_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>" and "len \<le> 2 ^ 128"
  shows "ind_cpa_advantage \<C>\<T>\<R> len \<A>
    \<le> prp_advantage (cpa_reduction ctr_gpv len \<A>)
      + len * q\<^sup>2 / 2 ^ 128 + (q * len)\<^sup>2 / 2 ^ 128"
  by (rule prp_step[OF ctr_reduction_bounded[OF assms(1)] ctr_reduction_lossless[OF assms(2)]
        ctr_ind_cpa[OF assms]]) (simp add: power2_eq_square)

theorem cbc_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "ind_cpa_advantage \<C>\<B>\<C> len \<A>
    \<le> prp_advantage (cpa_reduction cbc_gpv len \<A>) + 3 * (q * len)\<^sup>2 / 2 ^ 129"
proof -
  have "ind_cpa_advantage \<C>\<B>\<C> len \<A>
    \<le> prp_advantage (cpa_reduction cbc_gpv len \<A>)
      + (real q * real len)\<^sup>2 / 2 ^ 129 + (real q * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cbc_reduction_bounded[OF assms(1)] cbc_reduction_lossless[OF assms(2)]
          cbc_ind_cpa[OF assms]]) (simp add: power2_eq_square)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>The reduction of \<^latex>\<open>Section~\ref{sec:library-notions}\<close> from the find-then-guess game
  makes at most @{text "q\<^sub>1 + q\<^sub>2 + 1"} queries. Therefore the two bounds also hold in that game,
  with this number in the place of @{text q}.\<close>

corollary ctr_ind_cpa_ftg_prp:
  fixes q1 q2 :: nat
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len" and "len \<le> 2 ^ 128"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<T>\<R>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> prp_advantage (cpa_reduction ctr_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128 + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128"
  by (rule ftg_advantage_le[where B = "\<lambda>R. prp_advantage (cpa_reduction ctr_gpv len R)
        + len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128 + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128",
        OF assms(1,2,3,5,6,7,8)])
    (rule order_trans[OF ctr_ind_cpa_prp[OF _ _ assms(4)]], assumption, assumption,
      simp add: algebra_simps)

corollary cbc_ind_cpa_ftg_prp:
  fixes q1 q2 :: nat
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<B>\<C>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> prp_advantage (cpa_reduction cbc_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + 3 * ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 129"
  by (rule ftg_advantage_le[where B = "\<lambda>R. prp_advantage (cpa_reduction cbc_gpv len R)
        + 3 * ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 129", OF assms(1,2,3,4,5,6,7)])
    (rule order_trans[OF cbc_ind_cpa_prp], assumption, assumption, simp add: algebra_simps)

text \<open>The same bounds hold under the interface @{text "ftg_\<I> len"} of
  \<^latex>\<open>Section~\ref{sec:library-notions}\<close>.\<close>

corollary ctr_ind_cpa_ftg_WT_prp:
  fixes q1 q2 :: nat
  assumes "ftg_\<I> len \<turnstile>g \<A>1 \<surd>" and "\<And>c \<sigma>. length (snd c) = n \<Longrightarrow> ftg_\<I> len \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "n \<le> len" and "len \<le> 2 ^ 128"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<T>\<R>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> prp_advantage (cpa_reduction ctr_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128 + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128"
  by (rule ftg_advantage_le_\<I>[where B = "\<lambda>R. prp_advantage (cpa_reduction ctr_gpv len R)
        + len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128 + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128",
        OF length_ctr_encrypt assms(1) _ assms(3,5-8)])
    (rule assms(2), assumption, rule order_trans[OF ctr_ind_cpa_prp[OF _ _ assms(4)]], assumption,
      assumption, simp add: algebra_simps)

corollary cbc_ind_cpa_ftg_WT_prp:
  fixes q1 q2 :: nat
  assumes "ftg_\<I> len \<turnstile>g \<A>1 \<surd>" and "\<And>c \<sigma>. length (snd c) = n \<Longrightarrow> ftg_\<I> len \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<B>\<C>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> prp_advantage (cpa_reduction cbc_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + 3 * ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 129"
  by (rule ftg_advantage_le_\<I>[where B = "\<lambda>R. prp_advantage (cpa_reduction cbc_gpv len R)
        + 3 * ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 129", OF length_cbc_encrypt assms(1) _ assms(3-7)])
    (rule assms(2), assumption, rule order_trans[OF cbc_ind_cpa_prp], assumption, assumption,
      simp add: algebra_simps)

text \<open>The reduction for \<^latex>\<open>\texttt{CBC-MAC}\<close> makes at most @{text len} queries for each of the
  @{text q} messages of at most @{text len} blocks (lemma @{text cbc_mac_reduction_bounded}).
  Therefore it makes at most @{text "q \<cdot> len"} queries in the two theorems on pseudo-randomness.
  For unforgeability, the reduction of the forger asks one query more than the forger
  (lemma @{text upf_reduction_bounded}). Therefore the reduction for \<^latex>\<open>\texttt{CBC-MAC}\<close>
  makes at most @{text "(q + 1) \<cdot> len"} queries in the two theorems on unforgeability.\<close>

theorem cbc_mac_prf_prp:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V \<A>) + 3 * (q * len)\<^sup>2 / 2 ^ 129"
proof -
  have "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V \<A>)
      + (real q * real len)\<^sup>2 / 2 ^ 129 + (real q * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cbc_mac_reduction_bounded[OF assms(3)]
          cbc_mac_reduction_lossless[OF assms(4)] cbc_mac_prf[OF assms]])
      (use assms(1) in \<open>auto simp: power2_eq_square\<close>)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem cbc_mac_prf_fixed_prp:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = len) \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv (\<lambda>x. length x = len) \<A>)
      + 3 * (q * len)\<^sup>2 / 2 ^ 129"
proof -
  have "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = len) \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv (\<lambda>x. length x = len) \<A>)
      + (real q * real len)\<^sup>2 / 2 ^ 129 + (real q * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cbc_mac_reduction_bounded[OF assms(2)]
          cbc_mac_reduction_lossless[OF assms(3)] cbc_mac_prf_fixed[OF assms]])
      (auto simp: power2_eq_square)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem cbc_mac_upf_prp:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))
      + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
proof -
  have ub: "interaction_any_bounded_by (upf_reduction V \<A>) (enat (q + 1))"
    using upf_reduction_bounded[OF assms(3)] by (simp add: one_enat_def)
  have b: "interaction_any_bounded_by (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))
      (enat ((q + 1) * len))"
    by (rule cbc_mac_reduction_bounded[OF ub]) (use assms(1) in blast)
  have l: "lossless_gpv \<I>_full (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))"
    by (rule cbc_mac_reduction_lossless[OF upf_reduction_lossless[OF assms(4)]])
  have o: "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A> \<le> cipher_prf.advantage
      (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))
      + (((real q + 1) * real len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
    using cbc_mac_upf[where V = V, OF assms] by simp
  have "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))
      + (((real q + 1) * real len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)
      + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF b l o]) (auto simp: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem cbc_mac_upf_fixed_prp:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = len) \<A>
    \<le> prp_advantage
          (mac_reduction cbc_mac_gpv (\<lambda>x. length x = len) (upf_reduction (\<lambda>x. length x = len) \<A>))
      + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
  using assms by (intro cbc_mac_upf_prp) (auto simp: prefix_def)

text \<open>For \<^latex>\<open>\texttt{CMAC}\<close>, a message of at most @{text len} blocks costs at most
  @{text len} queries for the blocks. The reduction makes one more query for the subkeys, at the
  first admissible message. Therefore the reduction makes at most @{text "q \<cdot> len + 1"} queries
  (lemma @{text cmac_reduction_bounded}).\<close>

theorem cmac_prf_prp:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> prp_advantage (cmac_reduction (\<lambda>m. length m \<le> 16 * len) \<A>)
      + 3 * (q * len + 1)\<^sup>2 / 2 ^ 129"
proof -
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  have "mac_prf_advantage \<C>\<M>\<A>\<C> ?V \<A> \<le> prp_advantage (cmac_reduction ?V \<A>)
      + (real q * real len + 1)\<^sup>2 / 2 ^ 129 + (real q * real len + 1)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF cmac_reduction_bounded[OF assms(2,1)] cmac_reduction_lossless[OF assms(3)]
          cmac_prf[OF assms]]) (simp add: power2_eq_square add.commute)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>For unforgeability, the reduction of the forger asks one query more than the forger.
  Therefore the reduction for \<^latex>\<open>\texttt{CMAC}\<close> makes at most
  @{text "(q + 1) \<cdot> len + 1"} queries in that theorem.\<close>

theorem cmac_upf_prp:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) \<A>))
      + 3 * ((q + 1) * len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
proof -
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  have ub: "interaction_any_bounded_by (upf_reduction ?V \<A>) (enat (q + 1))"
    using upf_reduction_bounded[OF assms(2)] by (simp add: one_enat_def)
  have b: "interaction_any_bounded_by (cmac_reduction ?V (upf_reduction ?V \<A>))
      (enat ((q + 1) * len + 1))"
    by (rule cmac_reduction_bounded[OF ub assms(1)])
  have l: "lossless_gpv \<I>_full (cmac_reduction ?V (upf_reduction ?V \<A>))"
    by (rule cmac_reduction_lossless[OF upf_reduction_lossless[OF assms(3)]])
  have o: "upf_advantage \<C>\<M>\<A>\<C> ?V \<A> \<le> cipher_prf.advantage
      (cmac_reduction ?V (upf_reduction ?V \<A>))
      + (((real q + 1) * real len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
    using cmac_upf[OF assms] by simp
  have "upf_advantage \<C>\<M>\<A>\<C> ?V \<A>
    \<le> prp_advantage (cmac_reduction ?V (upf_reduction ?V \<A>))
      + (((real q + 1) * real len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)
      + ((real q + 1) * real len + 1)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF b l o]) (auto simp: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>With several forgery attempts, the number @{text "q\<^sub>v"} of attempts multiplies the bounds of
  @{text cbc_mac_upf_prp} and @{text cmac_upf_prp}, as in \<^latex>\<open>Section~\ref{sec:mac-attempts}\<close>.\<close>

theorem cbc_mac_upfs_prp:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> qv * (prp_advantage (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv \<A>)))
        + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
proof (rule order_trans[OF upfs_le_upf[OF assms(4)]])
  show "real qv * upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upfs_reduction qv \<A>)
    \<le> real qv * (prp_advantage (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv \<A>)))
        + 3 * ((real q + 1) * real len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
    by (rule mult_qv_le, rule cbc_mac_upf_prp[OF _ _ upfs_reduction_bounded[OF assms(3)]
          upfs_reduction_lossless[OF assms(5)]]) (use assms(1,2) in auto)
qed

theorem cmac_upfs_prp:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> qv * (prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)))
        + 3 * ((q + 1) * len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
proof (rule order_trans[OF upfs_le_upf[OF assms(3)]])
  show "real qv * upf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)
    \<le> real qv * (prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)))
        + 3 * ((real q + 1) * real len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
    by (rule mult_qv_le, rule cmac_upf_prp[OF assms(1) upfs_reduction_bounded[OF assms(2)]
          upfs_reduction_lossless[OF assms(4)]])
qed

text \<open>Lemma @{text prp_step} replaces the advantage of the reduction against the block cipher as a
  pseudo-random function by its advantage as a pseudo-random permutation. In the direct bounds, the
  reduction makes at most @{text "(q + q\<^sub>v) \<cdot> len"} queries for \<^latex>\<open>\texttt{CBC-MAC}\<close>. For
  \<^latex>\<open>\texttt{CMAC}\<close>, it makes one more query. The additional term is twice the collision term of
  theorems @{text cbc_mac_upfs_direct} and @{text cmac_upfs_direct}. Therefore the collision term
  gets the factor three, as in theorems @{text cbc_mac_upf_prp} and @{text cmac_upf_prp}. The term
  @{text "q\<^sub>v / 2 ^ 128"} stays unchanged.\<close>

theorem cbc_mac_upfs_direct_prp:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))
      + 3 * ((q + qv) * len)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
proof -
  have ub: "interaction_any_bounded_by (upfs_prf_reduction V \<A>) (enat (q + qv))"
    by (rule upfs_prf_reduction_bounded[OF assms(3,4)])
  have b: "interaction_any_bounded_by (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))
      (enat ((q + qv) * len))"
    by (rule cbc_mac_reduction_bounded[OF ub]) (use assms(1) in blast)
  have l: "lossless_gpv \<I>_full (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))"
    by (rule cbc_mac_reduction_lossless[OF upfs_prf_reduction_lossless[OF assms(5)]])
  have o: "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A> \<le> cipher_prf.advantage
      (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))
      + (((real q + real qv) * real len)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128)"
    using cbc_mac_upfs_direct[where V = V, OF assms] by simp
  have "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))
      + (((real q + real qv) * real len)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128)
      + ((real q + real qv) * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF b l o]) (auto simp: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

theorem cmac_upfs_direct_prp:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upfs_prf_reduction (\<lambda>m. length m \<le> 16 * len) \<A>))
      + 3 * ((q + qv) * len + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
proof -
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  have ub: "interaction_any_bounded_by (upfs_prf_reduction ?V \<A>) (enat (q + qv))"
    by (rule upfs_prf_reduction_bounded[OF assms(2,3)])
  have b: "interaction_any_bounded_by (cmac_reduction ?V (upfs_prf_reduction ?V \<A>))
      (enat ((q + qv) * len + 1))"
    by (rule cmac_reduction_bounded[OF ub assms(1)])
  have l: "lossless_gpv \<I>_full (cmac_reduction ?V (upfs_prf_reduction ?V \<A>))"
    by (rule cmac_reduction_lossless[OF upfs_prf_reduction_lossless[OF assms(4)]])
  have o: "upfs_advantage \<C>\<M>\<A>\<C> ?V \<A> \<le> cipher_prf.advantage
      (cmac_reduction ?V (upfs_prf_reduction ?V \<A>))
      + (((real q + real qv) * real len + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128)"
    using cmac_upfs_direct[OF assms] by simp
  have "upfs_advantage \<C>\<M>\<A>\<C> ?V \<A>
    \<le> prp_advantage (cmac_reduction ?V (upfs_prf_reduction ?V \<A>))
      + (((real q + real qv) * real len + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128)
      + ((real q + real qv) * real len + 1)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF b l o]) (auto simp: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>Theorem @{text upfs_verdict} carries the two bounds above to the game with verdicts, as in
  corollaries @{text cbc_mac_upfs_verdict_direct} and @{text cmac_upfs_verdict_direct}.\<close>

corollary cbc_mac_upfs_verdict_direct_prp:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> prp_advantage (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V (verdict_reduction \<A>)))
      + 3 * ((q + qv) * len)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
  unfolding upfs_verdict[OF assms(5)]
  by (rule cbc_mac_upfs_direct_prp[OF assms(1,2)
        bounded_verdict_reduction[where Q = id, simplified, OF assms(3)]
        bounded_verdict_reduction[OF assms(4)] lossless_verdict[OF assms(5)]])

corollary cmac_upfs_verdict_direct_prp:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upfs_prf_reduction (\<lambda>m. length m \<le> 16 * len) (verdict_reduction \<A>)))
      + 3 * ((q + qv) * len + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
  unfolding upfs_verdict[OF assms(4)]
  by (rule cmac_upfs_direct_prp[OF assms(1)
        bounded_verdict_reduction[where Q = id, simplified, OF assms(2)]
        bounded_verdict_reduction[OF assms(3)] lossless_verdict[OF assms(4)]])

text \<open>The oracle version of \<^latex>\<open>\texttt{CCM}\<close> makes at most @{const ccm_cost} queries for one
  input. For encryption, this bound needs a nonce of at most 15 bytes. For the inputs that the
  games admit, the value @{const ccm_cost} is at most @{text len}. The lemmas for encryption and
  decryption are @{text ccm_encrypt_gpv_bounded} and @{text ccm_decrypt_gpv_bounded}. The
  reduction for \<^latex>\<open>\texttt{INT-CTXT}\<close> evaluates the at most @{text q} encryptions of the
  adversary and, in addition, one decryption for the forgery.\<close>

theorem ccm_ind_cpa_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cpa_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) \<A>
    \<le> prp_advantage (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)
      + 3 * (q * len)\<^sup>2 / 2 ^ 129"
proof -
  have "aead_ind_cpa_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) \<A>
    \<le> prp_advantage (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)
      + (real q * real len)\<^sup>2 / 2 ^ 129 + (real q * real len)\<^sup>2 / 2 ^ 128"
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
      + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t)"
proof -
  let ?R = "aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
    (ccm_admissible t len) (ccm_forgery_ok t len) \<A>"
  have o: "aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
      \<le> cipher_prf.advantage ?R
        + (((real q + 1) * real len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t))"
    by (rule order_trans[OF ccm_int_ctxt[OF assms]]) simp
  have "aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
      \<le> prp_advantage ?R + (((real q + 1) * real len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t))
        + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128"
    by (rule prp_step[OF ccm_ctxt_reduction_bounded[OF assms(1)]
          ccm_ctxt_reduction_lossless[OF assms(2)] o]) (simp add: power2_eq_square algebra_simps)
  then show ?thesis
    by (simp add: field_simps)
qed

text \<open>With several forgery attempts, the number @{text "q\<^sub>v"} of attempts multiplies the bound of
  @{text ccm_int_ctxt_prp}, as in \<^latex>\<open>Section~\ref{sec:ind-cca}\<close>.\<close>

theorem ccm_int_ctxts_prp:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_int_ctxts_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> qv * (prp_advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len) (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ()))
        + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t))"
proof -
  let ?R = "guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ()"
  have step2: "aead_int_ctxts_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) ?R"
    by (rule aead_int_ctxts_le_ctxt[OF assms(2)])
  show ?thesis
    by (rule order_trans[OF step2 mult_qv_le])
      (use ccm_int_ctxt_prp[OF interaction_bounded_by_many_one_reduction[OF assms(1)]
          lossless_many_one_reduction[OF assms(3)]] in simp)
qed

text \<open>The same bound holds in the game whose oracle answers each attempt with a verdict.\<close>

theorem ccm_int_ctxts_verdict_prp:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_int_ctxts_verdict_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> qv * (prp_advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len)
            (guessing_many_one.reduction qv (\<lambda>_ :: unit. aead_verdict_reduction \<A>) ()))
        + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t))"
  unfolding aead_int_ctxts_verdict[OF assms(3)]
  by (rule ccm_int_ctxts_prp
      [OF interaction_bounded_by_verdict_reduction[where Q = id, simplified, OF assms(1)]
        interaction_bounded_by_verdict_reduction[OF assms(2)]
        lossless_verdict_reduction[OF assms(3)]])

text \<open>The \<^latex>\<open>\texttt{IND-CCA}\<close> bound for \<^latex>\<open>\texttt{CCM}\<close> of
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> contains the advantages of two reductions against the cipher as a
  pseudo-random function. The first is the advantage of the \<^latex>\<open>\texttt{IND-CPA}\<close> reduction. The
  second is the advantage of the \<^latex>\<open>\texttt{INT-CTXT}\<close> reduction, multiplied by the number
  @{text "q\<^sub>v"} of decryption queries. The switching lemma applies to each of them as in
  @{text ccm_ind_cpa_prp} and @{text ccm_int_ctxt_prp}.\<close>

theorem ccm_ind_cca_prp:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_ind_cca_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> prp_advantage
          (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) (aead_cca_cpa_reduction \<A>))
      + 3 * (q * len)\<^sup>2 / 2 ^ 129
      + qv * (prp_advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len) (aead_cca_ctxt_reduction (ccm_admissible t len) qv \<A>))
        + 3 * ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t))"
proof -
  let ?V = "ccm_admissible t len"
  let ?R3 = "aead_cca_ctxt_reduction ?V qv \<A>"
  have cca: "aead_ind_cca_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) \<A>
    \<le> aead_ind_cpa_advantage (\<C>\<C>\<M> t) ?V (aead_cca_cpa_reduction \<A>)
      + qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) ?R3"
    by (rule aead_ind_cca[OF assms(2,3)])
  note cpa = ccm_ind_cpa_prp[where t = t and len = len, OF
      interaction_bounded_by_cca_cpa_reduction[OF assms(1)] lossless_cca_cpa_reduction[OF assms(3)]]
  note int = ccm_int_ctxt_prp[where t = t and len = len, OF
      interaction_bounded_by_cca_ctxt_reduction[where V = ?V and qv = qv, OF assms(1)]
      lossless_cca_ctxt_reduction[where V = ?V, OF assms(3)]]
  have "qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) ?R3
    \<le> qv * (prp_advantage (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) ?V
          (ccm_forgery_ok t len) ?R3) + 3 * ((real q + 1) * real len)\<^sup>2 / 2 ^ 129
        + 1 / 2 ^ (8 * t))"
    by (rule mult_qv_le) (use int in simp)
  with cca cpa show ?thesis by linarith
qed

text \<open>The last theorem is for the composition of \<^latex>\<open>\texttt{CTR}\<close> and
  \<^latex>\<open>\texttt{CMAC}\<close> of \<^latex>\<open>Section~\ref{sec:etm-ctr-cmac}\<close>. Its two reductions are the
  reductions of @{text ctr_ind_cpa_prp} and of @{text cmac_upf_prp}.\<close>

theorem ctr_cmac_ind_cca_prp:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "n \<le> 2 ^ 128"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen)
      (etm_rand_encrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>))
      (etm_checked_decrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (\<lambda>(iv, c). length c \<le> n))
      (\<lambda>m. length m = n) \<A>
    \<le> prp_advantage
          (cpa_reduction ctr_gpv n
            (etm_cpa_reduction (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (etm_cca_cpa_reduction n \<A>)))
      + n * q\<^sup>2 / 2 ^ 128 + (q * n)\<^sup>2 / 2 ^ 128
      + qv * (prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
            (upf_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
              (encode_forger etm_bytes
                (etm_upf_reduction \<C>\<T>\<R> n (etm_cca_ctxt_reduction n qv \<A>)))))
        + 3 * ((q + 1) * (n + 1) + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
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
  note cpa = ctr_ind_cpa_prp[OF etm_cpa_reduction_bounded[where T = ?T,
        OF interaction_bounded_by_etm_cca_cpa_reduction[OF assms(1)]]
      etm_cpa_reduction_lossless[OF lossless_etm_cca_cpa_reduction[where n = n,
          OF assms(3)]] assms(4)]
  have V: "(\<lambda>(iv, c). length c \<le> n) = (\<lambda>x. ?V (etm_bytes x))"
    by (auto simp: fun_eq_iff length_etm_bytes)
  have mac: "qv * upf_advantage ?T (\<lambda>(iv, c). length c \<le> n) ?R
      \<le> qv * (prp_advantage
            (cmac_reduction ?V (upf_reduction ?V (encode_forger etm_bytes ?R)))
          + 3 * ((real q + 1) * (real n + 1) + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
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
    note cmac = cmac_upf_prp[OF this bounded lossless]
    show "upf_advantage ?T (\<lambda>(iv, c). length c \<le> n) ?R
      \<le> prp_advantage
            (cmac_reduction ?V (upf_reduction ?V (encode_forger etm_bytes ?R)))
          + 3 * ((real q + 1) * (real n + 1) + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
      unfolding V upf_advantage_mac_encode[OF inj_etm_bytes, where T = "\<C>\<M>\<A>\<C>" and V = ?V]
      using cmac by (simp add: algebra_simps)
  qed
  show ?thesis
    by (rule order_trans[OF cca add_mono[OF cpa mac]])
qed

text \<open>The direct form has the reductions of @{text ctr_ind_cpa_prp} and of
  @{text cmac_upfs_direct_prp}. As in @{text ctr_cmac_ind_cca_direct}, the number @{text "q\<^sub>v"}
  multiplies only the term @{text "1 / 2 ^ 128"}.\<close>

theorem ctr_cmac_ind_cca_direct_prp:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "n \<le> 2 ^ 128"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen)
      (etm_rand_encrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>))
      (etm_checked_decrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (\<lambda>(iv, c). length c \<le> n))
      (\<lambda>m. length m = n) \<A>
    \<le> prp_advantage
          (cpa_reduction ctr_gpv n
            (etm_cpa_reduction (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (etm_cca_cpa_reduction n \<A>)))
      + n * q\<^sup>2 / 2 ^ 128 + (q * n)\<^sup>2 / 2 ^ 128
      + prp_advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
            (upfs_prf_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
              (etm_upfs_reduction \<C>\<T>\<R> n etm_bytes (etm_cca_ctxts_reduction n \<A>))))
      + 3 * ((q + qv) * (n + 1) + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
proof -
  let ?T = "mac_encode etm_bytes \<C>\<M>\<A>\<C>"
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * (n + 1)"
  let ?R = "etm_upfs_reduction \<C>\<T>\<R> n etm_bytes (etm_cca_ctxts_reduction n \<A>)"
  have len: "length (ctr_crypt E c0 xs) = length xs" for E :: "block \<Rightarrow> block" and c0 xs
    by (induct xs arbitrary: c0) simp_all
  have adm: "?V (etm_bytes (iv, mode_encrypt \<C>\<T>\<R> (cipher k) iv m))" if "length m \<le> n"
    for k iv m
    using that by (simp add: length_etm_bytes ctr_def len)
  have V: "(\<lambda>(iv, c). length c \<le> n) = (\<lambda>x. ?V (etm_bytes x))"
    by (auto simp: fun_eq_iff length_etm_bytes)
  note cca = etm_ind_cca_ctxts[where M = "\<C>\<T>\<R>" and T = ?T and V = "\<lambda>(iv, c). length c \<le> n"
      and n = n, OF assms(3)]
  have ctxts: "etm_int_ctxts_advantage \<C>\<T>\<R> ?T (\<lambda>(iv, c). length c \<le> n) n
      (etm_cca_ctxts_reduction n \<A>) = upfs_advantage \<C>\<M>\<A>\<C> ?V ?R"
    unfolding V by (rule etm_int_ctxts[where V = ?V and f = etm_bytes and M = "\<C>\<T>\<R>" and len = n,
        OF adm inj_etm_bytes])
  note cpa = ctr_ind_cpa_prp[OF etm_cpa_reduction_bounded[where T = ?T,
        OF interaction_bounded_by_etm_cca_cpa_reduction[OF assms(1)]]
      etm_cpa_reduction_lossless[OF lossless_etm_cca_cpa_reduction[where n = n,
          OF assms(3)]] assms(4)]
  have b1: "interaction_bounded_by isl ?R q"
    using etm_upfs_reduction_bounded[where Q = id, OF bounded_cca_ctxts_reduction[where Q = id]]
      assms(1) by (simp add: etm_cca_ctxts_reduction_def)
  have b2: "interaction_bounded_by (Not \<circ> isl) ?R qv"
    unfolding etm_cca_ctxts_reduction_def
    by (rule etm_upfs_reduction_bounded[OF bounded_cca_ctxts_reduction[OF assms(2)]])
  have l: "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) ?R"
    unfolding etm_cca_ctxts_reduction_def
    by (rule etm_upfs_reduction_lossless[OF lossless_gpv_full_plus[OF
          lossless_cca_ctxts[OF assms(3)]]])
  have "0 < n + 1"
    by simp
  have mac: "upfs_advantage \<C>\<M>\<A>\<C> ?V ?R
    \<le> prp_advantage (cmac_reduction ?V (upfs_prf_reduction ?V ?R))
      + 3 * ((real q + real qv) * (real n + 1) + 1)\<^sup>2 / 2 ^ 129 + real qv / 2 ^ 128"
    using cmac_upfs_direct_prp[OF \<open>0 < n + 1\<close> b1 b2 l] by (simp add: ac_simps)
  show ?thesis
    using cca cpa mac unfolding ctxts etm_ind_cpa by linarith
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_PRP_Bounds\<close>\<close>
