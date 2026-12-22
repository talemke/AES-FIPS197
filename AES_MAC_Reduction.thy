subsection \<open>Reduction for MACs as Pseudo-Random Functions\<close>

text \<open>\<^latex>\<open>\label{sec:mac-red}\<close>This subsection contains the general part of the
  \<^latex>\<open>\texttt{PRF}\<close> proofs for the MACs. This part has the steps (R) and (I) of
  \<^latex>\<open>Section~\ref{sec:method}\<close> for the reduction @{text mac_reduction}, which the proof
  for \<^latex>\<open>\texttt{CBC-MAC}\<close> uses. The reduction for \<^latex>\<open>\texttt{CMAC}\<close> has a state,
  and \<^latex>\<open>Section~\ref{sec:cmac}\<close> proves these two steps for it. The last lemma of this
  subsection is the common end of the two proofs. It combines the steps (B) and (C).\<close>

theory AES_MAC_Reduction
  imports AES_Security
begin \<comment> \<open>begin-theory \<open>AES_MAC_Reduction\<close>\<close>

text \<open>With the cipher as oracle, the reduction @{const mac_reduction} plays the real game of
  @{text mac_prf_advantage}. With a random function, it runs the oracle version of the MAC on the
  lazily sampled table.\<close>

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

definition mac_rf_oracle ::
    "('m \<Rightarrow> 't bc_gpv) \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't option, block \<rightharpoonup> block) callee" where
  "mac_rf_oracle mac V = (\<lambda>\<sigma> x.
     if V x then exec_gpv cipher_prf.random_oracle (mac x) \<sigma> \<bind> (\<lambda>(t, \<sigma>'). return_spmf (Some t, \<sigma>'))
     else return_spmf (None, \<sigma>))"

lemma mac_reduction_game_0:
  assumes "\<And>k x. V x \<Longrightarrow>
      exec_gpv (cipher_prf.prf_oracle k) (mac x) () = return_spmf (mac_tag M (cipher k) x, ())"
  shows "cipher_prf.game_0 (mac_reduction mac V \<A>) = key_gen \<bind>
      (\<lambda>k. run_gpv (mac_oracle M V k) \<A> ())"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_0_def mac_reduction_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
      rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>_ _. True"]],
      auto simp: mac_oracle_def assms map_spmf_conv_bind_spmf intro!: rel_spmf_bind_reflI)

lemma mac_reduction_game_1:
  "cipher_prf.game_1 (mac_reduction mac V \<A>) = run_gpv (mac_rf_oracle mac V) \<A> Map.empty"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_1_def mac_reduction_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
      rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. snd s1 = s2"]],
      auto simp: mac_rf_oracle_def map_spmf_conv_bind_spmf split_def intro!: rel_spmf_bind_reflI)

text \<open>By (R) and (I), the advantage against the MAC is at most the sum of two values. The first
  value is the advantage of the reduction. The second value is the distance between two games. The
  first game uses a random function under the MAC. The second game uses a random function on the
  messages.\<close>

lemma mac_prf_advantage_le_rf:
  assumes "\<And>k x. V x \<Longrightarrow>
      exec_gpv (cipher_prf.prf_oracle k) (mac x) () = return_spmf (mac_tag M (cipher k) x, ())"
    and "\<bar>spmf (run_gpv (mac_rf_oracle mac V) \<A> Map.empty) True - spmf
        (run_gpv (rf_oracle V) \<A> Map.empty) True\<bar> \<le> e"
  shows "mac_prf_advantage M V \<A> \<le> cipher_prf.advantage (mac_reduction mac V \<A>) + e"
proof -
  have "cipher_prf.advantage (mac_reduction mac V \<A>)
      = \<bar>spmf (key_gen \<bind> (\<lambda>k. run_gpv (mac_oracle M V k) \<A> ())) True
        - spmf (run_gpv (mac_rf_oracle mac V) \<A> Map.empty) True\<bar>"
    by (simp add: cipher_prf.advantage_def mac_reduction_game_0[OF assms(1)] mac_reduction_game_1)
  with assms(2) show ?thesis
    unfolding mac_prf_advantage_def by linarith
qed

text \<open>The proofs for \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> bound the distance
  between the two games in the same way. Each proof has two oracles with a flag. The two oracles
  agree until their flags are set (B). An invariant of the second oracle shows that its flag
  implies a collision. Therefore a bound on the probability of a collision (C) and the
  fundamental lemma bound the distance.\<close>

lemma flag_coll_distance:
  assumes coupling: "rel_spmf (\<lambda>(a, t1) (a', t2). bad1 t1 = bad2 t2 \<and> (\<not> bad2 t2 \<longrightarrow> a = a'))
      (exec_gpv O1 \<A> s1) (exec_gpv O2 \<A> s2)"
    and inv: "callee_invariant O2 I" and init: "I s2"
    and flag: "\<And>s. I s \<Longrightarrow> bad2 s \<Longrightarrow> coll s"
    and coll: "spmf (map_spmf (\<lambda>x. coll (snd x)) (exec_gpv O2 \<A> s2)) True \<le> e"
  shows "\<bar>spmf (run_gpv O1 \<A> s1) True - spmf (run_gpv O2 \<A> s2) True\<bar> \<le> e"
proof -
  let ?P = "exec_gpv O1 \<A> s1" and ?Q = "exec_gpv O2 \<A> s2"
  have rel: "rel_spmf (\<lambda>x y. bad1 (snd x) = bad2 (snd y) \<and> (\<not> bad2 (snd y) \<longrightarrow> fst x = fst y)) ?P ?Q"
    by (rule rel_spmf_mono[OF coupling]) auto
  have fl: "bad2 s \<longrightarrow> coll s" if "(a, s) \<in> set_spmf ?Q" for a s
  proof -
    have "I s"
      by (rule callee_invariant_on.exec_gpv_invariant[OF inv that init]) simp
    then show ?thesis
      using flag by blast
  qed
  have mono: "measure (measure_spmf ?Q) {y. bad2 (snd y)}
      \<le> measure (measure_spmf ?Q) {y. coll (snd y)}"
    by (rule measure_spmf_mono_support) (use fl in auto)
  have bad: "measure (measure_spmf ?P) {x. bad1 (snd x)} \<le> e"
    using fundamental_lemma_bad[OF rel] mono coll
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  show ?thesis
    using fundamental_lemma[OF rel] bad
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_MAC_Reduction\<close>\<close>
