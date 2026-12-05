subsection \<open>Reduction for MACs as Pseudo-Random Functions\<close>

theory AES_MAC_Reduction
  imports AES_CPA_Reduction
begin

text \<open>\<^latex>\<open>\label{sec:mac-red}\<close>This subsection contains the part that the \<^latex>\<open>\texttt{PRF}\<close> proofs for
  \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> have in common, the steps (R) and (I) of
  \<^latex>\<open>Section~\ref{sec:method}\<close>. With the cipher as oracle, the reduction
  @{const mac_reduction} plays the real game of @{text mac_prf_advantage}; with a
  random function it runs the oracle version of the MAC on the lazily sampled table.\<close>

context block_cipher
begin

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

text \<open>By (R) and (I), the advantage against the MAC is at most the advantage of the reduction
  plus the distance between the game with a random function under the MAC and the game with a
  random function on the messages.\<close>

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

end

end
