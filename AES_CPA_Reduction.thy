subsection \<open>Reduction for IND-CPA\<close>

text \<open>\<^latex>\<open>\label{sec:cpa-red}\<close>This subsection contains the part that the \<^latex>\<open>\texttt{IND-CPA}\<close> proofs
  for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> have in common. This part has the steps
  (R) and (I) of \<^latex>\<open>Section~\ref{sec:method}\<close>. It also has the general form of the steps (B),
  (C) and (H). These are the coupling of two oracles until a flag is set, the union bound for the
  flag, and the argument for one half.\<close>

theory AES_CPA_Reduction
  imports AES_Security
begin \<comment> \<open>begin-theory \<open>AES_CPA_Reduction\<close>\<close>

text \<open>The reduction @{const cpa_reduction} runs the adversary with the oracle version of a mode.
  If the cipher is the oracle, the reduction plays the left-or-right game of the mode. If a
  random function is the oracle, the reduction plays a game whose oracle runs the mode on the
  lazily sampled table.\<close>

text \<open>The next lemmas are about XOR on blocks. XOR with a fixed block can be canceled. The
  one-time pad on one block maps the uniform distribution to itself.\<close>

lemma xor_left_cancel_block: "((x :: block) XOR a = x XOR b) \<longleftrightarrow> a = b"
  by (auto simp: bit_eq_iff bit_xor_iff)

lemma xor_right_cancel_block: "(a XOR (x :: block) = b XOR x) \<longleftrightarrow> a = b"
  by (auto simp: bit_eq_iff bit_xor_iff)

lemma xor_uniform_block:
    "map_spmf (\<lambda>y. x XOR y) (spmf_of_set UNIV) = spmf_of_set (UNIV :: block set)"
proof -
  have "inj (\<lambda>y :: block. x XOR y)"
    by (rule injI) (simp add: xor_left_cancel_block)
  moreover have "range (\<lambda>y :: block. x XOR y) = UNIV"
    by (auto intro: image_eqI[where x = "x XOR _"])
  ultimately show ?thesis
    by simp
qed

text \<open>If one event implies another event on the support of a distribution, then the first event
  is at most as probable as the second event.\<close>

lemma measure_spmf_mono_support:
  "(\<And>x. x \<in> set_spmf p \<Longrightarrow> P x \<Longrightarrow> Q x) \<Longrightarrow>
    measure (measure_spmf p) {x. P x} \<le> measure (measure_spmf p) {x. Q x}"
  by (rule measure_spmf.finite_measure_mono_AE) auto

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

definition cpa_rf_oracle :: "('iv::finite \<Rightarrow> block list \<Rightarrow> block list bc_gpv) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow>
    (block list \<times> block list, ('iv \<times> block list) option, block \<rightharpoonup> block) callee" where
  "cpa_rf_oracle enc len b = (\<lambda>\<sigma> (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then do {
       iv \<leftarrow> spmf_of_set UNIV;
       (c, \<sigma>') \<leftarrow> exec_gpv cipher_prf.random_oracle (enc iv (if b then m0 else m1)) \<sigma>;
       return_spmf (Some (iv, c), \<sigma>')
     } else return_spmf (None, \<sigma>))"

definition cpa_rf_game :: "('iv::finite \<Rightarrow> block list \<Rightarrow> block list bc_gpv) \<Rightarrow> nat \<Rightarrow>
    'iv cpa_adversary \<Rightarrow> bool spmf" where
  "cpa_rf_game enc len \<A> = do {
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (cpa_rf_oracle enc len b) \<A> Map.empty;
     return_spmf (b' = b)
   }"

text \<open>The next lemma is step (R). If the oracle version of the mode computes the mode when the
  cipher is the oracle, the reduction plays the left-or-right game.\<close>

lemma cpa_reduction_game_0:
  assumes "\<And>k iv m. exec_gpv (cipher_prf.prf_oracle k) (enc iv m) () =
    return_spmf (mode_encrypt M (cipher k) iv m, ())"
  shows "cipher_prf.game_0 (cpa_reduction enc len \<A>) = ind_cpa_game M len \<A>"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_0_def cpa_reduction_def ind_cpa_game_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] assms cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
      rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>_ _. True"]],
      auto simp: lr_oracle_def map_spmf_conv_bind_spmf intro!: rel_spmf_bind_reflI)

text \<open>The next lemma is step (I). If a random function is the oracle, the reduction plays the
  game @{text cpa_rf_game}.\<close>

lemma cpa_reduction_game_1:
  "cipher_prf.game_1 (cpa_reduction enc len \<A>) = cpa_rf_game enc len \<A>"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_1_def cpa_reduction_def cpa_rf_game_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
      rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. snd s1 = s2"]],
      auto simp: cpa_rf_oracle_def map_spmf_conv_bind_spmf split_def intro!: rel_spmf_bind_reflI)

text \<open>The next lemma is step (H). A terminating adversary wins a game with probability one half
  if the oracle of the game does not depend on the hidden bit.\<close>

lemma coin_game_half:
  fixes p :: "bool spmf"
  assumes "lossless_spmf p"
  shows "spmf (coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>x. x = b) p)) True = 1 / 2"
proof -
  have "spmf (coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>x. x = b) p)) True
      = (spmf (map_spmf (\<lambda>x. x = True) p) True + spmf (map_spmf (\<lambda>x. x = False) p) True) / 2"
    by (simp add: spmf_bind integral_spmf_of_set UNIV_bool)
  also have "spmf (map_spmf (\<lambda>x. x = False) p) True = spmf p False"
    using spmf_map_inj'[of Not p False] by (simp add: inj_on_def o_def)
  also have "spmf p False = 1 - spmf p True"
    by (rule spmf_False_conv_True[OF assms])
  finally show ?thesis
    by simp
qed

text \<open>The games with uniform answers need two tools. The first tool is a list of @{text n}
  uniform blocks. The second tool is a coupling of two terminating distributions that relates every
  pair of outcomes.\<close>

primrec uniform_blocks :: "nat \<Rightarrow> block list spmf" where
  "uniform_blocks 0 = return_spmf []"
| "uniform_blocks (Suc n) = do {
     y \<leftarrow> spmf_of_set UNIV;
     ys \<leftarrow> uniform_blocks n;
     return_spmf (y # ys)
   }"

lemma lossless_uniform_blocks: "lossless_spmf (uniform_blocks n)"
  by (induct n) simp_all

lemma rel_spmf_lossless:
  assumes "lossless_spmf p" and "lossless_spmf q"
    and "\<And>x y. x \<in> set_spmf p \<Longrightarrow> y \<in> set_spmf q \<Longrightarrow> R x y"
  shows "rel_spmf R p q"
proof -
  have "rel_spmf R (map_spmf fst (pair_spmf p q)) (map_spmf snd (pair_spmf p q))"
    unfolding spmf_rel_map by (rule rel_spmf_reflI) (auto intro: assms(3))
  then show ?thesis
    using assms(1,2) by (simp add: lossless_weight_spmfD)
qed

text \<open>By (R) and (I), the advantage against the mode is at most the sum of two values. The
  first value is the advantage of the reduction. The second value is the distance of the game
  with a random function from one half.\<close>

lemma ind_cpa_advantage_le_rf:
  assumes "\<And>k iv m. exec_gpv (cipher_prf.prf_oracle k) (enc iv m) () =
    return_spmf (mode_encrypt M (cipher k) iv m, ())"
    and "\<bar>spmf (cpa_rf_game enc len \<A>) True - 1 / 2\<bar> \<le> e"
  shows "ind_cpa_advantage M len \<A> \<le> cipher_prf.advantage (cpa_reduction enc len \<A>) + e"
proof -
  have "cipher_prf.advantage (cpa_reduction enc len \<A>)
      = \<bar>spmf (ind_cpa_game M len \<A>) True - spmf (cpa_rf_game enc len \<A>) True\<bar>"
    by (simp add: cipher_prf.advantage_def cpa_reduction_game_0[OF assms(1)] cpa_reduction_game_1)
  with assms(2) show ?thesis
    unfolding ind_cpa_advantage_def by linarith
qed

text \<open>The proofs for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> bound the distance of
  @{text cpa_rf_game} from one half by the same game hops. Each proof rewrites the game with a
  random function with an oracle @{text "O\<^sub>1"}, which has a flag as additional state. A second
  oracle @{text "O\<^sub>2"} answers with uniform blocks. The two oracles agree until their flags are
  set (B). In the instances, the suffix @{text rf} marks @{text "O\<^sub>1"}, and the suffix
  @{text ot} (one-time pad) marks @{text "O\<^sub>2"}.

  The answers of @{text "O\<^sub>2"} do not depend on the hidden bit, so the game of
  @{text "O\<^sub>2"} is won with probability one half (H). Counting queries bounds the flag of
  @{text "O\<^sub>2"} (C). Therefore the fundamental lemma bounds the distance by the probability of
  the flag.

  Lemma @{text flag_count_bound} is the union bound of step (C). One answer of the oracle
  increases the function @{text cnt} by at most one. The invariant @{text I} holds for every
  reachable state. The number @{text p} bounds the probability that one query sets the flag
  while @{text cnt} is less than its initial value plus @{text q}.

  Lemma @{text cpa_rf_flag_bound} combines the steps (B) and (H). It takes the bound of step (C)
  as the assumption @{text bad}. The relation @{text X} relates the states of @{text "O\<^sub>1"} and
  @{text "O\<^sub>2"}. The assumption @{text indep} states that the result of the adversary with
  @{text "O\<^sub>2"} does not depend on the hidden bit.\<close>

lemma flag_count_bound:
  assumes inv: "callee_invariant oracle I" and I0: "I s0" and nb0: "\<not> bad s0"
    and bound: "interaction_any_bounded_by \<A> q"
    and count: "\<And>s x y s'. (y, s') \<in> set_spmf (oracle s x) \<Longrightarrow> I s \<Longrightarrow> cnt s' \<le> Suc (cnt s)"
    and step: "\<And>s x. I s \<Longrightarrow> \<not> bad s \<Longrightarrow> cnt s < q + cnt s0 \<Longrightarrow>
      spmf (map_spmf (bad \<circ> snd) (oracle s x)) True \<le> p"
    and p: "0 \<le> p"
  shows "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle \<A> s0)) True \<le> p * q"
proof -
  have "ennreal (spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle \<A> s0)) True) \<le> ennreal p * enat q"
  proof (rule callee_invariant_on.interaction_bounded_by_exec_gpv_bad_count[
        where count = cnt and bad = bad, OF inv bound I0 nb0])
    show "cnt s' \<le> Suc (cnt s)" if "(y, s') \<in> set_spmf (oracle s x)" and "I s" for s x y s'
      using that by (rule count)
    show "spmf (map_spmf (bad \<circ> snd) (oracle s' x)) True \<le> p"
      if "I s'" and "\<not> bad s'" and "enat (cnt s') < enat q + enat (cnt s0)" for s' x
      using that by (intro step) simp_all
  qed (simp_all add: p)
  also have "ennreal p * enat q = ennreal (p * q)"
    using p by (simp add: ennreal_of_nat_eq_real_of_nat ennreal_mult)
  finally show ?thesis
    using p by simp
qed

lemma cpa_rf_flag_bound:
  assumes game: "cpa_rf_game enc len \<A> = coin_spmf \<bind> (\<lambda>b.
      exec_gpv (O1 b) \<A> s1 \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
    and X: "X s1 s2" and bad0: "bad1 s1 = bad2 s2"
    and step: "\<And>b t1 t2 x. X t1 t2 \<Longrightarrow> rel_spmf (\<lambda>(a, t1') (a', t2').
      bad1 t1' = bad2 t2' \<and> (\<not> bad2 t2' \<longrightarrow> a = a' \<and> X t1' t2')) (O1 b t1 x) (O2 b t2 x)"
    and inv1: "\<And>b. callee_invariant (O1 b) bad1" and inv2: "\<And>b. callee_invariant (O2 b) bad2"
    and ll1: "\<And>b t x. lossless_spmf (O1 b t x)" and ll2: "\<And>b t x. lossless_spmf (O2 b t x)"
    and ll: "lossless_gpv \<I>_full \<A>"
    and indep: "\<And>b. map_spmf fst (exec_gpv (O2 b) \<A> s2) = P"
    and bad: "\<And>b. spmf (map_spmf (bad2 \<circ> snd) (exec_gpv (O2 b) \<A> s2)) True \<le> e"
  shows "\<bar>spmf (cpa_rf_game enc len \<A>) True - 1 / 2\<bar> \<le> e"
proof -
  define P_RF where "P_RF = bind_spmf coin_spmf (\<lambda>b. map_spmf (\<lambda>(a, t). (a = b, bad1 t))
    (exec_gpv (O1 b) \<A> s1))"
  define P_OT where "P_OT = bind_spmf coin_spmf (\<lambda>b. map_spmf (\<lambda>(a, t). (a = b, bad2 t))
    (exec_gpv (O2 b) \<A> s2))"
  have coupling: "rel_spmf (\<lambda>(a, t1) (a', t2). bad1 t1 = bad2 t2 \<and> (\<not> bad2 t2 \<longrightarrow> a = a'))
      (exec_gpv (O1 b) \<A> s1) (exec_gpv (O2 b) \<A> s2)" for b
    by (rule exec_gpv_oracle_bisim_bad_full[where X = X, OF X bad0 step inv1 inv2 ll1 ll2 ll])
      auto
  have rel: "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y)) P_RF P_OT"
    unfolding P_RF_def P_OT_def
    by (intro rel_spmf_bind_reflI, unfold spmf_rel_map, rule rel_spmf_mono[OF coupling]) auto
  have "cpa_rf_game enc len \<A> = map_spmf fst P_RF"
    by (simp add: game P_RF_def map_bind_spmf o_def spmf.map_comp split_def
        map_spmf_conv_bind_spmf)
  then have rf: "spmf (cpa_rf_game enc len \<A>) True = measure (measure_spmf P_RF) {x. fst x}"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  have "lossless_spmf P"
    using indep[of True] lossless_exec_gpv[OF ll ll2] by fastforce
  then have half: "spmf (coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>x. x = b) P)) True = 1 / 2"
    by (rule coin_game_half)
  have "map_spmf (\<lambda>x. fst x = b) (exec_gpv (O2 b) \<A> s2) = map_spmf (\<lambda>x. x = b) P" for b
    using arg_cong[OF indep[of b], where f = "map_spmf (\<lambda>x. x = b)"]
    by (simp only: spmf.map_comp o_def)
  then have P_OT: "map_spmf fst P_OT = coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>x. x = b) P)"
    by (simp add: P_OT_def map_bind_spmf o_def spmf.map_comp split_def)
  have "measure (measure_spmf P_OT) {x. fst x} = spmf (map_spmf fst P_OT) True"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "\<dots> = spmf (coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>x. x = b) P)) True"
    by (simp only: P_OT)
  finally have ot: "measure (measure_spmf P_OT) {x. fst x} = 1 / 2"
    using half by simp
  have "measure (measure_spmf P_OT) {x. snd x} = spmf (map_spmf snd P_OT) True"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "\<dots> \<le> e"
    unfolding P_OT_def map_bind_spmf o_def
  proof (rule spmf_bind_leI)
    fix b
    show "spmf (map_spmf snd (map_spmf (\<lambda>(a, t). (a = b, bad2 t)) (exec_gpv (O2 b) \<A> s2))) True
        \<le> e"
      using bad[of b] by (simp add: spmf.map_comp o_def split_def)
  qed (rule order_trans[OF pmf_nonneg bad])
  finally have "measure (measure_spmf P_RF) {x. snd x} \<le> e"
    using fundamental_lemma_bad[OF rel] by simp
  then show ?thesis
    using fundamental_lemma[OF rel] by (simp add: rf ot)
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CPA_Reduction\<close>\<close>
