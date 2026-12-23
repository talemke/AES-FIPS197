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

text \<open>The bounds on the flag for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> add the counts
  @{text k} of the queries. The sum of the first @{text q} counts is @{text "q \<cdot> (q - 1) / 2"}.\<close>

lemma sum_real_lessThan: "(\<Sum>k<q. real k) = real q * (real q - 1) / 2"
proof (induction q)
  case 0
  then show ?case
    by simp
next
  case (Suc q)
  then show ?case
    by (simp add: algebra_simps)
qed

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

text \<open>The games with uniform answers use a list of @{text n} uniform blocks.\<close>

primrec uniform_blocks :: "nat \<Rightarrow> block list spmf" where
  "uniform_blocks 0 = return_spmf []"
| "uniform_blocks (Suc n) = do {
     y \<leftarrow> spmf_of_set UNIV;
     ys \<leftarrow> uniform_blocks n;
     return_spmf (y # ys)
   }"

lemma lossless_uniform_blocks: "lossless_spmf (uniform_blocks n)"
  by (induct n) simp_all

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

text \<open>The library has no version of the union bound for a bound that changes with the count.
  The next lemma is the union bound for one query. Let the flag be set with probability at most
  @{text R} after every outcome of the oracle that does not set it. Then the flag is set after
  the query with probability at most the sum of @{text R} and the probability to set it in
  this query.\<close>

lemma spmf_bind_le_bad_add:
  fixes p :: "'a spmf" and f :: "'a \<Rightarrow> bool spmf" and b :: "'a \<Rightarrow> bool" and R :: real
  assumes sup: "\<And>z. z \<in> set_spmf p \<Longrightarrow> spmf (f z) True \<le> (if b z then 1 else R)"
    and R: "0 \<le> R"
  shows "spmf (bind_spmf p f) True \<le> spmf (map_spmf b p) True + R"
proof -
  have "ennreal (spmf (bind_spmf p f) True) = \<integral>\<^sup>+ z. ennreal (spmf (f z) True) \<partial>measure_spmf p"
    by (rule ennreal_spmf_bind)
  also have "\<dots> \<le> \<integral>\<^sup>+ z. (indicator {z. b z} z + ennreal R) \<partial>measure_spmf p"
  proof (rule nn_integral_mono_AE)
    show "AE z in measure_spmf p. ennreal (spmf (f z) True) \<le> indicator {z. b z} z + ennreal R"
      unfolding AE_measure_spmf_iff
    proof (intro ballI)
      fix z
      assume z: "z \<in> set_spmf p"
      show "ennreal (spmf (f z) True) \<le> indicator {z. b z} z + ennreal R"
      proof (cases "b z")
        case True
        then have "spmf (f z) True \<le> 1"
          using sup[OF z] by simp
        then have "ennreal (spmf (f z) True) \<le> ennreal 1"
          by simp
        also have "ennreal 1 \<le> 1 + ennreal R"
          by simp
        finally show ?thesis
          using True by simp
      next
        case False
        then have "spmf (f z) True \<le> R"
          using sup[OF z] by simp
        then have "ennreal (spmf (f z) True) \<le> ennreal R"
          using R by simp
        then show ?thesis
          using False by simp
      qed
    qed
  qed
  also have "\<dots> = emeasure (measure_spmf p) {z. b z}
      + ennreal R * emeasure (measure_spmf p) (space (measure_spmf p))"
    by (simp add: nn_integral_add)
  also have "\<dots> \<le> ennreal (spmf (map_spmf b p) True) + ennreal R * 1"
    by (intro add_mono order_refl mult_left_mono measure_spmf.emeasure_space_le_1)
      (simp_all add: ennreal_spmf_map vimage_def)
  finally have h: "ennreal (spmf (bind_spmf p f) True)
      \<le> ennreal (spmf (map_spmf b p) True) + ennreal R"
    by simp
  have pos: "0 \<le> spmf (map_spmf b p) True + R"
    using R by simp
  have "ennreal (spmf (map_spmf b p) True) + ennreal R = ennreal (spmf (map_spmf b p) True + R)"
    using R by simp
  then show ?thesis
    using h pos by (simp del: ennreal_plus)
qed

text \<open>The lemma @{text flag_count_bound_dep_aux} bounds the flag for a given number @{text n} of
  remaining queries. The bound for one query depends on the count of the state. This count
  grows by at most one for each query. The bound @{text p} for one query is monotone in the
  count.

  The proof is an induction on @{text n}. The bound for the first query is
  @{text "p (cnt s)"}. The queries that remain have the count @{text "cnt s + 1"} at most.\<close>

lemma flag_count_bound_dep_aux:
  fixes lim :: nat and cnt :: "'s \<Rightarrow> nat" and p :: "nat \<Rightarrow> real"
  assumes inv: "callee_invariant oracle I"
    and count: "\<And>s x y s'. (y, s') \<in> set_spmf (oracle s x) \<Longrightarrow> I s \<Longrightarrow> cnt s' \<le> Suc (cnt s)"
    and step: "\<And>s x. I s \<Longrightarrow> \<not> bad s \<Longrightarrow> cnt s < lim \<Longrightarrow>
      spmf (map_spmf (bad \<circ> snd) (oracle s x)) True \<le> p (cnt s)"
    and p: "\<And>k. 0 \<le> p k" and mono: "mono p"
    and bound: "interaction_any_bounded_by gpv (enat n)" and I: "I s" and nb: "\<not> bad s"
    and cn: "cnt s + n \<le> lim"
  shows "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle gpv s)) True \<le> (\<Sum>i<n. p (cnt s + i))"
  using bound I nb cn
proof (induction n arbitrary: gpv s)
  case (0 gpv s)
  have pure: "\<exists>x. g = Pure x" if g: "g \<in> set_spmf (the_gpv gpv)" for g
  proof (cases g)
    case (Pure x)
    then show ?thesis
      by simp
  next
    case (IO out c)
    then have "IO out c \<in> set_spmf (the_gpv gpv)"
      using g by simp
    from interaction_bounded_by_contD[OF 0(1) this] show ?thesis
      by simp
  qed
  have "True \<notin> set_spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle gpv s))"
  proof
    assume "True \<in> set_spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle gpv s))"
    then obtain x s' where xs: "(x, s') \<in> set_spmf (exec_gpv oracle gpv s)" and bs: "bad s'"
      by auto
    have unfold: "exec_gpv oracle gpv s = bind_spmf (the_gpv gpv) (case_generat
        (\<lambda>x. return_spmf (x, s))
        (\<lambda>out c. bind_spmf (oracle s out) (\<lambda>(x, y). exec_gpv oracle (c x) y)))"
      by (rule exec_gpv_simps)
    from xs obtain g where g: "g \<in> set_spmf (the_gpv gpv)"
      and gx: "(x, s') \<in> set_spmf (case_generat (\<lambda>x. return_spmf (x, s))
        (\<lambda>out c. bind_spmf (oracle s out) (\<lambda>(x, y). exec_gpv oracle (c x) y)) g)"
      unfolding unfold set_bind_spmf by auto
    from pure[OF g] obtain y where "g = Pure y"
      by blast
    with gx have "s' = s"
      by simp
    then show False
      using 0(3) bs by blast
  qed
  then have "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle gpv s)) True = 0"
    by (simp add: spmf_eq_0_set_spmf)
  then show ?case
    by (simp add: o_def)
next
  case (Suc m gpv s)
  have unfold: "exec_gpv oracle gpv s = bind_spmf (the_gpv gpv) (case_generat
      (\<lambda>x. return_spmf (x, s))
      (\<lambda>out c. bind_spmf (oracle s out) (\<lambda>(x, y). exec_gpv oracle (c x) y)))"
    by (rule exec_gpv_simps)
  have R0: "0 \<le> (\<Sum>i<Suc m. p (cnt s + i))"
    by (simp add: sum_nonneg p)
  have cont: "interaction_bounded_by' (\<lambda>_. True) (c x) m"
    if IO: "IO out c \<in> set_spmf (the_gpv gpv)" for out c x
  proof -
    have "interaction_bounded_by (\<lambda>_. True) (c x) (enat (Suc m) - 1)"
      using interaction_bounded_by_contD[OF Suc(2) IO TrueI] by blast
    then show ?thesis
      by (simp add: one_enat_def)
  qed
  have io: "spmf (bind_spmf (oracle s out)
        (\<lambda>z. map_spmf (bad \<circ> snd) (exec_gpv oracle (c (fst z)) (snd z)))) True
      \<le> (\<Sum>i<Suc m. p (cnt s + i))"
    if IO: "IO out c \<in> set_spmf (the_gpv gpv)" for out c
  proof -
    let ?R = "\<Sum>i<m. p (cnt s + Suc i)"
    have R: "0 \<le> ?R"
      by (simp add: sum_nonneg p)
    have sup: "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle (c (fst z)) (snd z))) True
        \<le> (if bad (snd z) then 1 else ?R)" if z: "z \<in> set_spmf (oracle s out)" for z
    proof (cases "bad (snd z)")
      case True
      then show ?thesis
        by (simp add: pmf_le_1)
    next
      case False
      obtain x s' where zz: "z = (x, s')"
        by (cases z)
      have zs: "(x, s') \<in> set_spmf (oracle s out)"
        using z zz by simp
      have Is': "I s'"
        by (rule callee_invariant_on.callee_invariant[OF inv zs Suc(3)]) simp
      have c1: "cnt s' \<le> Suc (cnt s)"
        by (rule count[OF zs Suc(3)])
      have "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle (c x) s')) True
          \<le> (\<Sum>i<m. p (cnt s' + i))"
        by (rule Suc(1)[OF cont[OF IO] Is']) (use False zz Suc(5) c1 in simp_all)
      also have "\<dots> \<le> ?R"
        by (rule sum_mono) (use c1 in \<open>auto intro: monoD[OF mono]\<close>)
      finally show ?thesis
        using False zz by simp
    qed
    have "spmf (bind_spmf (oracle s out)
        (\<lambda>z. map_spmf (bad \<circ> snd) (exec_gpv oracle (c (fst z)) (snd z)))) True
      \<le> spmf (map_spmf (\<lambda>z. bad (snd z)) (oracle s out)) True + ?R"
      by (rule spmf_bind_le_bad_add[OF sup R])
    also have "\<dots> \<le> p (cnt s) + ?R"
      using step[OF Suc(3) Suc(4), of out] Suc(5) by (simp add: o_def)
    also have "\<dots> = (\<Sum>i<Suc m. p (cnt s + i))"
      by (subst sum.lessThan_Suc_shift) simp
    finally show ?thesis .
  qed
  have e1: "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle gpv s)) True =
      spmf (bind_spmf (the_gpv gpv) (\<lambda>g. map_spmf (bad \<circ> snd) (case_generat
        (\<lambda>x. return_spmf (x, s))
        (\<lambda>out c. bind_spmf (oracle s out) (\<lambda>(x, y). exec_gpv oracle (c x) y)) g))) True"
    by (subst unfold) (simp add: map_bind_spmf o_def)
  have e2: "spmf (map_spmf (bad \<circ> snd) (case g of Pure x \<Rightarrow> return_spmf (x, s)
        | IO out c \<Rightarrow> bind_spmf (oracle s out) (\<lambda>(x, y). exec_gpv oracle (c x) y))) True
      \<le> (\<Sum>i<Suc m. p (cnt s + i))" if g: "g \<in> set_spmf (the_gpv gpv)" for g
  proof (cases g)
    case (Pure x)
    then show ?thesis
      using Suc(4) R0 by simp
  next
    case (IO out c)
    then have "IO out c \<in> set_spmf (the_gpv gpv)"
      using g by simp
    from io[OF this] show ?thesis
      using IO by (simp add: map_bind_spmf o_def split_def)
  qed
  show ?case
    unfolding e1 by (rule spmf_bind_leI[OF e2 R0])
qed

text \<open>Lemma @{text flag_count_bound_dep} is the variant of @{text flag_count_bound} with a bound
  @{text "p (cnt s)"} for one query. The bound is monotone in the count, and the count is at
  most @{text "cnt s\<^sub>0 + k"} before query number @{text k}. Therefore the probability of the
  flag is at most the sum of @{text "p (cnt s\<^sub>0 + k)"} for @{text "k < q"}. For a constant
  bound @{text p}, the sum is @{text "p \<cdot> q"} and the result is that of @{text flag_count_bound}.\<close>

lemma flag_count_bound_dep:
  fixes q :: nat and cnt :: "'s \<Rightarrow> nat" and p :: "nat \<Rightarrow> real"
  assumes inv: "callee_invariant oracle I" and I0: "I s0" and nb0: "\<not> bad s0"
    and bound: "interaction_any_bounded_by \<A> q"
    and count: "\<And>s x y s'. (y, s') \<in> set_spmf (oracle s x) \<Longrightarrow> I s \<Longrightarrow> cnt s' \<le> Suc (cnt s)"
    and step: "\<And>s x. I s \<Longrightarrow> \<not> bad s \<Longrightarrow> cnt s < q + cnt s0 \<Longrightarrow>
      spmf (map_spmf (bad \<circ> snd) (oracle s x)) True \<le> p (cnt s)"
    and p: "\<And>k. 0 \<le> p k" and mono: "mono p"
  shows "spmf (map_spmf (bad \<circ> snd) (exec_gpv oracle \<A> s0)) True \<le> (\<Sum>k<q. p (cnt s0 + k))"
proof (rule flag_count_bound_dep_aux[OF inv count step p mono bound I0 nb0])
  show "cnt s0 + q \<le> q + cnt s0"
    by (rule order_eq_refl) (rule add.commute)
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
