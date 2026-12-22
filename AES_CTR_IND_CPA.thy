subsection \<open>CTR with a Random IV is IND-CPA\<close>

text \<open>\<^latex>\<open>\label{sec:ctr}\<close>This subsection proves that \<^latex>\<open>\texttt{CTR}\<close> with a uniformly random
  IV is \<^latex>\<open>\texttt{IND-CPA}\<close>. The IV of \<^latex>\<open>\texttt{CTR}\<close> is the first counter block. Let
  the adversary make at most @{text q} queries of at most @{text len} blocks each. Then its
  advantage is at most the \<^latex>\<open>\texttt{PRF}\<close> advantage of the reduction plus
  \<^latex>\<open>\mbox{\<close>@{text "len \<cdot> q\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"}\<^latex>\<open>}\<close> (theorem @{text ctr_ind_cpa}).
  \<^citet>\<open>\<open>Theorem 11\<close> in BDJR97\<close> prove a bound of this form for counter mode with a random
  start value. The collision term bounds the probability that the counter blocks of two queries
  overlap.

  The theorem assumes that @{text len} is at most @{text "2\<^sup>1\<^sup>2\<^sup>8"}, the number of different
  counter blocks. Then the counter blocks of one message are distinct. The analysis of counter
  blocks that are formed from a nonce is part of \<^latex>\<open>\texttt{CCM}\<close>
  (\<^latex>\<open>Section~\ref{sec:ccm}\<close>).

  The proof follows the steps of \<^latex>\<open>Section~\ref{sec:method}\<close> with three games:
    \<^item> The game @{text cpa_rf_game} of the reduction with a random function.
    \<^item> The same game with the runs of counter blocks and a flag for an overlap as additional
      state.
    \<^item> A game that answers with uniform blocks.

  The last two games agree until the flag is set. In the last game, the answers do not depend on
  the hidden bit.\<close>

theory AES_CTR_IND_CPA
  imports AES_CPA_Reduction
begin \<comment> \<open>begin-theory \<open>AES_CTR_IND_CPA\<close>\<close>

unbundle bit_operations_syntax

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>A run of \<^latex>\<open>\texttt{CTR}\<close> starts at the counter block @{text c0} and uses @{text n} counter
  blocks. Two runs overlap if they share a counter block.\<close>

definition ctr_overlap :: "block \<Rightarrow> nat \<Rightarrow> block \<times> nat \<Rightarrow> bool" where
  "ctr_overlap c0 n r \<longleftrightarrow> (\<exists>i < n. \<exists>j < snd r. c0 + of_nat i = fst r + of_nat j)"

definition ctr_counters :: "(block \<times> nat) set \<Rightarrow> block set" where
  "ctr_counters R = (\<Union>(c0, n) \<in> R. (\<lambda>i. c0 + of_nat i) ` {..<n})"

definition ctr_rf_oracle :: "nat \<Rightarrow> bool \<Rightarrow> (block list \<times> block list, (block \<times> block list) option,
    (block \<rightharpoonup> block) \<times> (block \<times> nat) set \<times> bool) callee" where
  "ctr_rf_oracle len b = (\<lambda>(\<sigma>, R, bad) (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then do {
       iv \<leftarrow> spmf_of_set UNIV;
       (c, \<sigma>') \<leftarrow> exec_gpv cipher_prf.random_oracle (ctr_gpv iv (if b then m0 else m1)) \<sigma>;
       return_spmf (Some (iv, c), \<sigma>', insert (iv, length m0) R,
         bad \<or> (\<exists>r \<in> R. ctr_overlap iv (length m0) r))
     } else return_spmf (None, \<sigma>, R, bad))"

definition ctr_ot_oracle :: "nat \<Rightarrow> (block list \<times> block list, (block \<times> block list) option,
    (block \<times> nat) set \<times> bool) callee" where
  "ctr_ot_oracle len = (\<lambda>(R, bad) (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then do {
       iv \<leftarrow> spmf_of_set UNIV;
       c \<leftarrow> uniform_blocks (length m0);
       return_spmf (Some (iv, c), insert (iv, length m0) R,
         bad \<or> (\<exists>r \<in> R. ctr_overlap iv (length m0) r))
     } else return_spmf (None, R, bad))"

text \<open>The next lemma is for step (R). If the cipher is the oracle, @{const ctr_gpv} computes
  \<^latex>\<open>\texttt{CTR}\<close>.\<close>

lemma exec_prf_ctr_gpv:
  "exec_gpv (cipher_prf.prf_oracle k) (ctr_gpv c0 xs) () =
      return_spmf (ctr_crypt (cipher k) c0 xs, ())"
  by (induct xs arbitrary: c0) (simp_all add: exec_gpv_bind cipher_prf.prf_oracle_def)

text \<open>On fresh counter blocks, the random function gives uniform ciphertext blocks. Its
  table grows by exactly these counter blocks. The counter blocks of one run are distinct because
  the message has at most @{text "2\<^sup>1\<^sup>2\<^sup>8"} blocks.\<close>

lemma exec_rf_ctr_gpv:
  assumes "length xs \<le> 2 ^ 128" and "\<forall>i < length xs. c0 + of_nat i \<notin> dom \<sigma>"
  shows "rel_spmf (\<lambda>(c, \<sigma>') c'. c = c' \<and> dom \<sigma>' = dom \<sigma> \<union> (\<lambda>i. c0 + of_nat i) ` {..<length xs})
    (exec_gpv cipher_prf.random_oracle (ctr_gpv c0 xs) \<sigma>) (uniform_blocks (length xs))"
  using assms
proof (induct xs arbitrary: c0 \<sigma>)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have c0: "c0 \<notin> dom \<sigma>"
    using Cons.prems(2)[rule_format, of 0] by simp
  have ne: "c0 + 1 + of_nat i \<noteq> c0" if "i < length xs" for i
  proof
    assume "c0 + 1 + of_nat i = c0"
    then have "(of_nat (Suc i) :: block) = 0"
      by (simp add: add.assoc add.commute)
    moreover have "(of_nat (Suc i) :: block) \<noteq> 0"
      by (rule of_nat_neq_0) (use that Cons.prems(1) in simp_all)
    ultimately show False
      by simp
  qed
  have IH: "rel_spmf (\<lambda>(c, \<sigma>') c'. c = c' \<and>
        dom \<sigma>' = dom (\<sigma>(c0 \<mapsto> y)) \<union> (\<lambda>i. c0 + 1 + of_nat i) ` {..<length xs})
      (exec_gpv cipher_prf.random_oracle (ctr_gpv (c0 + 1) xs) (\<sigma>(c0 \<mapsto> y)))
          (uniform_blocks (length xs))" for y
  proof (rule Cons.hyps)
    show "length xs \<le> 2 ^ 128"
      using Cons.prems(1) by simp
    show "\<forall>i < length xs. c0 + 1 + of_nat i \<notin> dom (\<sigma>(c0 \<mapsto> y))"
    proof (intro allI impI)
      fix i
      assume i: "i < length xs"
      have "c0 + 1 + of_nat i = c0 + of_nat (Suc i)"
        by simp
      then show "c0 + 1 + of_nat i \<notin> dom (\<sigma>(c0 \<mapsto> y))"
        using Cons.prems(2)[rule_format, of "Suc i"] ne[OF i] i by (simp add: add.assoc)
    qed
  qed
  have dom: "insert c0 (dom \<sigma>) \<union> (\<lambda>i. c0 + 1 + of_nat i) ` {..<length xs}
      = dom \<sigma> \<union> (\<lambda>i. c0 + of_nat i) ` {..<Suc (length xs)}"
    by (auto simp: lessThan_Suc_eq_insert_0 image_image add.assoc add.commute[of 1])
  have pad: "rel_spmf (\<lambda>y y'. y' = x XOR y) (spmf_of_set UNIV) (spmf_of_set (UNIV :: block set))"
    by (subst xor_uniform_block[of x, symmetric]) (simp add: spmf_rel_map rel_spmf_reflI)
  have ro: "cipher_prf.random_oracle \<sigma> c0 = spmf_of_set UNIV \<bind> (\<lambda>y. return_spmf (y, \<sigma>(c0 \<mapsto> y)))"
    using c0 by (simp add: cipher_prf.random_oracle_def domIff)
  show ?case
    by (simp add: exec_gpv_bind ro split_def)
      (rule rel_spmf_bindI[OF pad], rule rel_spmf_bindI[OF IH], clarsimp simp: dom[symmetric])
qed

text \<open>A run of @{text n} blocks overlaps a fixed run of @{text n'} blocks for at most
  @{text "n + n'"} values of its IV. Therefore a run of at most @{text len} blocks overlaps the
  runs of a set @{text R} for at most @{text "2 \<cdot> len \<cdot> |R|"} values of its IV. Over @{text q}
  queries, the sizes of @{text R} add up to at most @{text "q\<^sup>2/2"}. This cancels the factor 2 in
  the collision term.\<close>

lemma card_ctr_overlap: "card {c0. ctr_overlap c0 n r} \<le> n + snd r"
proof -
  obtain c0' n' where r: "r = (c0', n')"
    by (cases r)
  have "{c0. ctr_overlap c0 n r} \<subseteq> (\<lambda>k. c0' + of_nat k - of_nat n) ` {..<n + n'}"
  proof
    fix c0
    assume "c0 \<in> {c0. ctr_overlap c0 n r}"
    then obtain i j where ij: "i < n" "j < n'" and eq: "c0 + of_nat i = c0' + of_nat j"
      by (auto simp: ctr_overlap_def r)
    have "c0 = c0' + of_nat (j + n - i) - of_nat n"
      using eq ij by (simp add: algebra_simps)
    moreover have "j + n - i < n + n'"
      using ij by simp
    ultimately show "c0 \<in> (\<lambda>k. c0' + of_nat k - of_nat n) ` {..<n + n'}"
      by blast
  qed
  then have "card {c0. ctr_overlap c0 n r} \<le> card ((\<lambda>k. c0' + of_nat k - of_nat n) ` {..<n + n'})"
    by (rule card_mono[rotated]) simp
  also have "\<dots> \<le> n + n'"
    using card_image_le[of "{..<n + n'}" "\<lambda>k. c0' + of_nat k - of_nat n"] by simp
  finally show ?thesis
    by (simp add: r)
qed

lemma card_ctr_overlap_set:
  assumes "finite R" and "\<forall>r \<in> R. snd r \<le> len" and "n \<le> len"
  shows "card {c0. \<exists>r \<in> R. ctr_overlap c0 n r} \<le> 2 * len * card R"
proof -
  have "card {c0. \<exists>r \<in> R. ctr_overlap c0 n r} = card (\<Union>r \<in> R. {c0. ctr_overlap c0 n r})"
    by (rule arg_cong[where f = card]) auto
  also have "\<dots> \<le> (\<Sum>r \<in> R. card {c0. ctr_overlap c0 n r})"
    by (rule card_UN_le[OF assms(1)])
  also have "\<dots> \<le> (\<Sum>r \<in> R. 2 * len)"
  proof (rule sum_mono)
    fix r
    assume "r \<in> R"
    then show "card {c0. ctr_overlap c0 n r} \<le> 2 * len"
      using card_ctr_overlap[of n r] assms(2,3) by fastforce
  qed
  finally show ?thesis
    by (simp add: mult.commute)
qed

text \<open>The next lemma rewrites the game of step (I). The new form uses the oracle
  @{text ctr_rf_oracle}, which has the set of the runs and the flag as additional state.\<close>

lemma ctr_rf_game_eq:
  "cpa_rf_game ctr_gpv len \<A> = coin_spmf \<bind> (\<lambda>b.
     exec_gpv (ctr_rf_oracle len b) \<A> (Map.empty, {}, False) \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
  unfolding cpa_rf_game_def spmf_rel_eq[symmetric]
  by (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
      rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. s1 = fst s2"]])
    (auto simp: cpa_rf_oracle_def ctr_rf_oracle_def map_spmf_conv_bind_spmf split_def
      intro!: rel_spmf_bind_reflI)

lemma lossless_exec_rf_ctr: "lossless_spmf (exec_gpv cipher_prf.random_oracle (ctr_gpv c0 xs) \<sigma>)"
  by (rule lossless_exec_gpv[where \<I> = \<I>_full]) (simp_all add: ctr_gpv_lossless)

lemma lossless_ctr_rf_oracle: "lossless_spmf (ctr_rf_oracle len b s x)"
  by (cases s; cases x) (auto simp: ctr_rf_oracle_def lossless_exec_rf_ctr split_def)

lemma lossless_ctr_ot_oracle: "lossless_spmf (ctr_ot_oracle len s x)"
  by (cases s; cases x) (auto simp: ctr_ot_oracle_def lossless_uniform_blocks)

text \<open>The next lemma is step (B). The two oracles agree until the flag is set. The table of the
  random function is defined on exactly the counter blocks of the runs.\<close>

definition ctr_rel ::
    "(block \<rightharpoonup> block) \<times> (block \<times> nat) set \<times> bool \<Rightarrow> (block \<times> nat) set \<times> bool \<Rightarrow> bool" where
  "ctr_rel s1 s2 \<longleftrightarrow> s2 = snd s1 \<and> dom (fst s1) = ctr_counters (fst (snd s1))"

lemma ctr_rf_ot_step:
  assumes "ctr_rel s1 s2" and "len \<le> 2 ^ 128"
  shows "rel_spmf
      (\<lambda>(a, s1') (a', s2'). snd (snd s1') = snd s2' \<and> (\<not> snd s2' \<longrightarrow> a = a' \<and> ctr_rel s1' s2'))
    (ctr_rf_oracle len b s1 x) (ctr_ot_oracle len s2 x)"
proof -
  obtain \<sigma> R bad where s1: "s1 = (\<sigma>, R, bad)" and s2: "s2 = (R, bad)"
    and dom: "dom \<sigma> = ctr_counters R"
    using assms(1) by (cases s1) (auto simp: ctr_rel_def)
  obtain m0 m1 where x: "x = (m0, m1)"
    by (cases x)
  let ?m = "if b then m0 else m1"
  let ?ov = "\<lambda>iv. \<exists>r \<in> R. ctr_overlap iv (length m0) r"
  show ?thesis
  proof (cases "length m0 = length m1 \<and> length m0 \<le> len")
    case ok: True
    have step: "rel_spmf
        (\<lambda>(a, s1') (a', s2'). snd (snd s1') = snd s2' \<and> (\<not> snd s2' \<longrightarrow> a = a' \<and> ctr_rel s1' s2'))
        (exec_gpv cipher_prf.random_oracle (ctr_gpv iv ?m) \<sigma> \<bind> (\<lambda>(c, \<sigma>').
          return_spmf (Some (iv, c), \<sigma>', insert (iv, length m0) R, bad \<or> ?ov iv)))
        (uniform_blocks (length m0) \<bind> (\<lambda>c.
          return_spmf (Some (iv, c), insert (iv, length m0) R, bad \<or> ?ov iv)))" for iv
    proof (cases "?ov iv")
      case True
      then show ?thesis
        by (intro rel_spmf_lossless) (auto simp: lossless_exec_rf_ctr lossless_uniform_blocks)
    next
      case False
      have len: "length ?m = length m0" and "length ?m \<le> 2 ^ 128"
        using ok assms(2) by auto
      moreover have "\<forall>i < length ?m. iv + of_nat i \<notin> dom \<sigma>"
      proof (intro allI impI notI)
        fix i
        assume i: "i < length ?m" and "iv + of_nat i \<in> dom \<sigma>"
        then obtain c0 n j where tn: "(c0, n) \<in> R" and "j < n" and "iv + of_nat i = c0 + of_nat j"
          by (auto simp: dom ctr_counters_def)
        then have "ctr_overlap iv (length m0) (c0, n)"
          using i len by (auto simp: ctr_overlap_def)
        with False tn show False
          by blast
      qed
      ultimately have
          "rel_spmf (\<lambda>(c, \<sigma>') c'. c = c' \<and> dom \<sigma>' = dom \<sigma> \<union> (\<lambda>i. iv + of_nat i) ` {..<length m0})
          (exec_gpv cipher_prf.random_oracle (ctr_gpv iv ?m) \<sigma>) (uniform_blocks (length m0))"
        using exec_rf_ctr_gpv[of ?m iv \<sigma>] by simp
      then show ?thesis
        by (rule rel_spmf_bindI) (auto simp: ctr_rel_def dom ctr_counters_def)
    qed
    have rf: "ctr_rf_oracle len b s1 x = spmf_of_set UNIV \<bind> (\<lambda>iv.
        exec_gpv cipher_prf.random_oracle (ctr_gpv iv ?m) \<sigma> \<bind> (\<lambda>(c, \<sigma>').
          return_spmf (Some (iv, c), \<sigma>', insert (iv, length m0) R, bad \<or> ?ov iv)))"
      using ok by (simp add: s1 x ctr_rf_oracle_def)
    have ot: "ctr_ot_oracle len s2 x = spmf_of_set UNIV \<bind> (\<lambda>iv.
        uniform_blocks (length m0) \<bind> (\<lambda>c.
          return_spmf (Some (iv, c), insert (iv, length m0) R, bad \<or> ?ov iv)))"
      using ok by (simp add: s2 x ctr_ot_oracle_def)
    show ?thesis
      unfolding rf ot by (rule rel_spmf_bind_reflI) (rule step)
  next
    case False
    have "ctr_rf_oracle len b s1 x = return_spmf (None, \<sigma>, R, bad)"
      and "ctr_ot_oracle len s2 x = return_spmf (None, R, bad)"
      by (simp_all add: s1 s2 x ctr_rf_oracle_def ctr_ot_oracle_def if_not_P[OF False])
    then show ?thesis
      using dom by (simp add: ctr_rel_def)
  qed
qed

text \<open>The next lemma is step (C). After @{text k} queries, the set of runs has at most @{text k}
  elements. Then the next query sets the flag with probability at most
  @{text "2 \<cdot> len \<cdot> k / 2\<^sup>1\<^sup>2\<^sup>8"}. Lemma @{text flag_count_bound_dep} adds this bound over
  the @{text q} queries. The sum of the counts is at most @{text "q\<^sup>2/2"}.\<close>

lemma ctr_ot_bad:
  assumes "interaction_any_bounded_by \<A> q"
  shows "spmf (map_spmf (snd \<circ> snd) (exec_gpv (ctr_ot_oracle len) \<A> ({}, False))) True
    \<le> len * q * q / 2 ^ 128"
proof -
  let ?I = "\<lambda>s :: (block \<times> nat) set \<times> bool. finite (fst s) \<and> (\<forall>r \<in> fst s. snd r \<le> len)"
  have inv: "callee_invariant (ctr_ot_oracle len) ?I"
    by unfold_locales (auto simp: ctr_ot_oracle_def split_def split: if_splits)
  have step: "spmf (map_spmf (snd \<circ> snd) (ctr_ot_oracle len s x)) True
      \<le> 2 * len * card (fst s) / 2 ^ 128"
    if I: "?I s" and nb: "\<not> snd s" for s x
  proof -
    obtain R where s: "s = (R, False)"
      using nb by (cases s) auto
    obtain m0 m1 where x: "x = (m0, m1)"
      by (cases x)
    show ?thesis
    proof (cases "length m0 = length m1 \<and> length m0 \<le> len")
      case True
      then have "map_spmf (snd \<circ> snd) (ctr_ot_oracle len s x)
          = map_spmf (\<lambda>iv. \<exists>r \<in> R. ctr_overlap iv (length m0) r) (spmf_of_set UNIV)"
        by (simp add: s x ctr_ot_oracle_def map_bind_spmf o_def map_spmf_conv_bind_spmf
            bind_spmf_const lossless_uniform_blocks lossless_weight_spmfD)
      then have "spmf (map_spmf (snd \<circ> snd) (ctr_ot_oracle len s x)) True
          = card {iv. \<exists>r \<in> R. ctr_overlap iv (length m0) r} / 2 ^ 128"
        by (simp add: spmf_map measure_spmf_of_set vimage_def card_word)
      also have "\<dots> \<le> 2 * len * card R / 2 ^ 128"
        using card_ctr_overlap_set[of R len "length m0"] I True s
        by (simp add: divide_right_mono flip: of_nat_mult)
      finally show ?thesis
        using s by simp
    next
      case False
      then show ?thesis
        by (simp add: s x ctr_ot_oracle_def if_not_P[OF False])
    qed
  qed
  have "spmf (map_spmf (snd \<circ> snd) (exec_gpv (ctr_ot_oracle len) \<A> ({}, False))) True
      \<le> (\<Sum>k<q. 2 * real len * real (card (fst ({} :: (block \<times> nat) set, False)) + k) / 2 ^ 128)"
  proof (rule flag_count_bound_dep[OF inv _ _ assms, where cnt = "\<lambda>s. card (fst s)"
        and p = "\<lambda>k. 2 * real len * real k / 2 ^ 128"])
    show "card (fst s') \<le> Suc (card (fst s))"
      if "(y, s') \<in> set_spmf (ctr_ot_oracle len s x)" and "?I s" for s x y s'
      using that by (cases s; cases x)
          (auto simp: ctr_ot_oracle_def card_insert_if split: if_splits)
    show "spmf (map_spmf (snd \<circ> snd) (ctr_ot_oracle len s x)) True
        \<le> 2 * real len * real (card (fst s)) / 2 ^ 128"
      if "?I s" and "\<not> snd s" for s x
      using step[OF that] by simp
    show "mono (\<lambda>k. 2 * real len * real k / 2 ^ 128)"
    proof (rule monoI)
      fix a b :: nat
      assume "a \<le> b"
      then show "2 * real len * real a / 2 ^ 128 \<le> 2 * real len * real b / 2 ^ 128"
        by (intro divide_right_mono mult_left_mono) simp_all
    qed
  qed simp_all
  also have "\<dots> = 2 * real len / 2 ^ 128 * (\<Sum>k<q. real k)"
    by (simp add: sum_distrib_left sum_distrib_right algebra_simps)
  also have "\<dots> \<le> 2 * real len / 2 ^ 128 * (real q * real q / 2)"
    by (intro mult_left_mono) (simp_all add: sum_real_lessThan algebra_simps)
  also have "\<dots> = real len * real q * real q / 2 ^ 128"
    by simp
  finally show ?thesis .
qed

text \<open>The proof of the theorem applies @{thm [source] cpa_rf_flag_bound} to the oracles
  @{text ctr_rf_oracle} and @{text ctr_ot_oracle}. The answers of @{text ctr_ot_oracle} do not
  depend on the hidden bit.\<close>

theorem ctr_ind_cpa:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>" and "len \<le> 2 ^ 128"
  shows "ind_cpa_advantage \<C>\<T>\<R> len \<A>
    \<le> cipher_prf.advantage (cpa_reduction ctr_gpv len \<A>) + len * q\<^sup>2 / 2 ^ 128"
proof (rule ind_cpa_advantage_le_rf)
  show "exec_gpv (cipher_prf.prf_oracle k) (ctr_gpv iv m) () =
      return_spmf (mode_encrypt \<C>\<T>\<R> (cipher k) iv m, ())" for k iv m
    by (simp add: exec_prf_ctr_gpv ctr_def)
  have "\<bar>spmf (cpa_rf_game ctr_gpv len \<A>) True - 1 / 2\<bar>
      \<le> real len * real q * real q / 2 ^ 128"
  proof (rule cpa_rf_flag_bound[OF ctr_rf_game_eq, where X = ctr_rel
        and ?O2.0 = "\<lambda>_. ctr_ot_oracle len" and ?s2.0 = "({}, False)"
        and ?bad1.0 = "\<lambda>s. snd (snd s)" and ?bad2.0 = snd
        and P = "map_spmf fst (exec_gpv (ctr_ot_oracle len) \<A> ({}, False))"])
    show "callee_invariant (ctr_rf_oracle len b) (\<lambda>s. snd (snd s))" for b
      by unfold_locales (auto simp: ctr_rf_oracle_def split_def split: if_splits)
    show "callee_invariant (ctr_ot_oracle len) snd"
      by unfold_locales (auto simp: ctr_ot_oracle_def split_def split: if_splits)
    show "rel_spmf (\<lambda>(a, t1') (a', t2').
        snd (snd t1') = snd t2' \<and> (\<not> snd t2' \<longrightarrow> a = a' \<and> ctr_rel t1' t2'))
        (ctr_rf_oracle len b t1 x) (ctr_ot_oracle len t2 x)" if "ctr_rel t1 t2" for b t1 t2 x
      using that assms(3) by (rule ctr_rf_ot_step)
    show "spmf (map_spmf (snd \<circ> snd) (exec_gpv (ctr_ot_oracle len) \<A> ({}, False))) True
        \<le> real len * real q * real q / 2 ^ 128"
      by (rule ctr_ot_bad[OF assms(1)])
  qed (simp_all add: ctr_rel_def ctr_counters_def assms(2) lossless_ctr_rf_oracle
      lossless_ctr_ot_oracle)
  then show
      "\<bar>spmf (cpa_rf_game ctr_gpv len \<A>) True - 1 / 2\<bar> \<le> real len * (real q) ^ 2 / 2 ^ 128"
    by (simp add: power2_eq_square)
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CTR_IND_CPA\<close>\<close>
