subsection \<open>CBC with a Random IV is IND-CPA\<close>

text \<open>\<^latex>\<open>\label{sec:cbc}\<close>This subsection proves that \<^latex>\<open>\texttt{CBC}\<close> with a uniformly random IV is
  \<^latex>\<open>\texttt{IND-CPA}\<close>. Let the adversary make at most @{text q} queries of at most
  @{text len} blocks each. Then its advantage is at most the \<^latex>\<open>\texttt{PRF}\<close> advantage of
  the reduction plus \<^latex>\<open>\mbox{\<close>@{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9"}\<^latex>\<open>}\<close> (theorem
  @{text cbc_ind_cpa}). \<^citet>\<open>\<open>Lemma 16 and Theorem 17\<close> in BDJR97\<close> prove a bound of this form.
  The collision term bounds the probability that the cipher is evaluated twice on the same
  input.

  The proof follows the steps of \<^latex>\<open>Section~\ref{sec:method}\<close> with four games:
    \<^item> The first game is the game @{text cpa_rf_game} of the reduction with a random function.
    \<^item> The second game is the same game with a flag for a repeated cipher input.
    \<^item> The third game answers with uniform blocks and computes the cipher inputs from them.
    \<^item> The fourth game answers with uniform blocks and has no state.

  The second and the third game agree until the flag is set. The answers of the third game do
  not depend on the hidden bit, but its state does. Therefore step (H) uses the fourth game,
  which has the same answers.\<close>

theory AES_CBC_IND_CPA
  imports AES_CPA_Reduction
begin \<comment> \<open>begin-theory \<open>AES_CBC_IND_CPA\<close>\<close>

unbundle bit_operations_syntax

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The function @{text cbc_ins} gives the cipher inputs of \<^latex>\<open>\texttt{CBC}\<close> for the chaining
  value @{text y}, the plaintext @{text ps} and the ciphertext @{text cs}. The predicate
  @{text cbc_bad} is the event that one of the cipher inputs is repeated or is in the set
  @{text S}. In the state @{text "(S, k, bad)"} of @{text cbc_ot_oracle}, the number @{text k}
  counts the queries that the oracle did not refuse.\<close>

primrec cbc_ins :: "block \<Rightarrow> block list \<Rightarrow> block list \<Rightarrow> block list" where
  "cbc_ins y [] cs = []"
| "cbc_ins y (p # ps) cs = (p XOR y) # cbc_ins (hd cs) ps (tl cs)"

definition cbc_bad :: "block \<Rightarrow> block list \<Rightarrow> block list \<Rightarrow> block set \<Rightarrow> bool" where
  "cbc_bad y ps cs S \<longleftrightarrow> \<not> (distinct (cbc_ins y ps cs) \<and> set (cbc_ins y ps cs) \<inter> S = {})"

definition cbc_rf_oracle :: "nat \<Rightarrow> bool \<Rightarrow> (block list \<times> block list, (block \<times> block list) option,
    (block \<rightharpoonup> block) \<times> bool) callee" where
  "cbc_rf_oracle len b = (\<lambda>(\<sigma>, bad) (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then do {
       iv \<leftarrow> spmf_of_set UNIV;
       (c, \<sigma>') \<leftarrow> exec_gpv cipher_prf.random_oracle (cbc_gpv iv (if b then m0 else m1)) \<sigma>;
       return_spmf (Some (iv, c), \<sigma>', bad \<or> cbc_bad iv (if b then m0 else m1) c (dom \<sigma>))
     } else return_spmf (None, \<sigma>, bad))"

definition cbc_ot_oracle :: "nat \<Rightarrow> bool \<Rightarrow> (block list \<times> block list, (block \<times> block list) option,
    block set \<times> nat \<times> bool) callee" where
  "cbc_ot_oracle len b = (\<lambda>(S, k, bad) (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then do {
       iv \<leftarrow> spmf_of_set UNIV;
       c \<leftarrow> uniform_blocks (length m0);
       return_spmf (Some (iv, c), S \<union> set (cbc_ins iv (if b then m0 else m1) c), Suc k,
         bad \<or> cbc_bad iv (if b then m0 else m1) c S)
     } else return_spmf (None, S, k, bad))"

definition cbc_free_oracle :: "nat \<Rightarrow> (block list \<times> block list, (block \<times> block list) option,
    unit) callee" where
  "cbc_free_oracle len = (\<lambda>s (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then
       bind_spmf (spmf_of_set UNIV) (\<lambda>iv. bind_spmf (uniform_blocks (length m0)) (\<lambda>c.
         return_spmf (Some (iv, c), s)))
     else return_spmf (None, s))"

text \<open>The next lemma is for step (R). If the cipher is the oracle, @{const cbc_gpv} computes
  \<^latex>\<open>\texttt{CBC}\<close>.\<close>

lemma exec_prf_cbc_gpv:
  "exec_gpv (cipher_prf.prf_oracle k) (cbc_gpv y ps) () =
      return_spmf (cbc_encrypt (cipher k) y ps, ())"
  by (induct ps arbitrary: y) (simp_all add: exec_gpv_bind cipher_prf.prf_oracle_def Let_def)

text \<open>The next lemma rewrites the game of step (I). The new form uses the oracle
  @{text cbc_rf_oracle}, which has the flag as additional state.\<close>

lemma cbc_rf_game_eq:
  "cpa_rf_game cbc_gpv len \<A> = coin_spmf \<bind> (\<lambda>b.
     exec_gpv (cbc_rf_oracle len b) \<A> (Map.empty, False) \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
  unfolding cpa_rf_game_def spmf_rel_eq[symmetric]
  by (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
      rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. s1 = fst s2"]])
    (auto simp: cpa_rf_oracle_def cbc_rf_oracle_def map_spmf_conv_bind_spmf split_def
      intro!: rel_spmf_bind_reflI)

lemma lossless_exec_rf_cbc: "lossless_spmf (exec_gpv cipher_prf.random_oracle (cbc_gpv y ps) \<sigma>)"
  by (rule lossless_exec_gpv[where \<I> = \<I>_full]) (simp_all add: cbc_gpv_lossless)

lemma lossless_cbc_rf_oracle: "lossless_spmf (cbc_rf_oracle len b s x)"
  by (cases s; cases x) (auto simp: cbc_rf_oracle_def lossless_exec_rf_cbc split_def)

lemma lossless_cbc_ot_oracle: "lossless_spmf (cbc_ot_oracle len b s x)"
  by (cases s; cases x) (auto simp: cbc_ot_oracle_def lossless_uniform_blocks)

lemma cbc_bad_Cons:
  "cbc_bad y (p # ps) cs S \<longleftrightarrow> p XOR y \<in> S \<or> cbc_bad (hd cs) ps (tl cs) (insert (p XOR y) S)"
  by (auto simp: cbc_bad_def)

lemma length_cbc_ins [simp]: "length (cbc_ins y ps cs) = length ps"
  by (induct ps arbitrary: y cs) simp_all

text \<open>The next lemma is for one query. The flag is the same on both sides. If the flag is not
  set, then no cipher input repeats or is in the table. In this case, the random function answers
  with fresh uniform blocks. These blocks are both the ciphertext and the next chaining values.\<close>

lemma exec_rf_cbc_gpv:
  "rel_spmf (\<lambda>(c, \<sigma>') c'. cbc_bad y ps c (dom \<sigma>) = cbc_bad y ps c' (dom \<sigma>) \<and>
      (\<not> cbc_bad y ps c' (dom \<sigma>) \<longrightarrow> c = c' \<and> dom \<sigma>' = dom \<sigma> \<union> set (cbc_ins y ps c')))
    (exec_gpv cipher_prf.random_oracle (cbc_gpv y ps) \<sigma>) (uniform_blocks (length ps))"
proof (induct ps arbitrary: y \<sigma>)
  case Nil
  then show ?case
    by (simp add: cbc_bad_def)
next
  case (Cons p ps)
  show ?case
  proof (cases "p XOR y \<in> dom \<sigma>")
    case True
    then show ?thesis
      by (intro rel_spmf_lossless lossless_exec_rf_cbc lossless_uniform_blocks)
          (auto simp: cbc_bad_Cons)
  next
    case False
    have ro: "cipher_prf.random_oracle \<sigma> (p XOR y) =
        spmf_of_set UNIV \<bind> (\<lambda>c. return_spmf (c, \<sigma>(p XOR y \<mapsto> c)))"
      using False by (simp add: cipher_prf.random_oracle_def domIff)
    have d: "dom (\<lambda>a. if a = p XOR y then Some c else \<sigma> a) = insert (p XOR y) (dom \<sigma>)" for c
      by auto
    show ?thesis
      by (simp add: exec_gpv_bind ro split_def)
        (rule rel_spmf_bind_reflI, rule rel_spmf_bindI[OF Cons.hyps], clarsimp simp: cbc_bad_Cons
            False d)
  qed
qed

text \<open>The next lemma is step (B). The two oracles agree until the flag is set. The set
  @{text S} of the third game is the domain of the table.\<close>

definition cbc_rel :: "(block \<rightharpoonup> block) \<times> bool \<Rightarrow> block set \<times> nat \<times> bool \<Rightarrow> bool" where
  "cbc_rel s1 s2 \<longleftrightarrow> fst s2 = dom (fst s1) \<and> snd (snd s2) = snd s1"

lemma cbc_rf_ot_step:
  assumes "cbc_rel s1 s2"
  shows "rel_spmf (\<lambda>(a, s1') (a', s2').
     snd s1' = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = a' \<and> cbc_rel s1' s2'))
    (cbc_rf_oracle len b s1 x) (cbc_ot_oracle len b s2 x)"
proof -
  obtain \<sigma> bad k where s1: "s1 = (\<sigma>, bad)" and s2: "s2 = (dom \<sigma>, k, bad)"
    using assms by (cases s1; cases s2) (auto simp: cbc_rel_def)
  obtain m0 m1 where x: "x = (m0, m1)"
    by (cases x)
  let ?m = "if b then m0 else m1"
  show ?thesis
  proof (cases "length m0 = length m1 \<and> length m0 \<le> len")
    case ok: True
    have len: "length ?m = length m0"
      using ok by simp
    have rf: "cbc_rf_oracle len b s1 x = spmf_of_set UNIV \<bind> (\<lambda>iv.
        exec_gpv cipher_prf.random_oracle (cbc_gpv iv ?m) \<sigma> \<bind> (\<lambda>(c, \<sigma>').
          return_spmf (Some (iv, c), \<sigma>', bad \<or> cbc_bad iv ?m c (dom \<sigma>))))"
      using ok by (simp add: s1 x cbc_rf_oracle_def)
    have ot: "cbc_ot_oracle len b s2 x = spmf_of_set UNIV \<bind> (\<lambda>iv.
        uniform_blocks (length ?m) \<bind> (\<lambda>c.
          return_spmf (Some (iv, c), dom \<sigma> \<union> set (cbc_ins iv ?m c), Suc k, bad \<or> cbc_bad iv ?m c
              (dom \<sigma>))))"
      using ok by (simp add: s2 x cbc_ot_oracle_def)
    show ?thesis
      unfolding rf ot
      by (rule rel_spmf_bind_reflI, rule rel_spmf_bindI[OF exec_rf_cbc_gpv])
          (auto simp: cbc_rel_def)
  next
    case False
    have "cbc_rf_oracle len b s1 x = return_spmf (None, \<sigma>, bad)"
      and "cbc_ot_oracle len b s2 x = return_spmf (None, dom \<sigma>, k, bad)"
      by (simp_all add: s1 s2 x cbc_rf_oracle_def cbc_ot_oracle_def if_not_P[OF False])
    then show ?thesis
      by (simp add: cbc_rel_def)
  qed
qed

text \<open>The next lemma is for step (H). The answers of the third game are those of the fourth
  game. Only the state of the third game depends on the hidden bit.\<close>

lemma cbc_ot_free:
  "map_spmf fst (exec_gpv (cbc_ot_oracle len b) \<A> s) =
      map_spmf fst (exec_gpv (cbc_free_oracle len) \<A> ())"
  by (rule run_gpv_oracle_bisim[where X = "\<lambda>_ _. True"])
    (auto simp: cbc_ot_oracle_def cbc_free_oracle_def split_def map_spmf_conv_bind_spmf
      intro!: rel_spmf_bind_reflI)

text \<open>The next lemma is step (C) for one query of @{text n} blocks. The first cipher input is
  uniform because the IV is uniform. Each later cipher input is uniform because the previous
  ciphertext block is uniform. Therefore the union bound applies. Each input must avoid the set
  @{text S} and the earlier inputs of the query. This gives the bound
  @{text "(n \<cdot> |S| + n(n - 1)/2) / 2\<^sup>1\<^sup>2\<^sup>8"}.\<close>

lemma cbc_bad_prob:
  assumes "finite S"
  shows "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>y. map_spmf (\<lambda>cs. cbc_bad y ps cs S)
    (uniform_blocks (length ps)))) True
    \<le> (real (length ps) * card S + real (length ps * (length ps - 1)) / 2) / 2 ^ 128"
  using assms
proof (induct ps arbitrary: S)
  case Nil
  then show ?case
    by (simp add: cbc_bad_def bind_spmf_const spmf_scale_spmf)
next
  case (Cons p ps)
  let ?n = "length ps"
  let ?B = "(real ?n * (card S + 1) + real (?n * (?n - 1)) / 2) / 2 ^ 128 :: real"
  have F: "spmf (map_spmf (\<lambda>cs. cbc_bad y (p # ps) cs S) (uniform_blocks (Suc ?n))) True
      \<le> (if p XOR y \<in> S then 1 else ?B)" for y
  proof (cases "p XOR y \<in> S")
    case True
    then show ?thesis
      by (simp add: pmf_le_1)
  next
    case False
    have "map_spmf (\<lambda>cs. cbc_bad y (p # ps) cs S) (uniform_blocks (Suc ?n)) =
        bind_spmf (spmf_of_set UNIV) (\<lambda>c. map_spmf (\<lambda>cs. cbc_bad c ps cs (insert (p XOR y) S))
          (uniform_blocks ?n))"
      using False by (simp add: cbc_bad_Cons map_bind_spmf o_def map_spmf_conv_bind_spmf)
    moreover have "card (insert (p XOR y) S) = card S + 1"
      using False Cons.prems by simp
    ultimately show ?thesis
      using Cons.hyps[of "insert (p XOR y) S"] Cons.prems False by simp
  qed
  have card: "card {y. p XOR y \<in> S} = card S"
  proof -
    have "{y. p XOR y \<in> S} = (\<lambda>s. p XOR s) ` S"
      by (auto simp: xor.assoc[symmetric] intro: image_eqI[where x = "p XOR y" for y])
    moreover have "inj (\<lambda>s :: block. p XOR s)"
      by (rule inj_on_inverseI[where g = "\<lambda>s. p XOR s"]) (simp add: xor.assoc[symmetric])
    ultimately show ?thesis
      by (simp add: card_image inj_on_subset)
  qed
  have pairs: "real (length (p # ps) * (length (p # ps) - 1)) =
      real (?n * (?n - 1)) + 2 * real ?n"
    by (cases ?n) (simp_all add: algebra_simps)
  have "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>y. map_spmf (\<lambda>cs. cbc_bad y (p # ps) cs S)
      (uniform_blocks (length (p # ps))))) True
      = (\<Sum>y \<in> UNIV. spmf (map_spmf (\<lambda>cs. cbc_bad y (p # ps) cs S) (uniform_blocks (Suc ?n))) True)
          / 2 ^ 128"
    by (simp add: spmf_bind integral_spmf_of_set card_word)
  also have "\<dots> \<le> (\<Sum>y \<in> UNIV. of_bool (p XOR y \<in> S) + ?B) / 2 ^ 128"
    by (intro divide_right_mono sum_mono order_trans[OF F]) auto
  also have "\<dots> = (card S + 2 ^ 128 * ?B) / 2 ^ 128"
    by (simp add: sum.distrib card card_word)
  also have "\<dots> = (real (length (p # ps)) * card S
      + real (length (p # ps) * (length (p # ps) - 1)) / 2) / 2 ^ 128"
    by (subst pairs) (simp add: field_simps)
  finally show ?case .
qed

lemma card_Un_set_le: "card (A \<union> set L) \<le> card A + length L"
  by (rule order_trans[OF card_Un_le]) (simp add: card_length)

lemma cbc_bad_bound_mono:
  fixes n len k c :: nat
  assumes "n * c \<le> len * (len * k)" and "n * (n - 1) \<le> len * (len - 1)"
  shows "real n * real c + real (n * (n - 1)) / 2
    \<le> real len * real len * real k + real (len * (len - 1)) / 2"
proof -
  have r1: "real (n * c) \<le> real (len * (len * k))"
    by (rule of_nat_mono[OF assms(1)])
  have r2: "real (n * (n - 1)) \<le> real (len * (len - 1))"
    by (rule of_nat_mono[OF assms(2)])
  show ?thesis
    using r1 r2 unfolding of_nat_mult by linarith
qed

text \<open>The next lemma is step (C). The set @{text S} has at most @{text "len \<cdot> k"} elements after
  @{text k} queries. Therefore the next query sets the flag with probability at most
  @{text "(len\<^sup>2 \<cdot> k + len \<cdot> (len - 1) / 2) / 2\<^sup>1\<^sup>2\<^sup>8"}. Lemma
  @{text flag_count_bound_dep} adds this bound over the @{text q} queries. The sum is at most
  @{text "(len \<cdot> q)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9"}.\<close>

lemma cbc_ot_bad:
  assumes "interaction_any_bounded_by \<A> q"
  shows "spmf (map_spmf (snd \<circ> snd \<circ> snd) (exec_gpv (cbc_ot_oracle len b) \<A> ({}, 0, False))) True
    \<le> len * len * q * q / 2 ^ 129"
proof -
  let ?I = "\<lambda>s :: block set \<times> nat \<times> bool. finite (fst s) \<and> card (fst s) \<le> len * fst (snd s)"
  have inv: "callee_invariant (cbc_ot_oracle len b) ?I"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (cbc_ot_oracle len b s x)" and "?I s"
    then show "?I s'"
      by (cases s; cases x)
        (auto simp: cbc_ot_oracle_def split: if_splits intro!: order_trans[OF card_Un_set_le])
  qed simp
  have step: "spmf (map_spmf (snd \<circ> snd \<circ> snd) (cbc_ot_oracle len b s x)) True
      \<le> (real len * real len * real (fst (snd s)) + real (len * (len - 1)) / 2) / 2 ^ 128"
    if I: "?I s" and nb: "\<not> snd (snd s)" for s x
  proof -
    obtain S k where s: "s = (S, k, False)"
      using nb by (cases s) auto
    obtain m0 m1 where x: "x = (m0, m1)"
      by (cases x)
    let ?m = "if b then m0 else m1"
    show ?thesis
    proof (cases "length m0 = length m1 \<and> length m0 \<le> len")
      case True
      have len: "length ?m \<le> len"
        using True by simp
      have nat1: "length ?m * card S \<le> len * (len * k)"
        using len I s by (intro mult_mono) auto
      have nat2: "length ?m * (length ?m - 1) \<le> len * (len - 1)"
        using len by (intro mult_le_mono diff_le_mono) auto
      have "real (length ?m) * card S + real (length ?m * (length ?m - 1)) / 2
          \<le> real len * real len * real k + real (len * (len - 1)) / 2"
        by (rule cbc_bad_bound_mono[OF nat1 nat2])
      moreover have "map_spmf (snd \<circ> snd \<circ> snd) (cbc_ot_oracle len b s x)
          = bind_spmf (spmf_of_set UNIV)
              (\<lambda>y. map_spmf (\<lambda>cs. cbc_bad y ?m cs S) (uniform_blocks (length ?m)))"
        using True by (simp add: s x cbc_ot_oracle_def map_bind_spmf o_def map_spmf_conv_bind_spmf)
      ultimately show ?thesis
        using cbc_bad_prob[of S ?m] I s by (auto intro: order_trans divide_right_mono)
    next
      case False
      then show ?thesis
        by (simp add: s x cbc_ot_oracle_def if_not_P[OF False])
    qed
  qed
  have gen: "(\<Sum>k<q. (a * real k + d) / K) = (a * (\<Sum>k<q. real k) + real q * d) / K"
    for a d K :: real
    by (simp only: sum_divide_distrib[symmetric] sum.distrib sum_distrib_left) simp
  have c: "real (len * (len - 1)) = real len * real len - real len"
    by (cases len) (simp_all add: algebra_simps)
  have "spmf (map_spmf ((\<lambda>s. snd (snd s)) \<circ> snd) (exec_gpv (cbc_ot_oracle len b) \<A> ({}, 0, False)))
      True \<le> (\<Sum>k<q. (real len * real len * real (fst (snd ({} :: block set, 0 :: nat, False)) + k)
        + real (len * (len - 1)) / 2) / 2 ^ 128)"
  proof (rule flag_count_bound_dep[OF inv _ _ assms, where cnt = "\<lambda>s. fst (snd s)" and
        p = "\<lambda>k. (real len * real len * real k + real (len * (len - 1)) / 2) / 2 ^ 128"])
    show "fst (snd s') \<le> Suc (fst (snd s))"
      if "(y, s') \<in> set_spmf (cbc_ot_oracle len b s x)" and "?I s" for s x y s'
      using that by (cases s; cases x) (auto simp: cbc_ot_oracle_def split: if_splits)
    show "spmf (map_spmf ((\<lambda>s. snd (snd s)) \<circ> snd) (cbc_ot_oracle len b s x)) True \<le>
        (real len * real len * real (fst (snd s)) + real (len * (len - 1)) / 2) / 2 ^ 128"
      if "?I s" and "\<not> snd (snd s)" for s x
      using step[OF that] by (simp add: o_def)
    show "mono (\<lambda>k. (real len * real len * real k + real (len * (len - 1)) / 2) / 2 ^ 128)"
    proof (rule monoI)
      fix a b :: nat
      assume "a \<le> b"
      then show "(real len * real len * real a + real (len * (len - 1)) / 2) / 2 ^ 128
          \<le> (real len * real len * real b + real (len * (len - 1)) / 2) / 2 ^ 128"
        by (intro divide_right_mono add_mono order_refl mult_left_mono) simp_all
    qed
  qed simp_all
  also have "\<dots> = (\<Sum>k<q. (real len * real len * real k + real (len * (len - 1)) / 2) / 2 ^ 128)"
    by simp
  also have "\<dots> = (real len * real len * (real q * (real q - 1) / 2)
      + real q * (real (len * (len - 1)) / 2)) / 2 ^ 128"
    by (subst gen) (simp only: sum_real_lessThan)
  also have "\<dots> = (real len * real len * real q * real q - real q * real len) / 2 ^ 129"
    by (simp only: c) (simp add: field_simps)
  also have "\<dots> \<le> real len * real len * real q * real q / 2 ^ 129"
    by (simp add: divide_right_mono)
  finally show ?thesis
    by (simp add: o_def)
qed

text \<open>The proof of the theorem applies @{thm [source] cpa_rf_flag_bound} to the oracles
  @{text cbc_rf_oracle} and @{text cbc_ot_oracle}. The answers of @{text cbc_ot_oracle} are those
  of @{text cbc_free_oracle} for both values of the hidden bit.\<close>

theorem cbc_ind_cpa:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "ind_cpa_advantage \<C>\<B>\<C> len \<A>
    \<le> cipher_prf.advantage (cpa_reduction cbc_gpv len \<A>) + (q * len)\<^sup>2 / 2 ^ 129"
proof (rule ind_cpa_advantage_le_rf)
  show "exec_gpv (cipher_prf.prf_oracle k) (cbc_gpv iv m) () =
      return_spmf (mode_encrypt \<C>\<B>\<C> (cipher k) iv m, ())" for k iv m
    by (simp add: exec_prf_cbc_gpv cbc_def)
  have "\<bar>spmf (cpa_rf_game cbc_gpv len \<A>) True - 1 / 2\<bar> \<le> len * len * q * q / 2 ^ 129"
  proof (rule cpa_rf_flag_bound[OF cbc_rf_game_eq, where X = cbc_rel and ?O2.0 = "cbc_ot_oracle len"
        and ?s2.0 = "({}, 0, False)" and ?bad1.0 = snd and ?bad2.0 = "\<lambda>s. snd (snd s)"
        and P = "map_spmf fst (exec_gpv (cbc_free_oracle len) \<A> ())"])
    show "callee_invariant (cbc_rf_oracle len b) snd" for b
      by unfold_locales (auto simp: cbc_rf_oracle_def split_def split: if_splits)
    show "callee_invariant (cbc_ot_oracle len b) (\<lambda>s. snd (snd s))" for b
      by unfold_locales (auto simp: cbc_ot_oracle_def split_def split: if_splits)
    show "rel_spmf (\<lambda>(a, t1') (a', t2').
        snd t1' = snd (snd t2') \<and> (\<not> snd (snd t2') \<longrightarrow> a = a' \<and> cbc_rel t1' t2'))
        (cbc_rf_oracle len b t1 x) (cbc_ot_oracle len b t2 x)" if "cbc_rel t1 t2" for b t1 t2 x
      using that by (rule cbc_rf_ot_step)
    show "spmf (map_spmf ((\<lambda>s. snd (snd s)) \<circ> snd)
        (exec_gpv (cbc_ot_oracle len b) \<A> ({}, 0, False))) True \<le> len * len * q * q / 2 ^ 129" for b
      using cbc_ot_bad[OF assms(1), of len b] by (simp add: o_def)
  qed (simp_all add: cbc_rel_def assms(2) lossless_cbc_rf_oracle lossless_cbc_ot_oracle cbc_ot_free)
  then show "\<bar>spmf (cpa_rf_game cbc_gpv len \<A>) True - 1 / 2\<bar> \<le> (real q * real len) ^ 2 / 2 ^ 129"
    by (simp add: power2_eq_square algebra_simps)
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CBC_IND_CPA\<close>\<close>
