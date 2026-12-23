subsection \<open>Several Forgery Attempts against a MAC\<close>

text \<open>\<^latex>\<open>\label{sec:mac-attempts}\<close>The game @{text upf_game} of
  \<^latex>\<open>Section~\ref{sec:mac-notions}\<close> admits one forgery attempt. This subsection defines a game
  with several attempts. The number @{text "q\<^sub>v"} bounds the number of attempts. The first bound
  reduces the attempts to one attempt and multiplies the bound for one attempt by
  @{text "q\<^sub>v"}. The game is the game @{text ctxts_game} of an instance of the locale
  @{text forgery_attempts} of \<^latex>\<open>Section~\ref{sec:cca-composition}\<close>. The reduction of
  the first bound is the reduction of this locale.

  The second bound is a direct bound. In this bound, @{text "q\<^sub>v"} multiplies only the
  probability to guess one tag. The reduction for the direct bound checks all attempts after the
  adversary stops. Both bounds hold for \<^latex>\<open>\texttt{CBC-MAC}\<close> and
  \<^latex>\<open>\texttt{CMAC}\<close>.\<close>

theory AES_MAC_Attempts
  imports AES_CMAC_PRF AES_CCA_Composition AES_CPA_Reduction
begin \<comment> \<open>begin-theory \<open>AES_MAC_Attempts\<close>\<close>

text \<open>The adversary has two oracles, which are the two cases of a sum type. A query
  @{text "Inl m"} to the first oracle asks for the tag of @{text m}. The answer is the tag if
  @{text m} satisfies @{text V}, and @{text None} otherwise. A query @{text "Inr (m, t)"} to the
  second oracle is a forgery attempt. This oracle gives no answer to an attempt. A flag in the
  common state records whether an attempt was valid.

  An attempt is valid under the conditions of @{text upf_game}. The message satisfies @{text V},
  and the tag is correct. Also, the adversary did not ask for the tag of this message before the
  attempt. The game returns the flag.\<close>

type_synonym ('m, 't) mac_multi_forger = "(unit, 'm + 'm \<times> 't, 't option + unit) gpv"
type_synonym ('m, 't) mac_verdict_forger = "(unit, 'm + 'm \<times> 't, 't option + bool) gpv"

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

definition upfs_oracle :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow>
    ('m + 'm \<times> 't, 't option + unit, bool \<times> 'm set) callee" where
  "upfs_oracle M V k = (\<lambda>(w, L) q. case q of
     Inl m \<Rightarrow>
       return_spmf (Inl (if V m then Some (mac_tag M (cipher k) m) else None), (w, insert m L))
   | Inr (m, t) \<Rightarrow> return_spmf (Inr (), (w \<or> (V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t), L)))"

definition upfs_game ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> bool spmf" where
  "upfs_game M V \<A> = do {
     k \<leftarrow> key_gen;
     (_, (w, _)) \<leftarrow> exec_gpv (upfs_oracle M V k) \<A> (False, {});
     return_spmf w
   }"

definition upfs_advantage ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> real" where
  "upfs_advantage M V \<A> = spmf (upfs_game M V \<A>) True"

text \<open>The reduction from several attempts to one chooses an index below @{text "q\<^sub>v"} uniformly at
  random. It forwards the queries for tags. It stops the adversary at the forgery attempt with
  this index. This attempt is the forgery of the reduction in @{text upf_game}.\<close>

definition upfs_reduction :: "nat \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> ('m, 't) forger" where
  "upfs_reduction qv \<A> = guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ()"

text \<open>In the instance of the locale, the tag oracle @{const tag_oracle} takes the place of the
  encryption oracle @{text enc}. Its state is the set of the messages whose tags the adversary
  asked for. The function @{text mac_check} takes the place of the function @{text dec} of the
  locale. It gives @{text "Some ()"} if the attempt is valid in this state, and @{text None}
  otherwise. Lemma @{text upfs_game_eq} shows that
  @{text upfs_game} is @{text ctxts_game}. Lemma @{text upf_game_eq} shows that @{text upf_game}
  is @{text ctxt_game}.\<close>

definition mac_check :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> 'm set \<Rightarrow>
    'm \<times> 't \<Rightarrow> unit option" where
  "mac_check M V k L = (\<lambda>(m, t).
     if V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t then Some () else None)"

interpretation mac_attempts: forgery_attempts key_gen "tag_oracle M V" "mac_check M V" "{}" for M V
  by unfold_locales (simp add: tag_oracle_def)

lemma upfs_game_eq: "upfs_game M V \<A> = mac_attempts.ctxts_game M V \<A>"
proof -
  have "upfs_oracle M V k = mac_attempts.verify_oracle M V k" for k
    by (auto simp add: fun_eq_iff upfs_oracle_def mac_attempts.verify_oracle_def tag_oracle_def
        mac_check_def split: sum.split)
  thus ?thesis
    by (simp add: upfs_game_def mac_attempts.ctxts_game_def map_spmf_conv_bind_spmf split_def)
qed

lemma upf_game_eq: "upf_game M V \<A> = mac_attempts.ctxt_game M V \<A>"
  unfolding upf_game_def mac_attempts.ctxt_game_def
  by (auto simp add: mac_check_def split_def intro!: bind_spmf_cong)

text \<open>Let the adversary make at most @{text "q\<^sub>v"} forgery attempts. Then its advantage is at
  most @{text "q\<^sub>v"} times the advantage of the reduction with one attempt. The theorem holds for
  every MAC and every predicate @{text V}.\<close>

theorem upfs_le_upf:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "upfs_advantage M V \<A> \<le> qv * upf_advantage M V (upfs_reduction qv \<A>)"
  unfolding upfs_advantage_def upf_advantage_def upfs_game_eq upf_game_eq upfs_reduction_def
  by (rule mac_attempts.ctxts_le_ctxt[OF assms])

text \<open>The reduction asks for at most as many tags as the adversary. It terminates if the adversary
  terminates and @{text "q\<^sub>v"} is positive.\<close>

lemma upfs_reduction_bounded:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (upfs_reduction qv \<A>) q"
  unfolding upfs_reduction_def by (rule interaction_bounded_by_many_one_reduction[OF assms])

lemma upfs_reduction_lossless:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "0 < qv"
  shows "lossless_gpv \<I>_full (upfs_reduction qv \<A>)"
  unfolding upfs_reduction_def by (rule lossless_many_one_reduction[OF assms])

text \<open>Theorems @{text cbc_mac_upf} and @{text cmac_upf} bound the advantage of the reduction.
  Therefore \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> are unforgeable also with several
  attempts. Let the adversary ask for at most @{text q} tags. Then the bound is @{text "q\<^sub>v"} times
  the bound for one attempt with @{text q} queries. The corollaries do not assume
  @{text "0 < q\<^sub>v"}. For @{text "q\<^sub>v = 0"}, the adversary makes no attempt, and both sides of the
  inequality are 0.\<close>

corollary cbc_mac_upfs:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> qv * (cipher_prf.advantage
          (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv \<A>)))
        + ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
proof (rule order_trans[OF upfs_le_upf[OF assms(4)]])
  show "real qv * upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upfs_reduction qv \<A>)
    \<le> real qv * (cipher_prf.advantage
          (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv \<A>)))
        + ((real q + 1) * real len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
    by (rule mult_qv_le, rule cbc_mac_upf[OF _ _ upfs_reduction_bounded[OF assms(3)]
          upfs_reduction_lossless[OF assms(5)]]) (use assms(1,2) in auto)
qed

corollary cmac_upfs:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)))
        + ((q + 1) * len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
proof (rule order_trans[OF upfs_le_upf[OF assms(3)]])
  show "real qv * upf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)
    \<le> real qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)))
        + ((real q + 1) * real len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
    by (rule mult_qv_le, rule cmac_upf[OF assms(1) upfs_reduction_bounded[OF assms(2)]
          upfs_reduction_lossless[OF assms(4)]])
qed

text \<open>The bounds above multiply the whole bound for one attempt by @{text "q\<^sub>v"}. In particular,
  @{text "q\<^sub>v"} multiplies the advantage against the block cipher. The direct bound of this
  subsection avoids this. In the direct bound, @{text "q\<^sub>v"} multiplies only the term
  @{text "1 / card (UNIV :: 't set)"}. This term is the probability to guess one tag. The other
  terms depend on @{text "q + q\<^sub>v"}, the number of queries of the reduction.

  The reduction @{text upfs_prf_reduction} is an adversary against the MAC as a pseudo-random
  function. It runs the adversary @{text "\<A>"} and forwards each query for a tag to its own
  oracle. The game gives no answer to a forgery attempt, and the reduction gives no answer either.
  The reduction appends the attempt to a list. It does this only if the message satisfies
  @{text V} and the adversary did not ask for the tag of the message before the attempt.

  After @{text "\<A>"} stops, the reduction checks the recorded attempts. For each attempt, it
  queries its oracle at the message of the attempt. It returns @{text True} if, for at least one
  attempt, the answer is the tag of the attempt. The check is possible after the end of
  @{text "\<A>"}, because the adversary receives no information about an attempt.\<close>

definition upfs_prf_callee :: "('m \<Rightarrow> bool) \<Rightarrow> 'm set \<times> ('m \<times> 't) list \<Rightarrow> 'm + 'm \<times> 't \<Rightarrow>
    (('t option + unit) \<times> ('m set \<times> ('m \<times> 't) list), 'm, 't option) gpv" where
  "upfs_prf_callee V = (\<lambda>(L, A) q. case q of
     Inl m \<Rightarrow> Pause m (\<lambda>r. Done (Inl r, (insert m L, A)))
   | Inr (m, t) \<Rightarrow> Done (Inr (), (L, if V m \<and> m \<notin> L then A @ [(m, t)] else A)))"

fun upfs_check :: "('m \<times> 't) list \<Rightarrow> bool \<Rightarrow> (bool, 'm, 't option) gpv" where
  "upfs_check [] w = Done w"
| "upfs_check ((m, t) # A) w = Pause m (\<lambda>r. upfs_check A (w \<or> r = Some t))"

definition upfs_prf_reduction ::
    "('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> ('m, 't) mac_adversary" where
  "upfs_prf_reduction V \<A> = do {
     (_, (_, A)) \<leftarrow> inline (upfs_prf_callee V) \<A> ({}, []);
     upfs_check A False
   }"

text \<open>The predicate @{text upfs_hit} holds if the list contains an attempt with a correct tag for
  the key @{text k}. In the real world, the oracle of the reduction is the MAC. Lemma
  @{text upfs_real} shows that the result of the reduction then has the same distribution as the
  result of the game @{text upfs_game} for the same key. The proof uses a bisimulation between the
  game and the run of the reduction.\<close>

definition upfs_hit :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> ('m \<times> 't) list \<Rightarrow> bool" where
  "upfs_hit M V k A \<longleftrightarrow> (\<exists>p \<in> set A. V (fst p) \<and> mac_tag M (cipher k) (fst p) = snd p)"

lemma upfs_check_real:
  "exec_gpv (mac_oracle M V k) (upfs_check A w) s = return_spmf (w \<or> upfs_hit M V k A, s)"
  by (induction A arbitrary: w) (auto simp: mac_oracle_def upfs_hit_def split: prod.splits)

lemma upfs_real:
  "run_gpv (mac_oracle M V k) (upfs_prf_reduction V \<A>) () =
    exec_gpv (upfs_oracle M V k) \<A> (False, {}) \<bind> (\<lambda>(_, (w, _)). return_spmf w)"
proof -
  let ?X = "\<lambda>s1 s2. fst (fst s1) = snd s2 \<and> (fst s2 \<longleftrightarrow> upfs_hit M V k (snd (fst s1)))"
  let ?O = "\<lambda>p y. exec_gpv (mac_oracle M V k) (upfs_prf_callee V (fst p) y) () \<bind>
    (\<lambda>x. return_spmf (fst (fst x), snd (fst x), ()))"
  have rel: "rel_spmf (\<lambda>(a, s1) (b, s2). a = b \<and> ?X s1 s2)
      (exec_gpv ?O \<A> (({}, []), ())) (exec_gpv (upfs_oracle M V k) \<A> (False, {}))"
    by (rule exec_gpv_oracle_bisim'[where X = ?X])
      (auto simp: upfs_hit_def upfs_oracle_def upfs_prf_callee_def mac_oracle_def
        split: sum.splits prod.splits)
  have "rel_spmf (=)
      (exec_gpv ?O \<A> (({}, []), ()) \<bind> (\<lambda>y. return_spmf (upfs_hit M V k (snd (fst (snd y))))))
      (exec_gpv (upfs_oracle M V k) \<A> (False, {}) \<bind> (\<lambda>p. return_spmf (fst (snd p))))"
    by (rule rel_spmf_bindI[OF rel]) (auto split: prod.splits)
  then have eq: "exec_gpv ?O \<A> (({}, []), ())
        \<bind> (\<lambda>y. return_spmf (upfs_hit M V k (snd (fst (snd y)))))
      = exec_gpv (upfs_oracle M V k) \<A> (False, {}) \<bind> (\<lambda>p. return_spmf (fst (snd p)))"
    by (simp add: spmf_rel_eq)
  show ?thesis
    by (simp add: upfs_prf_reduction_def exec_gpv_bind exec_gpv_inline split_def o_def
        map_spmf_conv_bind_spmf upfs_check_real) (rule eq)
qed

text \<open>In the ideal world, the oracle is a random function, which samples each value when needed.
  The adversary makes at most @{text "q\<^sub>v"} attempts. The check of an attempt at a message
  without a sampled value succeeds with probability one over the number of tags. The proof adds
  these probabilities with a potential. The oracle @{text upfs_rf_oracle} is the oracle of
  the reduction in the ideal world, with the list of attempts in its state. Lemma
  @{text upfs_ideal_eq} shows that the run with this oracle gives the same result.\<close>

definition upfs_rf_oracle :: "('m \<Rightarrow> bool) \<Rightarrow> ('m set \<times> ('m \<times> 't) list) \<times> ('m \<rightharpoonup> 't::finite) \<Rightarrow>
    'm + 'm \<times> 't \<Rightarrow> (('t option + unit) \<times> ('m set \<times> ('m \<times> 't) list) \<times> ('m \<rightharpoonup> 't)) spmf" where
  "upfs_rf_oracle V = (\<lambda>((L, A), \<sigma>) q. case q of
     Inl m \<Rightarrow> map_spmf (\<lambda>(r, \<sigma>'). (Inl r, (insert m L, A), \<sigma>')) (rf_oracle V \<sigma> m)
   | Inr (m, t) \<Rightarrow>
       return_spmf (Inr (), (L, if V m \<and> m \<notin> L then A @ [(m, t)] else A), \<sigma>))"

definition upfs_ideal_final ::
    "('m \<Rightarrow> bool) \<Rightarrow> ('m set \<times> ('m \<times> 't) list) \<times> ('m \<rightharpoonup> 't::finite) \<Rightarrow> bool spmf" where
  "upfs_ideal_final V z =
     map_spmf fst (exec_gpv (rf_oracle V) (upfs_check (snd (fst z)) False) (snd z))"

lemma upfs_rf_oracle_eq:
  "upfs_rf_oracle V = (\<lambda>p y. exec_gpv (rf_oracle V) (upfs_prf_callee V (fst p) y) (snd p)
    \<bind> (\<lambda>x. return_spmf (fst (fst x), snd (fst x), snd x)))"
  by (auto simp add: fun_eq_iff upfs_rf_oracle_def upfs_prf_callee_def map_spmf_conv_bind_spmf
      split: sum.splits prod.splits intro!: bind_spmf_cong[OF refl])

lemma upfs_ideal_eq:
  "run_gpv (rf_oracle V) (upfs_prf_reduction V \<A>) Map.empty =
    exec_gpv (upfs_rf_oracle V) \<A> (({}, []), Map.empty) \<bind> (\<lambda>y. upfs_ideal_final V (snd y))"
  by (simp add: upfs_prf_reduction_def exec_gpv_bind exec_gpv_inline split_def o_def
      map_spmf_conv_bind_spmf upfs_ideal_final_def upfs_rf_oracle_eq)

text \<open>The next lemmas give the three cases of the oracle @{const rf_oracle}. The message is not
  admissible, or the random function has a value at the message, or it has no value. Lemma
  @{text rf_oracle_new_bound} bounds the probability of @{text True} after the sampling of a new
  value. Let @{text G} be the set of values that are bad. Then the value is in @{text G} with
  probability @{text "card G / card (UNIV :: 't set)"}. For the other values, the bound of the
  continuation applies.\<close>

lemma rf_oracle_invalid: "\<not> V m \<Longrightarrow> rf_oracle V \<sigma> m = return_spmf (None, \<sigma>)"
  by (simp add: rf_oracle_def)

lemma rf_oracle_old: "V m \<Longrightarrow> \<sigma> m = Some v \<Longrightarrow> rf_oracle V \<sigma> m = return_spmf (Some v, \<sigma>)"
  by (simp add: rf_oracle_def random_function.random_oracle_def)

lemma rf_oracle_new:
  "V m \<Longrightarrow> \<sigma> m = None \<Longrightarrow>
    rf_oracle V \<sigma> m = map_spmf (\<lambda>y. (Some y, \<sigma>(m \<mapsto> y))) (spmf_of_set UNIV)"
  by (simp add: rf_oracle_def random_function.random_oracle_def map_spmf_conv_bind_spmf)

lemma rf_oracle_new_bound:
  fixes \<sigma> :: "'m \<rightharpoonup> 't::finite"
  assumes "V m" and "\<sigma> m = None" and "0 \<le> R"
    and "\<And>y. spmf (f (Some y, \<sigma>(m \<mapsto> y))) True \<le> (if y \<in> G then 1 else R)"
  shows "spmf (rf_oracle V \<sigma> m \<bind> f) True \<le> card G / card (UNIV :: 't set) + R"
proof -
  have "spmf (rf_oracle V \<sigma> m \<bind> f) True
      = spmf (spmf_of_set UNIV \<bind> (\<lambda>y. f (Some y, \<sigma>(m \<mapsto> y)))) True"
    using assms(1,2) by (simp add: rf_oracle_new bind_map_spmf o_def)
  also have "\<dots> \<le> spmf (map_spmf (\<lambda>y. y \<in> G) (spmf_of_set UNIV)) True + R"
    by (rule spmf_bind_le_bad_add[OF _ assms(3)]) (use assms(4) in simp)
  also have "spmf (map_spmf (\<lambda>y. y \<in> G) (spmf_of_set (UNIV :: 't set))) True
      = card G / card (UNIV :: 't set)"
    by (simp add: spmf_map measure_spmf_of_set vimage_def Int_commute)
  finally show ?thesis .
qed

text \<open>The potential @{text upfs_pot} is the number of recorded attempts at messages without a
  sampled value. A state is bad (@{text upfs_bad}) if the sampled value at some message is the tag
  of a recorded attempt. In a state that is not bad, the check succeeds with probability at most the
  potential over the number of tags (lemma @{text upfs_check_ideal}).

  Let the random function sample a new value at the message @{text m}. The potential drops by the
  number of recorded attempts at @{text m}. The new value is the tag of one of these attempts with
  probability at most their number over the number of tags. Therefore this probability is at most
  the drop of the potential over the number of tags (lemmas @{text upfs_pot_new} and
  @{text upfs_bad_new}). Each forgery attempt of the adversary raises the potential by at most one
  (lemmas @{text upfs_pot_snoc} and @{text upfs_bad_snoc}).\<close>

definition upfs_bad :: "('m \<rightharpoonup> 't) \<Rightarrow> ('m \<times> 't) list \<Rightarrow> bool" where
  "upfs_bad \<sigma> A \<longleftrightarrow> (\<exists>p \<in> set A. \<sigma> (fst p) = Some (snd p))"

definition upfs_pot :: "('m \<rightharpoonup> 't) \<Rightarrow> ('m \<times> 't) list \<Rightarrow> nat" where
  "upfs_pot \<sigma> A = card {p \<in> set A. fst p \<notin> dom \<sigma>}"

lemma upfs_pot_mono: "set A' \<subseteq> set A \<Longrightarrow> upfs_pot \<sigma> A' \<le> upfs_pot \<sigma> A"
  unfolding upfs_pot_def by (rule card_mono) auto

lemma upfs_bad_mono: "set A' \<subseteq> set A \<Longrightarrow> \<not> upfs_bad \<sigma> A \<Longrightarrow> \<not> upfs_bad \<sigma> A'"
  unfolding upfs_bad_def by auto

lemma upfs_pot_new:
  assumes "\<sigma> m = None" and "set A' \<subseteq> set A"
  shows "upfs_pot (\<sigma>(m \<mapsto> y)) A' + card {p \<in> set A. fst p = m} \<le> upfs_pot \<sigma> A"
proof -
  let ?X = "{p \<in> set A. fst p \<notin> dom \<sigma>}" and ?S = "{p \<in> set A. fst p = m}"
  have S: "?S \<subseteq> ?X"
    using assms(1) by (auto simp: domIff)
  have "{p \<in> set A'. fst p \<notin> dom (\<sigma>(m \<mapsto> y))} \<subseteq> ?X - ?S"
    using assms(2) by auto
  then have "upfs_pot (\<sigma>(m \<mapsto> y)) A' \<le> card (?X - ?S)"
    unfolding upfs_pot_def by (intro card_mono) simp_all
  also have "\<dots> = card ?X - card ?S"
    by (rule card_Diff_subset[OF finite_subset[OF S] S]) simp
  finally have "upfs_pot (\<sigma>(m \<mapsto> y)) A' \<le> card ?X - card ?S" .
  moreover have "card ?S \<le> card ?X"
    by (rule card_mono) (simp_all add: S)
  ultimately show ?thesis
    unfolding upfs_pot_def by linarith
qed

lemma upfs_bad_new:
  assumes "\<not> upfs_bad \<sigma> A" and "\<sigma> m = None" and "set A' \<subseteq> set A"
    and "y \<notin> snd ` {p \<in> set A. fst p = m}"
  shows "\<not> upfs_bad (\<sigma>(m \<mapsto> y)) A'"
proof
  assume "upfs_bad (\<sigma>(m \<mapsto> y)) A'"
  then obtain p where p: "p \<in> set A'" "(\<sigma>(m \<mapsto> y)) (fst p) = Some (snd p)"
    unfolding upfs_bad_def by blast
  show False
  proof (cases "fst p = m")
    case True
    then have "snd p = y"
      using p(2) by simp
    moreover have "snd p \<in> snd ` {p \<in> set A. fst p = m}"
      using p(1) assms(3) True by auto
    ultimately show False
      using assms(4) by simp
  next
    case False
    then have "\<sigma> (fst p) = Some (snd p)"
      using p(2) by simp
    then show False
      using assms(1,3) p(1) unfolding upfs_bad_def by blast
  qed
qed

lemma upfs_check_Cons:
  "map_spmf fst (exec_gpv (rf_oracle V) (upfs_check ((m, t) # A) w) \<sigma>)
    = rf_oracle V \<sigma> m \<bind> (\<lambda>z. map_spmf fst
        (exec_gpv (rf_oracle V) (upfs_check A (w \<or> fst z = Some t)) (snd z)))"
  by (simp add: map_spmf_bind_spmf o_def split_def)

lemma upfs_check_ideal:
  fixes \<sigma> :: "'m \<rightharpoonup> 't::finite"
  assumes "\<not> upfs_bad \<sigma> A"
  shows "spmf (map_spmf fst (exec_gpv (rf_oracle V) (upfs_check A w) \<sigma>)) True
    \<le> (if w then 1 else upfs_pot \<sigma> A / card (UNIV :: 't set))"
  using assms
proof (induction A arbitrary: \<sigma> w)
  case Nil
  show ?case
    by (simp add: upfs_pot_def)
next
  case (Cons a A)
  obtain m t where a: "a = (m, t)"
    by (cases a)
  show ?case
  proof (cases w)
    case True
    then show ?thesis
      by simp (rule pmf_le_1)
  next
    case False
    let ?T = "real (card (UNIV :: 't set))"
    have T: "0 < ?T"
      by simp
    have nb: "\<not> upfs_bad \<sigma> A"
      by (rule upfs_bad_mono[OF _ Cons.prems]) auto
    have step: "spmf (map_spmf fst (exec_gpv (rf_oracle V) (upfs_check A False) \<sigma>')) True
        \<le> upfs_pot \<sigma> (a # A) / ?T"
      if "\<not> upfs_bad \<sigma>' A" "upfs_pot \<sigma>' A \<le> upfs_pot \<sigma> (a # A)" for \<sigma>'
    proof -
      have "spmf (map_spmf fst (exec_gpv (rf_oracle V) (upfs_check A False) \<sigma>')) True
          \<le> upfs_pot \<sigma>' A / ?T"
        using Cons.IH[OF that(1), of False] by simp
      also have "\<dots> \<le> upfs_pot \<sigma> (a # A) / ?T"
        using that(2) T by (simp add: divide_right_mono)
      finally show ?thesis .
    qed
    have mono: "upfs_pot \<sigma> A \<le> upfs_pot \<sigma> (a # A)"
      by (rule upfs_pot_mono) auto
    show ?thesis
    proof (cases "V m")
      case Vm: True
      show ?thesis
      proof (cases "\<sigma> m")
        case (Some v)
        have "v \<noteq> t"
          using Cons.prems Some a by (auto simp: upfs_bad_def)
        then show ?thesis
          using Vm Some False a step[OF nb mono]
          by (simp add: upfs_check_Cons rf_oracle_old)
      next
        case None
        let ?S = "{p \<in> set (a # A). fst p = m}"
        have fS: "finite ?S"
          by simp
        have cS: "card ?S \<le> upfs_pot \<sigma> (a # A)"
          using upfs_pot_new[where \<sigma> = \<sigma> and m = m and A = "a # A" and A' = "a # A"
              and y = undefined, OF None order_refl]
          by linarith
        have "spmf (rf_oracle V \<sigma> m \<bind> (\<lambda>z. map_spmf fst
            (exec_gpv (rf_oracle V) (upfs_check A (False \<or> fst z = Some t)) (snd z)))) True
          \<le> card (snd ` ?S) / ?T + (real (upfs_pot \<sigma> (a # A)) - real (card ?S)) / ?T"
        proof (rule rf_oracle_new_bound[where V = V and m = m and \<sigma> = \<sigma>, OF Vm None])
          show "0 \<le> (real (upfs_pot \<sigma> (a # A)) - real (card ?S)) / ?T"
            using cS T by (simp add: divide_nonneg_pos)
          fix y
          show "spmf (map_spmf fst (exec_gpv (rf_oracle V)
                (upfs_check A (False \<or> fst (Some y, \<sigma>(m \<mapsto> y)) = Some t))
                (snd (Some y, \<sigma>(m \<mapsto> y))))) True
              \<le> (if y \<in> snd ` ?S then 1 else (real (upfs_pot \<sigma> (a # A)) - real (card ?S)) / ?T)"
          proof (cases "y \<in> snd ` ?S")
            case True
            then show ?thesis
              by (simp add: pmf_le_1)
          next
            case False
            have tS: "t \<in> snd ` ?S"
              using a by (intro image_eqI[where x = "(m, t)"]) auto
            have yt: "y \<noteq> t"
              using False tS by auto
            have nb': "\<not> upfs_bad (\<sigma>(m \<mapsto> y)) A"
              by (rule upfs_bad_new[OF Cons.prems None _ False]) auto
            have pn: "upfs_pot (\<sigma>(m \<mapsto> y)) A + card ?S \<le> upfs_pot \<sigma> (a # A)"
              by (rule upfs_pot_new[where \<sigma> = \<sigma> and m = m, OF None]) auto
            have "spmf (map_spmf fst (exec_gpv (rf_oracle V) (upfs_check A False) (\<sigma>(m \<mapsto> y)))) True
                \<le> upfs_pot (\<sigma>(m \<mapsto> y)) A / ?T"
              using Cons.IH[OF nb', of False] unfolding if_False .
            also have "\<dots> \<le> (real (upfs_pot \<sigma> (a # A)) - real (card ?S)) / ?T"
              using pn T by (intro divide_right_mono) linarith+
            finally show ?thesis
              using False yt by simp
          qed
        qed
        also have "\<dots> \<le> upfs_pot \<sigma> (a # A) / ?T"
          using card_image_le[OF fS, of snd] T
          by (simp add: field_simps divide_right_mono)
        finally have "spmf (map_spmf fst
              (exec_gpv (rf_oracle V) (upfs_check ((m, t) # A) False) \<sigma>)) True
            \<le> upfs_pot \<sigma> (a # A) / ?T"
          by (simp only: upfs_check_Cons)
        then show ?thesis
          using a False by simp
      qed
    next
      case notV: False
      then show ?thesis
        using False a step[OF nb mono] by (simp add: upfs_check_Cons rf_oracle_invalid)
    qed
  qed
qed

lemma upfs_pot_snoc: "upfs_pot \<sigma> (A @ [x]) \<le> upfs_pot \<sigma> A + 1"
proof -
  have "{p \<in> set (A @ [x]). fst p \<notin> dom \<sigma>} \<subseteq> insert x {p \<in> set A. fst p \<notin> dom \<sigma>}"
    by auto
  then have "upfs_pot \<sigma> (A @ [x]) \<le> card (insert x {p \<in> set A. fst p \<notin> dom \<sigma>})"
    unfolding upfs_pot_def by (intro card_mono) simp_all
  also have "\<dots> \<le> Suc (upfs_pot \<sigma> A)"
    unfolding upfs_pot_def by (simp add: card_insert_if)
  finally show ?thesis
    by simp
qed

lemma upfs_bad_snoc:
  assumes "\<not> upfs_bad \<sigma> A" and "\<sigma> (fst x) = None"
  shows "\<not> upfs_bad \<sigma> (A @ [x])"
  using assms unfolding upfs_bad_def by auto

text \<open>Lemma @{text upfs_ideal_aux} combines these facts by induction over the run of the adversary.
  Let the adversary make at most @{text k} attempts, and let the state be not bad. Then the
  probability of @{text True} is at most the potential plus @{text k}, over the number of tags.
  The lemma needs no bound for the queries for tags.\<close>

lemma upfs_ideal_aux:
  fixes \<sigma> :: "'m \<rightharpoonup> 't::finite"
  assumes "interaction_bounded_by (Not \<circ> isl) g (enat k)" and "dom \<sigma> \<subseteq> L"
    and "\<not> upfs_bad \<sigma> A"
  shows "ennreal (spmf (exec_gpv (upfs_rf_oracle V) g ((L, A), \<sigma>)
      \<bind> (\<lambda>y. upfs_ideal_final V (snd y))) True)
    \<le> ennreal ((upfs_pot \<sigma> A + k) / card (UNIV :: 't set))"
  using assms
proof (induction arbitrary: g k L A \<sigma> rule: exec_gpv_fixp_induct)
  case adm
  show ?case
    by (intro cont_intro ccpo_class.admissible_leI)
next
  case bottom
  show ?case
    by simp
next
  case (step exec')
  let ?O = "upfs_rf_oracle V" and ?F = "\<lambda>y. upfs_ideal_final V (snd y)"
  let ?T = "real (card (UNIV :: 't set))"
  have T: "0 < ?T"
    by simp
  have IH: "spmf (exec' g' ((L', A'), \<sigma>') \<bind> ?F) True \<le> (upfs_pot \<sigma>' A' + k') / ?T"
    if "interaction_bounded_by (Not \<circ> isl) g' (enat k')" "dom \<sigma>' \<subseteq> L'" "\<not> upfs_bad \<sigma>' A'"
    for g' k' L' A' \<sigma>'
    using step.IH[OF that] by (simp add: divide_nonneg_pos)
  have r0: "0 \<le> (upfs_pot \<sigma> A + k) / ?T"
    by simp
  have unfold: "(the_gpv g \<bind> case_generat (\<lambda>x. return_spmf (x, ((L, A), \<sigma>)))
        (\<lambda>out c. ?O ((L, A), \<sigma>) out \<bind> (\<lambda>(x, y). exec' (c x) y))) \<bind> ?F
      = the_gpv g \<bind> (\<lambda>generat.
      case_generat (\<lambda>x. return_spmf (x, ((L, A), \<sigma>)))
        (\<lambda>out c. ?O ((L, A), \<sigma>) out \<bind> (\<lambda>(x, y). exec' (c x) y)) generat \<bind> ?F)"
    by simp
  have main: "spmf (case_generat (\<lambda>x. return_spmf (x, ((L, A), \<sigma>)))
        (\<lambda>out c. ?O ((L, A), \<sigma>) out \<bind> (\<lambda>(x, y). exec' (c x) y)) generat \<bind> ?F) True
      \<le> (upfs_pot \<sigma> A + k) / ?T" if g: "generat \<in> set_spmf (the_gpv g)" for generat
  proof (cases generat)
    case (Pure x)
    have "spmf (upfs_ideal_final V ((L, A), \<sigma>)) True \<le> upfs_pot \<sigma> A / ?T"
      using upfs_check_ideal[OF step.prems(3), of V False] by (simp add: upfs_ideal_final_def)
    also have "\<dots> \<le> (upfs_pot \<sigma> A + k) / ?T"
      using T by (simp add: divide_right_mono)
    finally show ?thesis
      using Pure by simp
  next
    case (IO out c)
    have io: "IO out c \<in> set_spmf (the_gpv g)"
      using g IO by simp
    show ?thesis
    proof (cases out)
      case (Inl m)
      have c3: "\<And>x. interaction_bounded_by (Not \<circ> isl) (c x) (enat k)"
        by (rule interaction_bounded_by_contD_ignore[OF step.prems(1) io])
      have ih: "spmf (exec' (c x) ((insert m L, A), \<sigma>') \<bind> ?F) True
          \<le> (upfs_pot \<sigma>' A + k) / ?T"
        if "dom \<sigma>' \<subseteq> insert m L" "\<not> upfs_bad \<sigma>' A" for x \<sigma>'
        by (rule IH[OF c3 that(1) that(2)])
      have e: "?O ((L, A), \<sigma>) out \<bind> (\<lambda>(x, y). exec' (c x) y) \<bind> ?F
          = rf_oracle V \<sigma> m \<bind> (\<lambda>z. exec' (c (Inl (fst z))) ((insert m L, A), snd z) \<bind> ?F)"
        by (simp add: Inl upfs_rf_oracle_def bind_map_spmf o_def split_def)
      have dsub: "dom \<sigma> \<subseteq> insert m L"
        using step.prems(2) by auto
      have key: "spmf (rf_oracle V \<sigma> m \<bind> (\<lambda>z. exec' (c (Inl (fst z))) ((insert m L, A), snd z)
            \<bind> ?F)) True \<le> (upfs_pot \<sigma> A + k) / ?T"
      proof (cases "V m")
        case Vm: True
        show ?thesis
        proof (cases "\<sigma> m")
          case (Some v)
          show ?thesis
            using Vm Some ih[OF dsub step.prems(3)] by (simp add: rf_oracle_old)
        next
          case None
          let ?S = "{p \<in> set A. fst p = m}"
          have fS: "finite ?S"
            by simp
          have pn: "upfs_pot (\<sigma>(m \<mapsto> y)) A + card ?S \<le> upfs_pot \<sigma> A" for y
            by (rule upfs_pot_new[where \<sigma> = \<sigma> and m = m, OF None subset_refl])
          have "spmf (rf_oracle V \<sigma> m \<bind> (\<lambda>z. exec' (c (Inl (fst z))) ((insert m L, A), snd z)
              \<bind> ?F)) True
            \<le> card (snd ` ?S) / ?T + (real (upfs_pot \<sigma> A) - real (card ?S) + k) / ?T"
          proof (rule rf_oracle_new_bound[where V = V and m = m and \<sigma> = \<sigma>, OF Vm None])
            show "0 \<le> (real (upfs_pot \<sigma> A) - real (card ?S) + k) / ?T"
              using pn[of undefined] by (intro divide_nonneg_pos) simp_all
            fix y
            show "spmf (exec' (c (Inl (fst (Some y, \<sigma>(m \<mapsto> y))))) ((insert m L, A),
                  snd (Some y, \<sigma>(m \<mapsto> y))) \<bind> ?F) True
                \<le> (if y \<in> snd ` ?S then 1 else
                  (real (upfs_pot \<sigma> A) - real (card ?S) + k) / ?T)"
            proof (cases "y \<in> snd ` ?S")
              case True
              then show ?thesis
                by (simp add: pmf_le_1)
            next
              case False
              have nb': "\<not> upfs_bad (\<sigma>(m \<mapsto> y)) A"
                by (rule upfs_bad_new[OF step.prems(3) None subset_refl False])
              have dd: "dom (\<sigma>(m \<mapsto> y)) \<subseteq> insert m L"
                using dsub by auto
              have "spmf (exec' (c (Inl (Some y))) ((insert m L, A), \<sigma>(m \<mapsto> y)) \<bind> ?F) True
                  \<le> (upfs_pot (\<sigma>(m \<mapsto> y)) A + k) / ?T"
                by (rule ih[OF dd nb'])
              also have "\<dots> \<le> (real (upfs_pot \<sigma> A) - real (card ?S) + k) / ?T"
                using pn[of y] T by (intro divide_right_mono) linarith+
              finally show ?thesis
                using False by simp
            qed
          qed
          also have "\<dots> \<le> (upfs_pot \<sigma> A + k) / ?T"
            using card_image_le[OF fS, of snd] T
            by (simp add: field_simps divide_right_mono add_divide_distrib[symmetric])
          finally show ?thesis .
        qed
      next
        case False
        then show ?thesis
          using ih[OF dsub step.prems(3)] by (simp add: rf_oracle_invalid)
      qed
      show ?thesis
        unfolding IO generat.case Inl[symmetric] using e key by simp
    next
      case (Inr mt)
      obtain m t where mt: "mt = (m, t)"
        by (cases mt)
      have Q: "(Not \<circ> isl) out"
        using Inr by simp
      have h: "\<And>x. 0 < enat k \<and> interaction_bounded_by (Not \<circ> isl) (c x) (enat k - 1)"
        by (rule interaction_bounded_by_contD[OF step.prems(1) io Q])
      have c1: "0 < enat k" and c2: "\<And>x. interaction_bounded_by (Not \<circ> isl) (c x) (enat k - 1)"
        using h by blast+
      obtain k' where k': "k = Suc k'"
        using c1 by (cases k) (simp_all add: zero_enat_def)
      have c2': "\<And>x. interaction_bounded_by (Not \<circ> isl) (c x) (enat k')"
        using c2 k' by (simp add: one_enat_def)
      let ?A = "if V m \<and> m \<notin> L then A @ [(m, t)] else A"
      have nb: "\<not> upfs_bad \<sigma> ?A"
      proof (cases "V m \<and> m \<notin> L")
        case True
        then have "\<sigma> m = None"
          using step.prems(2) by auto
        then have "\<not> upfs_bad \<sigma> (A @ [(m, t)])"
          by (intro upfs_bad_snoc[OF step.prems(3)]) simp
        then show ?thesis
          using True by simp
      next
        case False
        show ?thesis
          unfolding if_not_P[OF False] by (rule step.prems(3))
      qed
      have pot: "upfs_pot \<sigma> ?A \<le> upfs_pot \<sigma> A + 1"
      proof (cases "V m \<and> m \<notin> L")
        case True
        show ?thesis
          unfolding if_P[OF True] by (rule upfs_pot_snoc)
      next
        case False
        show ?thesis
          unfolding if_not_P[OF False] by simp
      qed
      have ih: "spmf (exec' (c (Inr ())) ((L, ?A), \<sigma>) \<bind> ?F) True
          \<le> (upfs_pot \<sigma> ?A + k') / ?T"
        by (rule IH[OF c2' step.prems(2) nb])
      have e: "?O ((L, A), \<sigma>) out \<bind> (\<lambda>(x, y). exec' (c x) y) \<bind> ?F
          = exec' (c (Inr ())) ((L, ?A), \<sigma>) \<bind> ?F"
        by (simp add: Inr mt upfs_rf_oracle_def)
      have "(upfs_pot \<sigma> ?A + k') / ?T \<le> (upfs_pot \<sigma> A + k) / ?T"
        using pot k' T by (intro divide_right_mono) simp_all
      then show ?thesis
        unfolding IO generat.case e using ih by linarith
    qed
  qed
  show ?case
    unfolding unfold ennreal_le_iff[OF r0] by (rule spmf_bind_leI[OF main r0])
qed

text \<open>The theorem below combines the two worlds. At the start, the potential is zero, and
  @{text "q\<^sub>v"} attempts remain. Therefore the probability of @{text True} in the ideal world is at
  most @{text "q\<^sub>v / card (UNIV :: 't set)"}. The theorem needs only the bound @{text "q\<^sub>v"} for
  the attempts. It holds for every MAC and every predicate @{text V}.\<close>

theorem prf_imp_upfs:
  fixes M :: "(block, 'm, 't::finite) mac_mode" and qv :: nat
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "upfs_advantage M V \<A>
    \<le> mac_prf_advantage M V (upfs_prf_reduction V \<A>) + qv / card (UNIV :: 't set)"
proof -
  let ?B = "upfs_prf_reduction V \<A>"
  have ideal: "spmf (run_gpv (rf_oracle V) ?B Map.empty) True \<le> qv / card (UNIV :: 't set)"
    unfolding upfs_ideal_eq
    using upfs_ideal_aux[where L = "{}" and \<sigma> = Map.empty and A = "[]" and V = V, OF assms]
    by (simp add: upfs_pot_def upfs_bad_def)
  have "upfs_advantage M V \<A> = spmf (key_gen \<bind> (\<lambda>k. run_gpv (mac_oracle M V k) ?B ())) True"
    by (simp add: upfs_advantage_def upfs_game_def upfs_real split_def)
  with ideal show ?thesis
    unfolding mac_prf_advantage_def by linarith
qed

text \<open>The reduction asks for at most @{text q} tags, and then it asks for one tag for each recorded
  attempt. The list has at most @{text "q\<^sub>v"} entries. Therefore the reduction makes at most
  @{text "q + q\<^sub>v"} queries (lemma @{text upfs_prf_reduction_bounded}). The proof counts the
  entries of the list during the run of the adversary (lemma @{text upfs_inline_count}).
  The reduction terminates if the adversary terminates (lemma
  @{text upfs_prf_reduction_lossless}).\<close>

lemma upfs_inline1_count:
  assumes "interaction_bounded_by (Not \<circ> isl) g (enat k)"
  shows "\<forall>r \<in> set_spmf (inline1 (upfs_prf_callee V) g s). (case r of
      Inl (a, s') \<Rightarrow> length (snd s') \<le> length (snd s) + k
    | Inr (out, o', rp) \<Rightarrow> \<exists>L1 A1 k'. o' = (\<lambda>x. Done (Inl x, (insert out L1, A1))) \<and>
        length A1 + k' \<le> length (snd s) + k \<and>
        (\<forall>x. interaction_bounded_by (Not \<circ> isl) (rp x) (enat k')))"
  using assms
proof (induction arbitrary: g s k rule: inline1_fixp_induct)
  case adm
  show ?case by simp
next
  case bottom
  show ?case by simp
next
  case (step inline1')
  show ?case
  proof (intro ballI)
    fix r
    assume r: "r \<in> set_spmf (the_gpv g \<bind> case_generat (\<lambda>x. return_spmf (Inl (x, s)))
      (\<lambda>out rpv. the_gpv (upfs_prf_callee V s out) \<bind>
        case_generat (\<lambda>(x, y). inline1' (rpv x) y)
          (\<lambda>out rpv'. return_spmf (Inr (out, rpv', rpv)))))"
    then obtain generat where gen: "generat \<in> set_spmf (the_gpv g)"
      and rg: "r \<in> set_spmf (case_generat (\<lambda>x. return_spmf (Inl (x, s)))
        (\<lambda>out rpv. the_gpv (upfs_prf_callee V s out) \<bind>
          case_generat (\<lambda>(x, y). inline1' (rpv x) y)
            (\<lambda>out rpv'. return_spmf (Inr (out, rpv', rpv)))) generat)"
      by auto
    show "case r of Inl (a, s') \<Rightarrow> length (snd s') \<le> length (snd s) + k
      | Inr (out, o', rp) \<Rightarrow> \<exists>L1 A1 k'. o' = (\<lambda>x. Done (Inl x, (insert out L1, A1))) \<and>
        length A1 + k' \<le> length (snd s) + k \<and>
        (\<forall>x. interaction_bounded_by (Not \<circ> isl) (rp x) (enat k'))"
    proof (cases generat)
      case (Pure x)
      then show ?thesis
        using rg by simp
    next
      case (IO out c)
      obtain L A where s: "s = (L, A)"
        by (cases s)
      have io: "IO out c \<in> set_spmf (the_gpv g)"
        using gen IO by simp
      show ?thesis
      proof (cases out)
        case (Inl m)
        have "\<And>x. interaction_bounded_by (Not \<circ> isl) (c x) (enat k)"
          by (rule interaction_bounded_by_contD_ignore[OF step.prems io])
        then show ?thesis
          using rg IO Inl s by (auto simp add: upfs_prf_callee_def)
      next
        case (Inr mt)
        obtain m t where mt: "mt = (m, t)"
          by (cases mt)
        have Q: "(Not \<circ> isl) out"
          using Inr by simp
        have h: "\<And>x. 0 < enat k \<and> interaction_bounded_by (Not \<circ> isl) (c x) (enat k - 1)"
          by (rule interaction_bounded_by_contD[OF step.prems io Q])
        obtain k' where k': "k = Suc k'"
          using h[of undefined] by (cases k) (simp_all add: zero_enat_def)
        have c': "interaction_bounded_by (Not \<circ> isl) (c x) (enat k')" for x
          using h[of x] k' by (simp add: one_enat_def)
        define A2 where "A2 = (if V m \<and> m \<notin> L then A @ [(m, t)] else A)"
        have rr: "r \<in> set_spmf (inline1' (c (Inr ())) (L, A2))"
          using rg IO Inr mt s by (simp add: upfs_prf_callee_def A2_def)
        have len: "length A2 \<le> length A + 1"
          by (simp add: A2_def)
        have ih: "case r of
            Inl (a, s') \<Rightarrow> length (snd s') \<le> length A2 + k'
          | Inr (out, o', rp) \<Rightarrow> \<exists>L1 A1 k''. o' = (\<lambda>x. Done (Inl x, (insert out L1, A1))) \<and>
              length A1 + k'' \<le> length A2 + k' \<and>
              (\<forall>x. interaction_bounded_by (Not \<circ> isl) (rp x) (enat k''))"
          using bspec[OF step.IH[OF c'[of "Inr ()"]] rr] unfolding snd_conv .
        show ?thesis
        proof (cases r)
          case (Inl p)
          obtain a s' where p: "p = (a, s')"
            by (cases p)
          from ih[unfolded Inl p] have "length (snd s') \<le> length A2 + k'"
            by simp
          then show ?thesis
            unfolding Inl p using len s k' by simp
        next
          case (Inr p)
          obtain out o' rp where p: "p = (out, o', rp)"
            by (metis prod.exhaust)
          from ih[unfolded Inr p]
          obtain L1 A1 k'' where "o' = (\<lambda>x. Done (Inl x, (insert out L1, A1)))"
            and "length A1 + k'' \<le> length A2 + k'"
            and "\<forall>x. interaction_bounded_by (Not \<circ> isl) (rp x) (enat k'')"
            by auto
          then show ?thesis
            unfolding Inr p using len s k' by (auto intro!: exI[of _ L1] exI[of _ A1] exI[of _ k''])
        qed
      qed
    qed
  qed
qed

lemma upfs_inline_count_aux:
  assumes "x \<in> results'_gpv gpv'"
  shows "\<forall>g s k. gpv' = inline (upfs_prf_callee V) g s \<longrightarrow>
    interaction_bounded_by (Not \<circ> isl) g (enat k) \<longrightarrow> length (snd (snd x)) \<le> length (snd s) + k"
  using assms
proof (induction rule: results'_gpv_induct)
  case (Pure generat gpv'')
  show ?case
  proof (intro allI impI)
    fix g s k
    assume eq: "gpv'' = inline (upfs_prf_callee V) g s"
      and b: "interaction_bounded_by (Not \<circ> isl) g (enat k)"
    from Pure(1) obtain res where res: "res \<in> set_spmf (inline1 (upfs_prf_callee V) g s)"
      and gen: "generat = (case res of Inl xs \<Rightarrow> Pure xs
        | Inr (out, orc, rpv) \<Rightarrow> IO out (\<lambda>input. bind_gpv (orc input)
            (\<lambda>(x, s'). inline (upfs_prf_callee V) (rpv x) s')))"
      unfolding eq inline_sel by auto
    from bspec[OF upfs_inline1_count[OF b, of V s] res] gen Pure(2)
    show "length (snd (snd x)) \<le> length (snd s) + k"
      by (cases res) (auto split: prod.splits)
  qed
next
  case (Cont generat gpv'' c input)
  show ?case
  proof (intro allI impI)
    fix g s k
    assume eq: "gpv'' = inline (upfs_prf_callee V) g s"
      and b: "interaction_bounded_by (Not \<circ> isl) g (enat k)"
    from Cont(1) obtain res where res: "res \<in> set_spmf (inline1 (upfs_prf_callee V) g s)"
      and gen: "generat = (case res of Inl xs \<Rightarrow> Pure xs
        | Inr (out, orc, rpv) \<Rightarrow> IO out (\<lambda>input. bind_gpv (orc input)
            (\<lambda>(x, s'). inline (upfs_prf_callee V) (rpv x) s')))"
      unfolding eq inline_sel by auto
    show "length (snd (snd x)) \<le> length (snd s) + k"
    proof (cases res)
      case (Inl xs)
      then show ?thesis
        using gen Cont(2) by simp
    next
      case (Inr p)
      obtain out orc rpv where p: "p = (out, orc, rpv)"
        by (metis prod.exhaust)
      from bspec[OF upfs_inline1_count[OF b, of V s] res] Inr p
      obtain L1 A1 k' where o: "orc = (\<lambda>x. Done (Inl x, (insert out L1, A1)))"
        and lk: "length A1 + k' \<le> length (snd s) + k"
        and rb: "\<forall>x. interaction_bounded_by (Not \<circ> isl) (rpv x) (enat k')"
        by auto
      have c: "c = (\<lambda>input. inline (upfs_prf_callee V) (rpv (Inl input)) (insert out L1, A1))"
        using gen Cont(2) Inr p o by auto
      have "length (snd (snd x)) \<le> length (snd (insert out L1, A1)) + k'"
        using Cont(4) c rb by blast
      then show ?thesis
        using lk by simp
    qed
  qed
qed

lemma upfs_inline_count:
  assumes "x \<in> results'_gpv (inline (upfs_prf_callee V) g s)"
    and "interaction_bounded_by (Not \<circ> isl) g (enat k)"
  shows "length (snd (snd x)) \<le> length (snd s) + k"
  using upfs_inline_count_aux[OF assms(1)] assms(2) by blast

lemma upfs_check_bounded: "interaction_any_bounded_by (upfs_check A w) (enat (length A))"
proof (induction A arbitrary: w)
  case Nil
  show ?case
    by simp
next
  case (Cons a A)
  obtain m t where "a = (m, t)"
    by (cases a)
  with Cons show ?case
    by (simp add: eSuc_enat[symmetric] one_enat_def)
qed

lemma upfs_prf_reduction_bounded:
  fixes q qv :: nat
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "interaction_any_bounded_by (upfs_prf_reduction V \<A>) (q + qv)"
proof -
  have inl: "interaction_any_bounded_by (inline (upfs_prf_callee V) \<A> ({}, [])) (enat q * 1)"
    by (rule interaction_bounded_by_inline[OF assms(1)])
      (auto simp: upfs_prf_callee_def one_enat_def split: sum.splits prod.splits)
  have "interaction_any_bounded_by (upfs_prf_reduction V \<A>)
      (enat q * 1 + (SUP x \<in> results'_gpv (inline (upfs_prf_callee V) \<A> ({}, [])).
        enat (length (snd (snd x)))))"
    unfolding upfs_prf_reduction_def
    by (rule interaction_bounded_by_bindI[OF inl])
      (auto simp: split_def intro: upfs_check_bounded)
  moreover have "(SUP x \<in> results'_gpv (inline (upfs_prf_callee V) \<A> ({}, [])).
      enat (length (snd (snd x)))) \<le> enat qv"
  proof (rule SUP_least)
    fix x
    assume x: "x \<in> results'_gpv (inline (upfs_prf_callee V) \<A> ({}, []))"
    show "enat (length (snd (snd x))) \<le> enat qv"
      using upfs_inline_count[OF x assms(2)] by simp
  qed
  ultimately have "interaction_any_bounded_by (upfs_prf_reduction V \<A>) (enat q * 1 + enat qv)"
    by (rule interaction_bounded_by_mono[OF _ add_left_mono])
  then show ?thesis
    by simp
qed

lemma upfs_check_lossless: "lossless_gpv \<I>_full (upfs_check A w)"
  by (induction A arbitrary: w) (auto split: prod.splits)

lemma upfs_prf_reduction_lossless:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (upfs_prf_reduction V \<A>)"
proof -
  have "lossless_gpv \<I>_full (inline (upfs_prf_callee V) \<A> ({}, []))"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = \<I>_full, OF assms])
      (auto simp: upfs_prf_callee_def split: sum.splits prod.splits)
  then show ?thesis
    unfolding upfs_prf_reduction_def
    by (rule gen_lossless_bind_gpvI) (auto simp: upfs_check_lossless split: prod.splits)
qed

text \<open>Theorems @{text cbc_mac_prf} and @{text cmac_prf} bound the advantage of the reduction with
  @{text "q + q\<^sub>v"} queries. The corollaries below combine these bounds with theorem
  @{text prf_imp_upfs}. In contrast to the corollaries @{text cbc_mac_upfs} and @{text cmac_upfs},
  the number @{text "q\<^sub>v"} multiplies only the term @{text "1 / 2 ^ 128"}. The corollaries do not
  assume @{text "0 < q\<^sub>v"}.\<close>

corollary cbc_mac_upfs_direct:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> cipher_prf.advantage (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))
      + ((q + qv) * len)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
proof -
  have "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upfs_prf_reduction V \<A>) + qv / card (UNIV :: block set)"
    by (rule prf_imp_upfs[OF assms(4)])
  moreover have "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upfs_prf_reduction V \<A>)
    \<le> cipher_prf.advantage (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V \<A>))
      + ((real q + real qv) * len)\<^sup>2 / 2 ^ 129"
    using cbc_mac_prf[OF assms(1,2) upfs_prf_reduction_bounded[OF assms(3,4)]
        upfs_prf_reduction_lossless[OF assms(5)]] by simp
  moreover have "card (UNIV :: block set) = 2 ^ 128"
    by (simp add: card_word)
  ultimately show ?thesis by simp
qed

corollary cmac_upfs_direct:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upfs_prf_reduction (\<lambda>m. length m \<le> 16 * len) \<A>))
      + ((q + qv) * len + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
proof -
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  have "upfs_advantage \<C>\<M>\<A>\<C> ?V \<A>
    \<le> mac_prf_advantage \<C>\<M>\<A>\<C> ?V (upfs_prf_reduction ?V \<A>) + qv / card (UNIV :: block set)"
    by (rule prf_imp_upfs[OF assms(3)])
  moreover have "mac_prf_advantage \<C>\<M>\<A>\<C> ?V (upfs_prf_reduction ?V \<A>)
    \<le> cipher_prf.advantage (cmac_reduction ?V (upfs_prf_reduction ?V \<A>))
      + ((real q + real qv) * len + 1)\<^sup>2 / 2 ^ 129"
    using cmac_prf[OF assms(1) upfs_prf_reduction_bounded[OF assms(2,3)]
        upfs_prf_reduction_lossless[OF assms(4)]] by simp
  moreover have "card (UNIV :: block set) = 2 ^ 128"
    by (simp add: card_word)
  ultimately show ?thesis by simp
qed

text \<open>In a second form of the game, the second oracle answers each forgery attempt with a verdict.
  The verdict says whether the attempt is valid at the time of the query. This game is the game
  @{text verdict_game} of the locale (lemma @{text upfs_verdict_game_eq}). For an adversary that
  terminates, the advantage in this game is equal to the advantage of a reduction in the first
  game (theorem @{text upfs_verdict}). The reduction is @{text verdict_reduction} of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close>. It answers every attempt with the verdict
  @{text False}.\<close>

definition upfs_verdict_oracle :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow>
    ('m + 'm \<times> 't, 't option + bool, bool \<times> 'm set) callee" where
  "upfs_verdict_oracle M V k = (\<lambda>(w, L) q. case q of
     Inl m \<Rightarrow>
       return_spmf (Inl (if V m then Some (mac_tag M (cipher k) m) else None), (w, insert m L))
   | Inr (m, t) \<Rightarrow>
       (let v = (V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t) in return_spmf (Inr v, (w \<or> v, L))))"

definition upfs_verdict_game ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_verdict_forger \<Rightarrow> bool spmf" where
  "upfs_verdict_game M V \<A> = do {
     k \<leftarrow> key_gen;
     (_, (w, _)) \<leftarrow> exec_gpv (upfs_verdict_oracle M V k) \<A> (False, {});
     return_spmf w
   }"

definition upfs_verdict_advantage ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_verdict_forger \<Rightarrow> real" where
  "upfs_verdict_advantage M V \<A> = spmf (upfs_verdict_game M V \<A>) True"

lemma upfs_verdict_game_eq: "upfs_verdict_game M V \<A> = mac_attempts.verdict_game M V \<A>"
proof -
  have "upfs_verdict_oracle M V k = mac_attempts.verdict_oracle M V k" for k
    by (auto simp add: fun_eq_iff upfs_verdict_oracle_def mac_attempts.verdict_oracle_def
        tag_oracle_def mac_check_def Let_def split: sum.split)
  then show ?thesis
    by (simp add: upfs_verdict_game_def mac_attempts.verdict_game_def)
qed

theorem upfs_verdict:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage M V \<A> = upfs_advantage M V (verdict_reduction \<A>)"
  unfolding upfs_verdict_advantage_def upfs_advantage_def upfs_verdict_game_eq upfs_game_eq
    mac_attempts.verdict_game_eq[OF assms] ..

text \<open>The reduction makes at most as many queries of each kind as the adversary, and it
  terminates if the adversary terminates. Therefore the bounds for \<^latex>\<open>\texttt{CBC-MAC}\<close> and
  \<^latex>\<open>\texttt{CMAC}\<close> also hold in the game with verdicts.\<close>

corollary cbc_mac_upfs_verdict:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> qv * (cipher_prf.advantage
          (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv (verdict_reduction \<A>))))
        + ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
  unfolding upfs_verdict[OF assms(5)]
  by (rule cbc_mac_upfs[OF assms(1,2)
        bounded_verdict_reduction[where Q = id, simplified, OF assms(3)]
        bounded_verdict_reduction[OF assms(4)] lossless_verdict[OF assms(5)]])

corollary cmac_upfs_verdict:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv (verdict_reduction \<A>))))
        + ((q + 1) * len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
  unfolding upfs_verdict[OF assms(4)]
  by (rule cmac_upfs[OF assms(1) bounded_verdict_reduction[where Q = id, simplified, OF assms(2)]
        bounded_verdict_reduction[OF assms(3)] lossless_verdict[OF assms(4)]])

text \<open>The direct bounds also hold in the game with verdicts. In these bounds, @{text "q\<^sub>v"}
  multiplies only the term @{text "1 / 2 ^ 128"}, as in @{text cbc_mac_upfs_direct} and
  @{text cmac_upfs_direct}.\<close>

corollary cbc_mac_upfs_verdict_direct:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> cipher_prf.advantage
          (mac_reduction cbc_mac_gpv V (upfs_prf_reduction V (verdict_reduction \<A>)))
      + ((q + qv) * len)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
  unfolding upfs_verdict[OF assms(5)]
  by (rule cbc_mac_upfs_direct[OF assms(1,2)
        bounded_verdict_reduction[where Q = id, simplified, OF assms(3)]
        bounded_verdict_reduction[OF assms(4)] lossless_verdict[OF assms(5)]])

corollary cmac_upfs_verdict_direct:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_verdict_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upfs_prf_reduction (\<lambda>m. length m \<le> 16 * len) (verdict_reduction \<A>)))
      + ((q + qv) * len + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
  unfolding upfs_verdict[OF assms(4)]
  by (rule cmac_upfs_direct[OF assms(1)
        bounded_verdict_reduction[where Q = id, simplified, OF assms(2)]
        bounded_verdict_reduction[OF assms(3)] lossless_verdict[OF assms(4)]])

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_MAC_Attempts\<close>\<close>
