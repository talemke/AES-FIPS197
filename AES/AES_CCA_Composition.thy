subsection \<open>Composition Step for IND-CCA\<close>

text \<open>\<^latex>\<open>\label{sec:cca-composition}\<close>This subsection proves the step from \<^latex>\<open>\texttt{IND-CPA}\<close> and
  \<^latex>\<open>\texttt{INT-CTXT}\<close> to \<^latex>\<open>\texttt{IND-CCA}\<close> once, for a general encryption oracle. The step is
  the theorem of \<^citet>\<open>\<open>Theorem 3.1\<close> in BN00\<close>. This document has two instances: an AEAD mode with a
  nonce (\<^latex>\<open>Section~\ref{sec:ind-cca}\<close>) and the Encrypt-then-MAC composition with a random initial
  value (\<^latex>\<open>Section~\ref{sec:library-notions}\<close>).

  The proof has two steps. Step 1 bounds the \<^latex>\<open>\texttt{IND-CCA}\<close> advantage by a sum of two terms.
  The terms are the \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of a first reduction and the probability that a
  second reduction wins a game with several forgery attempts. Step 2 reduces several attempts to one
  with the factor @{text "q\<^sub>v"}, which bounds the number of decryption queries.
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> gives the idea of the proof.\<close>

theory AES_CCA_Composition
  imports AES_Security Game_Based_Crypto.Guessing_Many_One
begin \<comment> \<open>begin-theory \<open>AES_CCA_Composition\<close>\<close>

subsubsection \<open>Reductions from Several Forgery Attempts to One\<close>

text \<open>The reduction from several attempts to one is @{text "guessing_many_one.reduction"} of the
  library \<^citep>\<open>LSB17\<close>. The library calls a forgery attempt a guess. The reduction chooses an index
  below @{text "q\<^sub>v"} uniformly at random. It runs the adversary up to the forgery attempt with this
  index, stops it there and returns this attempt as its forgery.

  For this purpose, the reduction runs the adversary in a form that can stop. Each answer is
  optional, and the answer @{text None} stops the adversary. The following interface describes these
  answers. It admits @{text None} and every answer that the original interface admits.\<close>

context includes \<I>.lifting begin \<comment> \<open>begin-context\<close>

lift_definition stop_\<I> :: "('out, 'in) \<I> \<Rightarrow> ('out, 'in option) \<I>" is
  "\<lambda>resps out. insert None (Some ` resps out)" .

end \<comment> \<open>end-context\<close>

lemma responses_stop_\<I> [simp]:
  "responses_\<I> (stop_\<I> \<I>) out = insert None (Some ` responses_\<I> \<I> out)"
  by (simp add: responses_\<I>.rep_eq stop_\<I>.rep_eq)

lemma outs_stop_\<I> [simp]: "outs_\<I> (stop_\<I> \<I>) = UNIV"
proof (rule equalityI[OF subset_UNIV subsetI])
  fix x
  have "responses_\<I> (stop_\<I> \<I>) x \<noteq> {}" by simp
  thus "x \<in> outs_\<I> (stop_\<I> \<I>)"
    by (rule contrapos_np) (simp add: responses_\<I>_empty_iff[symmetric])
qed

lemma WT_gpv_stop_\<I> [simp, intro!]: "stop_\<I> \<I> \<turnstile>g gpv \<surd>"
  by (coinduction arbitrary: gpv) simp

lemma gpv_stop_GPV:
  "gpv_stop (GPV p) = GPV (map_spmf (map_generat Some id (\<lambda>rpv input.
      case input of None \<Rightarrow> Done None | Some input' \<Rightarrow> gpv_stop (rpv input'))) p)"
  by (rule gpv.expand) simp

lemma lossless_gpv_stop:
  assumes "lossless_gpv \<I> g"
  shows "lossless_gpv (stop_\<I> \<I>) (gpv_stop g)"
  using assms
proof (induction rule: lossless_gpv_induct)
  case (lossless_gpv p)
  show ?case
  proof (rule lossless_gpvI)
    show "lossless_spmf (the_gpv (gpv_stop (GPV p)))"
      using lossless_gpv(1) by (simp add: gpv_stop_GPV)
  next
    fix out c input
    assume "IO out c \<in> set_spmf (the_gpv (gpv_stop (GPV p)))"
      and inp: "input \<in> responses_\<I> (stop_\<I> \<I>) out"
    then obtain x where x: "x \<in> set_spmf p" and "IO out c = map_generat Some id (\<lambda>rpv input.
      case input of None \<Rightarrow> Done None | Some input' \<Rightarrow> gpv_stop (rpv input')) x"
      by (auto simp add: gpv_stop_GPV)
    then obtain c' where c': "IO out c' \<in> set_spmf p"
      and c: "c = (\<lambda>input. case input of None \<Rightarrow> Done None
        | Some input' \<Rightarrow> gpv_stop (c' input'))"
      by (cases x) auto
    show "lossless_gpv (stop_\<I> \<I>) (c input)"
    proof (cases input)
      case None
      thus ?thesis by (simp add: c)
    next
      case (Some a)
      from inp have "a \<in> responses_\<I> \<I> out" by (auto simp add: Some)
      thus ?thesis using lossless_gpv(3)[OF c'] by (simp add: c Some)
    qed
  qed
qed

lemma lossless_gpv_full_plus:
  assumes "lossless_gpv \<I>_full g"
  shows "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) g"
  using assms
proof (induction rule: lossless_gpv_induct)
  case (lossless_gpv p)
  show ?case
    by (rule lossless_gpvI) (use lossless_gpv(1,3) in auto)
qed

text \<open>The instances need the following facts about this reduction. It makes at most as many queries
  as the adversary makes encryption queries. It terminates for every answer if the adversary
  terminates for the answers that its interface admits. Because it chooses an index below
  @{text "q\<^sub>v"}, its termination also needs @{text "0 < q\<^sub>v"}.\<close>

lemma interaction_bounded_by_reduction_oracle:
  "interaction_bounded_by (\<lambda>_. True) (guessing_many_one.reduction_oracle s x) (if isl x then 1
      else 0)"
proof (cases x)
  case (Inl c)
  show ?thesis
  proof (cases s)
    case (Inl g)
    show ?thesis by (simp add: Inl \<open>x = _\<close> guessing_many_one.process_call.simps)
  next
    case (Inr j)
    show ?thesis
      by (simp add: Inr \<open>x = _\<close> guessing_many_one.process_call.simps
          interaction_bounded_by_map_gpv_id)
  qed
next
  case (Inr g)
  show ?thesis
    by (cases s) (simp_all add: Inr guessing_many_one.process_guess.simps
        interaction_bounded_by_map_gpv_id)
qed

lemma interaction_bounded_by_reduction_oracle_isl:
  "isl x \<Longrightarrow> interaction_any_bounded_by (guessing_many_one.reduction_oracle s x) 1"
  using interaction_bounded_by_reduction_oracle[of s x] by simp

lemma interaction_bounded_by_reduction_oracle_not_isl:
  "\<not> isl x \<Longrightarrow> interaction_any_bounded_by (guessing_many_one.reduction_oracle s x) 0"
  using interaction_bounded_by_reduction_oracle[of s x] by simp

lemma interaction_bounded_by_many_one_reduction:
  assumes "interaction_bounded_by isl \<A>' q"
  shows "interaction_any_bounded_by (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>') ()) q"
  unfolding guessing_many_one.reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix j
  have stop: "interaction_bounded_by isl (gpv_stop \<A>') q"
    using assms by (simp add: interaction_bounded_by.simps)
  have inl: "interaction_any_bounded_by
      (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j)) (q * 1)"
    by (rule interaction_bounded_by_inline[OF stop])
      (erule interaction_bounded_by_reduction_oracle_isl
        | erule interaction_bounded_by_reduction_oracle_not_isl)+
  have "interaction_any_bounded_by (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j)
      \<bind> (\<lambda>(_, s). Done (projl s))) (q * 1 + (SUP x\<in>results'_gpv
        (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j)). 0))"
    by (rule interaction_bounded_by_bindI[OF inl, where m = "\<lambda>_. 0"]) (auto split: prod.split)
  moreover have "(SUP x\<in>results'_gpv
        (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j)). (0 :: enat)) = 0"
    by (rule antisym) (auto intro: SUP_least)
  ultimately show "interaction_any_bounded_by (inline_stop guessing_many_one.reduction_oracle \<A>'
      (Inr j)
      \<bind> (\<lambda>(_, s). Done (projl s))) q"
    by simp
qed

lemma lossless_reduction_oracle:
  "lossless_gpv \<I>_full (guessing_many_one.reduction_oracle s x)"
  by (cases s; cases x) (simp_all add: guessing_many_one.process_call.simps
      guessing_many_one.process_guess.simps)

lemma results_reduction_oracle:
  "results_gpv \<I>_full (guessing_many_one.reduction_oracle s x)
    \<subseteq> responses_\<I> (stop_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)) x \<times> UNIV"
  by (cases s; cases x) (auto simp add: guessing_many_one.process_call.simps
      guessing_many_one.process_guess.simps)

lemma lossless_many_one_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>'" and "qv > 0"
  shows "lossless_gpv \<I>_full (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>') ())"
  unfolding guessing_many_one.reduction_def
proof (rule gen_lossless_bind_gpvI)
  have "(0 :: nat) \<in> {..<qv}" using assms(2) by simp
  hence "{..<qv} \<noteq> {}" by auto
  thus "lossless_gpv \<I>_full (lift_spmf (spmf_of_set {..<qv}))" by simp
next
  fix j
  have stop: "lossless_gpv (stop_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)) (gpv_stop \<A>')"
    by (rule lossless_gpv_stop[OF assms(1)])
  have inl: "lossless_gpv \<I>_full (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j))"
    by (rule lossless_inline[where \<I> = "stop_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)" and \<I>' = \<I>_full,
          OF stop])
      (rule WT_gpv_stop_\<I> | rule lossless_reduction_oracle | rule results_reduction_oracle)+
  show "lossless_gpv \<I>_full (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j)
      \<bind> (\<lambda>(_, s). Done (projl s)))"
    by (rule gen_lossless_bind_gpvI[OF inl]) (auto split: prod.split)
qed

text \<open>The theorems with the factor @{text "q\<^sub>v"} use the following step. An inequality that holds
  for a positive number @{text "q\<^sub>v"} stays true after the multiplication with @{text "q\<^sub>v"}. For
  @{text "q\<^sub>v = 0"}, both sides are 0. Therefore these theorems do not assume @{text "0 < q\<^sub>v"}.\<close>

lemma mult_qv_le:
  fixes qv :: nat
  assumes "0 < qv \<Longrightarrow> a \<le> b"
  shows "real qv * a \<le> real qv * b"
proof (cases "qv = 0")
  case True
  then show ?thesis
    by simp
next
  case False
  then show ?thesis
    by (intro mult_left_mono assms) simp_all
qed

subsubsection \<open>Reductions of the Composition\<close>

text \<open>An adversary of the \<^latex>\<open>\texttt{IND-CCA}\<close> game has two oracles: one for left-or-right queries
  and one for decryption queries. Three reductions run such an adversary.

  The reductions have two parameters:
    \<^item> The predicate @{text fwd} holds for the left-or-right queries that the first reduction
      forwards.
    \<^item> The function @{text sel} maps the hidden bit and a left-or-right query to an encryption query.
      It returns @{text None} for a query that is not admissible.

  The reductions do the following:
    \<^item> The first reduction plays the \<^latex>\<open>\texttt{IND-CPA}\<close> game. It forwards the left-or-right queries
      that satisfy @{text fwd} and answers every decryption query with @{text None}.
    \<^item> The second reduction chooses the hidden bit itself. It answers the left-or-right queries with
      its encryption oracle and submits every decryption query as a forgery attempt.
    \<^item> The third reduction is the second reduction followed by the reduction from several attempts to
      one.\<close>

definition cca_cpa_callee :: "('lr \<Rightarrow> bool) \<Rightarrow> unit \<Rightarrow> 'lr + 'd \<Rightarrow>
    (('c option + 'm option) \<times> unit, 'lr, 'c option) gpv" where
  "cca_cpa_callee fwd = (\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> if fwd x then Pause x (\<lambda>c. Done (Inl c, ())) else Done (Inl None, ())
   | Inr _ \<Rightarrow> Done (Inr None, ()))"

definition cca_ctxts_callee :: "(bool \<Rightarrow> 'lr \<Rightarrow> 'q option) \<Rightarrow> bool \<Rightarrow> unit \<Rightarrow> 'lr + 'd \<Rightarrow>
    (('c option + 'm option) \<times> unit, 'q + 'd, 'c option + unit) gpv" where
  "cca_ctxts_callee sel b = (\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> (case sel b x of
         None \<Rightarrow> Done (Inl None, ())
       | Some y \<Rightarrow> Pause (Inl y) (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ())))
   | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ())))"

definition cca_cpa_reduction :: "('lr \<Rightarrow> bool) \<Rightarrow>
    (bool, 'lr + 'd, 'c option + 'm option) gpv \<Rightarrow> (bool, 'lr, 'c option) gpv" where
  "cca_cpa_reduction fwd \<A> = map_gpv fst id (inline (cca_cpa_callee fwd) \<A> ())"

definition cca_ctxts_reduction :: "(bool \<Rightarrow> 'lr \<Rightarrow> 'q option) \<Rightarrow>
    (bool, 'lr + 'd, 'c option + 'm option) gpv \<Rightarrow> (unit, 'q + 'd, 'c option + unit) gpv" where
  "cca_ctxts_reduction sel \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     _ \<leftarrow> inline (cca_ctxts_callee sel b) \<A> ();
     Done ()
   }"

definition cca_ctxt_reduction :: "(bool \<Rightarrow> 'lr \<Rightarrow> 'q option) \<Rightarrow> nat \<Rightarrow>
    (bool, 'lr + 'd, 'c option + 'm option) gpv \<Rightarrow> ('d, 'q, 'c option) gpv" where
  "cca_ctxt_reduction sel qv \<A> =
     guessing_many_one.reduction qv (\<lambda>_ :: unit. cca_ctxts_reduction sel \<A>) ()"

text \<open>The first reduction makes at most as many queries as the adversary makes left-or-right
  queries. It terminates if the adversary terminates.\<close>

lemma bounded_cca_cpa_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (cca_cpa_reduction fwd \<A>) q"
proof -
  have "interaction_any_bounded_by (inline (cca_cpa_callee fwd) \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: cca_cpa_callee_def split: sum.split)
  thus ?thesis
    by (simp add: cca_cpa_reduction_def interaction_bounded_by_map_gpv_id)
qed

lemma lossless_cca_cpa:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (cca_cpa_reduction fwd \<A>)"
proof -
  have "lossless_gpv \<I>_full (inline (cca_cpa_callee fwd) \<A> ())"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = \<I>_full, OF assms])
      (auto simp add: cca_cpa_callee_def split: sum.split)
  thus ?thesis
    by (simp add: cca_cpa_reduction_def)
qed

text \<open>Lemma @{text bounded_cca_ctxts_reduction} bounds the interaction of the second reduction for
  every predicate @{text Q} on truth values. The predicate @{text "Q \<circ> isl"} selects the encryption
  queries for @{text "Q = id"} and the decryption queries for @{text "Q = Not"}. Thus a bound on the
  queries of one kind of the adversary is also a bound for the second reduction.

  The proof uses two facts. A bound on a gpv followed by a computation without queries is a
  bound on the composition. Also, @{const inline} multiplies the bound on the adversary with the
  bound on the oracle.\<close>

lemma bounded_cca_ctxts_reduction:
  assumes "interaction_bounded_by (Q \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Q \<circ> isl) (cca_ctxts_reduction sel \<A>) q"
  unfolding cca_ctxts_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix b :: bool
  have inl: "interaction_bounded_by (Q \<circ> isl) (inline (cca_ctxts_callee sel b) \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: cca_ctxts_callee_def split: sum.split option.split)
  show "interaction_bounded_by (Q \<circ> isl)
      (inline (cca_ctxts_callee sel b) \<A> () \<bind> (\<lambda>_. Done ())) q"
    using bounded_bind_Done[OF inl] by simp
qed

lemma lossless_cca_ctxts:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (cca_ctxts_reduction sel \<A>)"
  unfolding cca_ctxts_reduction_def
proof (rule gen_lossless_bind_gpvI)
  show "lossless_gpv \<I>_full (lift_spmf coin_spmf)" by simp
next
  fix b :: bool
  have inl: "lossless_gpv \<I>_full (inline (cca_ctxts_callee sel b) \<A> ())"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = \<I>_full, OF assms])
      (auto simp add: cca_ctxts_callee_def split: sum.split option.split)
  show "lossless_gpv \<I>_full (inline (cca_ctxts_callee sel b) \<A> () \<bind> (\<lambda>_. Done ()))"
    by (rule gen_lossless_bind_gpvI[OF inl]) simp
qed

text \<open>For the third reduction, two lemmas combine these results.\<close>

lemma bounded_cca_ctxt_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (cca_ctxt_reduction sel qv \<A>) q"
  unfolding cca_ctxt_reduction_def
  by (rule interaction_bounded_by_many_one_reduction
      [OF bounded_cca_ctxts_reduction[where Q = id, simplified, OF assms]])

lemma lossless_cca_ctxt:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "0 < qv"
  shows "lossless_gpv \<I>_full (cca_ctxt_reduction sel qv \<A>)"
  unfolding cca_ctxt_reduction_def
  by (rule lossless_many_one_reduction
      [OF lossless_gpv_full_plus[OF lossless_cca_ctxts[OF assms(1)]] assms(2)])

text \<open>A fourth reduction is for a second form of the game with several attempts. In this form, the
  oracle answers each forgery attempt with a verdict, which is a truth value. The reduction runs
  an adversary of this form in the game without answers. It forwards every query and answers every
  forgery attempt with the verdict @{text False}. Two lemmas bound its queries and show that it
  terminates.\<close>

definition verdict_callee :: "unit \<Rightarrow> 'q + 'd \<Rightarrow>
    (('c option + bool) \<times> unit, 'q + 'd, 'c option + unit) gpv" where
  "verdict_callee = (\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> Pause (Inl x) (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
   | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr False, ())))"

definition verdict_reduction :: "(unit, 'q + 'd, 'c option + bool) gpv \<Rightarrow>
    (unit, 'q + 'd, 'c option + unit) gpv" where
  "verdict_reduction \<A> = do { _ \<leftarrow> inline verdict_callee \<A> (); Done () }"

lemma bounded_verdict_reduction:
  assumes "interaction_bounded_by (Q \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Q \<circ> isl) (verdict_reduction \<A>) q"
proof -
  have inl: "interaction_bounded_by (Q \<circ> isl) (inline verdict_callee \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: verdict_callee_def split: sum.split)
  show ?thesis
    using bounded_bind_Done[OF inl] by (simp add: verdict_reduction_def)
qed

lemma lossless_verdict:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (verdict_reduction \<A>)"
proof -
  have inl: "lossless_gpv \<I>_full (inline verdict_callee \<A> ())"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = \<I>_full, OF assms])
      (auto simp add: verdict_callee_def split: sum.split)
  show ?thesis
    unfolding verdict_reduction_def
    by (intro lossless_gpv_full_plus gen_lossless_bind_gpvI[OF inl]) simp
qed

subsubsection \<open>Games of the Composition\<close>

text \<open>The proofs use one definition and two lemmas as tools. The oracle @{text inline_oracle} runs
  the callee of a reduction with an oracle, and its state is the pair of the two states. The first
  lemma moves a reduction from the adversary into the oracle. The second lemma is for two oracles
  whose states are related after each step. Then two functions that agree on related states give the
  same distribution.\<close>

definition inline_oracle :: "('s \<Rightarrow> 'x \<Rightarrow> ('y \<times> 's) spmf) \<Rightarrow>
    ('t \<Rightarrow> 'q \<Rightarrow> ('r \<times> 't, 'x, 'y) gpv) \<Rightarrow> 't \<times> 's \<Rightarrow> 'q \<Rightarrow> ('r \<times> 't \<times> 's) spmf" where
  "inline_oracle orc callee = (\<lambda>(t, s) q.
     map_spmf (\<lambda>((r, t'), s'). (r, t', s')) (exec_gpv orc (callee t q) s))"

lemma exec_gpv_inline_oracle:
  "exec_gpv orc (inline callee \<A> t) s =
    map_spmf (\<lambda>(r, t', s'). ((r, t'), s')) (exec_gpv (inline_oracle orc callee) \<A> (t, s))"
  unfolding inline_oracle_def by (rule exec_gpv_inline)

lemma map_exec_gpv_bisim:
  assumes "X s1 s2"
    and "\<And>s1 s2 x. X s1 s2 \<Longrightarrow>
      rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> X s1' s2') (O1 s1 x) (O2 s2 x)"
    and "\<And>a s1 s2. X s1 s2 \<Longrightarrow> f (a, s1) = g (a, s2)"
  shows "map_spmf f (exec_gpv O1 \<A> s1) = map_spmf g (exec_gpv O2 \<A> s2)"
  unfolding spmf_rel_eq[symmetric] spmf_rel_map
  by (rule rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = X, OF assms(1,2)]])
    (auto simp add: assms(3))

text \<open>The locale @{text forgery_attempts} has four parameters:
    \<^item> The distribution @{text keys} gives the key.
    \<^item> The encryption oracle @{text enc} has a state, and @{text init} is its initial state.
    \<^item> The function @{text dec} decrypts an input in a state. It returns @{text None} if the input is
      not a valid forgery in this state.

  The only assumption is that the encryption oracle terminates.

  The oracle @{text verify_oracle} is the oracle of the game with several attempts. It answers
  encryption queries, but it gives no answer to a forgery attempt. A flag in its state records
  whether an attempt was valid, and the game @{text ctxts_game} returns this flag. In the game
  @{text ctxt_game}, the result of the adversary is the only attempt.

  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> instantiates the locale for AEAD modes, and
  \<^latex>\<open>Section~\ref{sec:mac-attempts}\<close> for MACs. \<^latex>\<open>Section~\ref{sec:library-notions}\<close>
  instantiates it for Encrypt-then-MAC through the locale @{text cca_composition} below.\<close>

locale forgery_attempts =
  fixes keys :: "'k spmf"
    and enc :: "'k \<Rightarrow> ('q, 'c option, 's) callee"
    and dec :: "'k \<Rightarrow> 's \<Rightarrow> 'd \<Rightarrow> 'm option"
    and init :: 's
  assumes lossless_enc: "lossless_spmf (enc k s y)"
begin \<comment> \<open>begin-locale \<open>forgery_attempts\<close>\<close>

definition verify_oracle :: "'k \<Rightarrow> ('q + 'd, 'c option + unit, bool \<times> 's) callee" where
  "verify_oracle k = (\<lambda>(w, s) q. case q of
     Inl y \<Rightarrow> map_spmf (\<lambda>(c, s'). (Inl c, (w, s'))) (enc k s y)
   | Inr d \<Rightarrow> return_spmf (Inr (), (w \<or> dec k s d \<noteq> None, s)))"

definition ctxts_game :: "(unit, 'q + 'd, 'c option + unit) gpv \<Rightarrow> bool spmf" where
  "ctxts_game \<A> = do {
     k \<leftarrow> keys;
     (_, (w, _)) \<leftarrow> exec_gpv (verify_oracle k) \<A> (False, init);
     return_spmf w
   }"

definition ctxt_game :: "('d, 'q, 'c option) gpv \<Rightarrow> bool spmf" where
  "ctxt_game \<A> = do {
     k \<leftarrow> keys;
     (d, s) \<leftarrow> exec_gpv (enc k) \<A> init;
     return_spmf (dec k s d \<noteq> None)
   }"

text \<open>Lemma @{thm [source] guessing_many_one.many_single_reduction} of the library reduces
  several guesses to one. Step 2 is the instance of that lemma, with the forgery attempts as the
  guesses.\<close>

lemma ctxts_le_ctxt:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "spmf (ctxts_game \<A>) True
    \<le> qv * spmf (ctxt_game (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ())) True"
proof -
  define start where "start = map_spmf (\<lambda>k. (k, (), init)) keys"
  define eval where "eval = (\<lambda>k (_ :: unit) s d. return_spmf (dec k s d \<noteq> None))"
  interpret guessing_many_one start enc eval .
  have orc: "verify_oracle k = (\<dagger>(enc k) \<oplus>\<^sub>O eval_oracle k ())" for k
    by (intro ext) (auto simp add: verify_oracle_def eval_def
        guessing_many_one.eval_oracle_def extend_state_oracle_def spmf.map_comp o_def split_def
        split: sum.split)
  have multi: "game_multi (\<lambda>_. \<A>) = ctxts_game \<A>"
    unfolding game_multi_def ctxts_game_def orc
    by (simp add: start_def map_spmf_conv_bind_spmf)
  have single: "game_single f = ctxt_game (f ())" for f
    unfolding game_single_def ctxt_game_def
    by (simp add: start_def eval_def map_spmf_conv_bind_spmf)
  have "advantage_multi (\<lambda>_. \<A>) \<le> advantage_single (reduction qv (\<lambda>_. \<A>)) * qv"
    by (rule many_single_reduction) (use assms lossless_enc in \<open>auto simp add: eval_def\<close>)
  thus ?thesis
    by (simp add: advantage_multi_def advantage_single_def multi single mult.commute)
qed

text \<open>The oracle @{text verdict_oracle} answers each forgery attempt with a verdict, which says
  whether the attempt is valid in the present state. It sets the flag as @{text verify_oracle} does,
  and the game @{text verdict_game} returns the flag.

  The two forms of the game are equal for an adversary that terminates (lemma
  @{text verdict_game_eq}). The reason is that the reduction gives a wrong verdict only for a
  valid attempt. Such an attempt sets the flag in both games, and the flag stays set. The proof
  relates the two oracles by the equality of their flags.\<close>

definition verdict_oracle :: "'k \<Rightarrow> ('q + 'd, 'c option + bool, bool \<times> 's) callee" where
  "verdict_oracle k = (\<lambda>(w, s) q. case q of
     Inl y \<Rightarrow> map_spmf (\<lambda>(c, s'). (Inl c, (w, s'))) (enc k s y)
   | Inr d \<Rightarrow> return_spmf (Inr (dec k s d \<noteq> None), (w \<or> dec k s d \<noteq> None, s)))"

definition verdict_game :: "(unit, 'q + 'd, 'c option + bool) gpv \<Rightarrow> bool spmf" where
  "verdict_game \<A> = do {
     k \<leftarrow> keys;
     (_, (w, _)) \<leftarrow> exec_gpv (verdict_oracle k) \<A> (False, init);
     return_spmf w
   }"

lemma inline_verdict_callee:
  "inline_oracle (verify_oracle k) verdict_callee = (\<lambda>(u, w, s) q. case q of
     Inl y \<Rightarrow> map_spmf (\<lambda>(c, s'). (Inl c, (), (w, s'))) (enc k s y)
   | Inr d \<Rightarrow> return_spmf (Inr False, (), (w \<or> dec k s d \<noteq> None, s)))"
  by (auto simp add: fun_eq_iff inline_oracle_def verdict_callee_def verify_oracle_def
      map_spmf_conv_bind_spmf split_def split: sum.split)

lemma verdict_flag_exec:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). fst s1 = fst (snd s2))
    (exec_gpv (verdict_oracle k) \<A> (False, init))
    (exec_gpv (inline_oracle (verify_oracle k) verdict_callee) \<A> ((), False, init))"
proof -
  let ?I = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full"
  let ?O1 = "verdict_oracle k" and ?O2 = "inline_oracle (verify_oracle k) verdict_callee"
  have WT1: "?I \<turnstile>c ?O1 s \<surd>" for s
    by (rule WT_calleeI, cases s)
      (auto simp add: verdict_oracle_def split: sum.split_asm)
  have WT2: "?I \<turnstile>c ?O2 s \<surd>" for s
    by (rule WT_calleeI, cases s)
      (auto simp add: inline_verdict_callee split: sum.split_asm)
  have inv1: "callee_invariant_on ?O1 fst ?I"
    by unfold_locales (use WT1 in \<open>auto simp add: verdict_oracle_def split: sum.split_asm\<close>)
  have inv2: "callee_invariant_on ?O2 (\<lambda>s. fst (snd s)) ?I"
    by unfold_locales (use WT2 in \<open>auto simp add: inline_verdict_callee split: sum.split_asm\<close>)
  show ?thesis
  proof (rule exec_gpv_oracle_bisim_bad_trivial[where X = "\<lambda>s1 s2. s1 = snd s2" and \<I> = ?I,
        OF _ _ _ _ inv1 inv2 _ _ assms WT1 WT2])
    fix s1 :: "bool \<times> 's" and s2 :: "unit \<times> bool \<times> 's" and x
    assume "s1 = snd s2"
    thus "rel_spmf (\<lambda>(a, s1') (c, s2'). fst s1' = fst (snd s2') \<and>
        (\<not> fst (snd s2') \<longrightarrow> a = c \<and> s1' = snd s2')) (?O1 s1 x) (?O2 s2 x)"
      by (cases s2; cases x)
        (auto simp add: verdict_oracle_def inline_verdict_callee spmf_rel_map split_def
          intro!: rel_spmf_reflI)
  qed (auto simp add: verdict_oracle_def inline_verdict_callee lossless_enc split: sum.split)
qed

lemma verdict_game_eq:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "verdict_game \<A> = ctxts_game (verdict_reduction \<A>)"
proof -
  have "map_spmf (\<lambda>p. fst (snd p)) (exec_gpv (verdict_oracle k) \<A> (False, init)) =
      map_spmf (\<lambda>p. fst (snd (snd p)))
        (exec_gpv (inline_oracle (verify_oracle k) verdict_callee) \<A> ((), False, init))" for k
    unfolding spmf_rel_eq[symmetric] spmf_rel_map
    by (rule rel_spmf_mono[OF verdict_flag_exec[OF assms]]) auto
  moreover have "map_spmf (\<lambda>p. fst (snd p))
      (exec_gpv (verify_oracle k) (verdict_reduction \<A>) (False, init)) =
      map_spmf (\<lambda>p. fst (snd (snd p)))
        (exec_gpv (inline_oracle (verify_oracle k) verdict_callee) \<A> ((), False, init))" for k
    unfolding verdict_reduction_def exec_gpv_bind exec_gpv_inline_oracle
    by (simp add: map_spmf_conv_bind_spmf split_def)
  ultimately show ?thesis
    by (simp add: verdict_game_def ctxts_game_def split_def map_spmf_conv_bind_spmf[symmetric])
qed

end \<comment> \<open>end-locale \<open>forgery_attempts\<close>\<close>

text \<open>The locale @{text cca_composition} has four more parameters:
    \<^item> The parameters @{text sel} and @{text fwd} are those of the reductions.
    \<^item> The oracle @{text lr} is the left-or-right oracle of the \<^latex>\<open>\texttt{IND-CPA}\<close> game. It can have
      a smaller state than the encryption oracle.
    \<^item> The function @{text proj} maps the larger state to the smaller one.

  The assumption @{text lr_proj} relates the two oracles. For a forwarded query, the oracle
  @{text lr} gives the answer of the encryption oracle to the selected query. For every other
  query, the encryption oracle answers the selected query with @{text None}, and the projected
  state does not change.

  The \<^latex>\<open>\texttt{IND-CCA}\<close> oracle answers a left-or-right query with the encryption of the selected
  query. It answers a decryption query with @{text dec}. The games @{text cca_game} and
  @{text cpa_game} return whether the guess of the adversary is the hidden bit.\<close>

locale cca_composition = forgery_attempts keys enc dec init
  for keys :: "'k spmf"
    and enc :: "'k \<Rightarrow> ('q, 'c option, 's) callee"
    and dec :: "'k \<Rightarrow> 's \<Rightarrow> 'd \<Rightarrow> 'm option"
    and init :: 's +
  fixes sel :: "bool \<Rightarrow> 'lr \<Rightarrow> 'q option"
    and lr :: "'k \<Rightarrow> bool \<Rightarrow> ('lr, 'c option, 't) callee"
    and fwd :: "'lr \<Rightarrow> bool"
    and proj :: "'s \<Rightarrow> 't"
  assumes lr_proj: "(if fwd x then lr k b (proj s) x else return_spmf (None, proj s)) =
      map_spmf (apsnd proj) (case sel b x of None \<Rightarrow> return_spmf (None, s) | Some y \<Rightarrow> enc k s y)"
begin \<comment> \<open>begin-locale \<open>cca_composition\<close>\<close>

definition sel_enc :: "'k \<Rightarrow> bool \<Rightarrow> ('lr, 'c option, 's) callee" where
  "sel_enc k b s x = (case sel b x of None \<Rightarrow> return_spmf (None, s) | Some y \<Rightarrow> enc k s y)"

definition cca_oracle :: "'k \<Rightarrow> bool \<Rightarrow> ('lr + 'd, 'c option + 'm option, 's) callee" where
  "cca_oracle k b = (\<lambda>s q. case q of
     Inl x \<Rightarrow> map_spmf (apfst Inl) (sel_enc k b s x)
   | Inr d \<Rightarrow> return_spmf (Inr (dec k s d), s))"

definition cca_game :: "(bool, 'lr + 'd, 'c option + 'm option) gpv \<Rightarrow> bool spmf" where
  "cca_game \<A> = do {
     k \<leftarrow> keys;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (cca_oracle k b) \<A> init;
     return_spmf (b' = b)
   }"

definition cpa_game :: "(bool, 'lr, 'c option) gpv \<Rightarrow> bool spmf" where
  "cpa_game \<A> = do {
     k \<leftarrow> keys;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (lr k b) \<A> (proj init);
     return_spmf (b' = b)
   }"

subsubsection \<open>Until a Forgery, Decryption is Useless\<close>

text \<open>The oracle @{text flag_oracle} is the \<^latex>\<open>\texttt{IND-CCA}\<close> oracle with a flag, which records
  whether a decryption query was a valid forgery. The oracle @{text sim_oracle} sets the flag in the
  same way, but it answers every decryption query with @{text None}. The game @{text joint_game}
  returns two truth values: whether the guess is correct, and the flag.\<close>

definition flag_oracle :: "'k \<Rightarrow> bool \<Rightarrow> ('lr + 'd, 'c option + 'm option, 's \<times> bool) callee" where
  "flag_oracle k b = (\<lambda>(s, bad) q. map_spmf (\<lambda>(r, s'). (r, s', bad \<or> (case q of
       Inr d \<Rightarrow> dec k s d \<noteq> None | Inl _ \<Rightarrow> False))) (cca_oracle k b s q))"

definition sim_oracle :: "'k \<Rightarrow> bool \<Rightarrow> ('lr + 'd, 'c option + 'm option, 's \<times> bool) callee" where
  "sim_oracle k b = (\<lambda>(s, bad) q. case q of
     Inl _ \<Rightarrow> map_spmf (\<lambda>(r, s'). (r, s', bad)) (cca_oracle k b s q)
   | Inr d \<Rightarrow> return_spmf (Inr None, s, bad \<or> dec k s d \<noteq> None))"

definition joint_game :: "('k \<Rightarrow> bool \<Rightarrow> ('lr + 'd, 'c option + 'm option, 's \<times> bool) callee) \<Rightarrow>
    (bool, 'lr + 'd, 'c option + 'm option) gpv \<Rightarrow> (bool \<times> bool) spmf" where
  "joint_game orc \<A> = bind_spmf keys (\<lambda>k. bind_spmf coin_spmf (\<lambda>b.
     map_spmf (\<lambda>p. (fst p = b, snd (snd p))) (exec_gpv (orc k b) \<A> (init, False))))"

lemma WT_flag_oracle: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c flag_oracle k b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (flag_oracle k b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    by (cases s; cases q) (auto simp add: flag_oracle_def cca_oracle_def)
qed

lemma WT_sim_oracle: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c sim_oracle k b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (sim_oracle k b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    by (cases s; cases q) (auto simp add: sim_oracle_def cca_oracle_def)
qed

lemma lossless_cca_oracle: "lossless_spmf (cca_oracle k b s q)"
  by (auto simp add: cca_oracle_def sel_enc_def lossless_enc split: sum.split option.split)

text \<open>The oracle with the flag and the simulating oracle set the flag in the same way. Until
  the flag is set, they also give the same result.\<close>

lemma flag_sim_exec:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = snd s2 \<and> (\<not> snd s2 \<longrightarrow> a = c))
      (exec_gpv (flag_oracle k b) \<A> (init, False)) (exec_gpv (sim_oracle k b) \<A> (init, False))"
proof -
  have flag_inv: "callee_invariant_on (flag_oracle k b) snd (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by unfold_locales (use WT_flag_oracle in \<open>auto simp add: flag_oracle_def\<close>)
  have sim_inv: "callee_invariant_on (sim_oracle k b) snd (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by unfold_locales
      (use WT_sim_oracle in \<open>auto simp add: sim_oracle_def split: sum.split_asm\<close>)
  show ?thesis
  proof (rule exec_gpv_oracle_bisim_bad_trivial[where X = "(=)" and \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full",
        OF refl refl _ _ flag_inv sim_inv _ _ assms WT_flag_oracle WT_sim_oracle])
    fix s1 s2 :: "'s \<times> bool" and x
    assume "s1 = s2"
    thus "rel_spmf (\<lambda>(a, s1') (c, s2'). snd s1' = snd s2' \<and> (\<not> snd s2' \<longrightarrow> a = c \<and> s1' = s2'))
      (flag_oracle k b s1 x) (sim_oracle k b s2 x)"
      by (cases s2; cases x)
        (auto simp add: flag_oracle_def sim_oracle_def cca_oracle_def split_def
          intro!: rel_spmf_reflI)
  qed (auto simp add: flag_oracle_def sim_oracle_def lossless_cca_oracle
        split: prod.split sum.split)
qed

lemma flag_sim_rel:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y))
    (joint_game flag_oracle \<A>) (joint_game sim_oracle \<A>)"
  unfolding joint_game_def
  by (intro rel_spmf_bind_reflI)
    (auto simp add: spmf_rel_map intro!: rel_spmf_mono[OF flag_sim_exec[OF assms]])

text \<open>Three lemmas relate the games with the flag to the games of the locale:
    \<^item> The first component of the game with @{text flag_oracle} is the \<^latex>\<open>\texttt{IND-CCA}\<close> game.
    \<^item> The first component of the game with @{text sim_oracle} is the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the
      first reduction.
    \<^item> The second component of the game with @{text sim_oracle} is the game with several attempts of
      the second reduction.\<close>

lemma cca_game_eq_flag: "cca_game \<A> = map_spmf fst (joint_game flag_oracle \<A>)"
proof -
  have "map_spmf (\<lambda>p. fst p = b) (exec_gpv (cca_oracle k b) \<A> init) =
      map_spmf (\<lambda>p. fst p = b) (exec_gpv (flag_oracle k b) \<A> (init, False))" for k b
    by (rule map_exec_gpv_bisim[where X = "\<lambda>s1 s2. s1 = fst s2"])
      (auto simp add: flag_oracle_def split_def spmf_rel_map intro!: rel_spmf_reflI)
  thus ?thesis
    by (simp add: cca_game_def joint_game_def map_bind_spmf o_def spmf.map_comp split_def
        map_spmf_conv_bind_spmf[symmetric])
qed

lemma cpa_game_eq_sim:
  "cpa_game (cca_cpa_reduction fwd \<A>) = map_spmf fst (joint_game sim_oracle \<A>)"
proof -
  have step: "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s1' = proj (fst s2'))
      (inline_oracle (lr k b) (cca_cpa_callee fwd) (u, proj s) x) (sim_oracle k b (s, bad) x)"
    for k b s x bad and u :: unit
  proof (cases x)
    case (Inl y)
    have red: "inline_oracle (lr k b) (cca_cpa_callee fwd) (u, proj s) x = map_spmf
        (\<lambda>(r, t). (Inl r, (), t))
        (if fwd y then lr k b (proj s) y else return_spmf (None, proj s))"
      by (simp add: Inl inline_oracle_def cca_cpa_callee_def map_spmf_conv_bind_spmf split_def)
    show ?thesis
      unfolding red lr_proj sel_enc_def[symmetric]
      by (auto simp add: Inl sim_oracle_def cca_oracle_def spmf_rel_map split_def
          intro!: rel_spmf_reflI)
  next
    case (Inr d)
    then show ?thesis
      by (simp add: inline_oracle_def cca_cpa_callee_def sim_oracle_def)
  qed
  have "map_spmf (\<lambda>p. fst p = b) (exec_gpv (lr k b) (cca_cpa_reduction fwd \<A>) (proj init)) =
      map_spmf (\<lambda>p. fst p = b) (exec_gpv (sim_oracle k b) \<A> (init, False))" for k b
    unfolding cca_cpa_reduction_def exec_gpv_map_gpv_id exec_gpv_inline_oracle spmf.map_comp
    by (rule map_exec_gpv_bisim[where X = "\<lambda>s1 s2. snd s1 = proj (fst s2)"])
      (auto simp add: step)
  thus ?thesis
    by (simp add: cpa_game_def joint_game_def map_bind_spmf o_def spmf.map_comp split_def
        map_spmf_conv_bind_spmf[symmetric])
qed

lemma ctxts_game_eq_sim:
  "ctxts_game (cca_ctxts_reduction sel \<A>) = map_spmf snd (joint_game sim_oracle \<A>)"
proof -
  have step: "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s1' = prod.swap s2')
      (inline_oracle (verify_oracle k) (cca_ctxts_callee sel b) (u, bad, s) x)
      (sim_oracle k b (s, bad) x)" for k b s x bad and u :: unit
    by (cases x)
      (auto simp add: inline_oracle_def cca_ctxts_callee_def verify_oracle_def sim_oracle_def
        cca_oracle_def sel_enc_def spmf_rel_map split_def map_spmf_conv_bind_spmf[symmetric]
        spmf.map_comp o_def split: option.split intro!: rel_spmf_reflI)
  have run: "map_spmf (\<lambda>p. fst (snd (snd p)))
      (exec_gpv (inline_oracle (verify_oracle k) (cca_ctxts_callee sel b)) \<A> ((), False, init)) =
      map_spmf (\<lambda>p. snd (snd p)) (exec_gpv (sim_oracle k b) \<A> (init, False))" for k b
    by (rule map_exec_gpv_bisim[where X = "\<lambda>s1 s2. snd s1 = prod.swap s2"]) (auto simp add: step)
  have "map_spmf (\<lambda>p. fst (snd p))
      (exec_gpv (verify_oracle k) (cca_ctxts_reduction sel \<A>) (False, init)) =
      coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>p. fst (snd (snd p)))
        (exec_gpv (inline_oracle (verify_oracle k) (cca_ctxts_callee sel b)) \<A>
          ((), False, init)))" for k
    unfolding cca_ctxts_reduction_def exec_gpv_bind exec_gpv_lift_spmf exec_gpv_inline_oracle
    by (simp add: map_spmf_conv_bind_spmf split_def)
  thus ?thesis
    by (simp add: ctxts_game_def joint_game_def map_bind_spmf o_def spmf.map_comp split_def
        map_spmf_conv_bind_spmf[symmetric] run)
qed

subsubsection \<open>Composition Theorem of the Locale\<close>

text \<open>Step 1: the \<^latex>\<open>\texttt{IND-CCA}\<close> game and the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the first reduction
  are identical until a decryption query is a valid forgery. The fundamental lemma of game playing
  gives the bound.\<close>

lemma cca_le_cpa_ctxts:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "\<bar>spmf (cca_game \<A>) True - 1 / 2\<bar>
    \<le> \<bar>spmf (cpa_game (cca_cpa_reduction fwd \<A>)) True - 1 / 2\<bar>
      + spmf (ctxts_game (cca_ctxts_reduction sel \<A>)) True"
proof -
  let ?p = "joint_game flag_oracle \<A>" and ?q = "joint_game sim_oracle \<A>"
  note rel = flag_sim_rel[OF assms]
  have "\<bar>measure (measure_spmf ?p) {x. fst x} - measure (measure_spmf ?q) {y. fst y}\<bar>
      \<le> measure (measure_spmf ?p) {x. snd x}"
    by (rule fundamental_lemma[OF rel])
  also have "\<dots> = measure (measure_spmf ?q) {y. snd y}"
    by (rule fundamental_lemma_bad[OF rel])
  finally show ?thesis
    by (simp add: cca_game_eq_flag cpa_game_eq_sim ctxts_game_eq_sim spmf_conv_measure_spmf
        measure_map_spmf vimage_def)
qed

text \<open>The theorem of the locale combines Step 1 and Step 2.\<close>

theorem cca_le_cpa_ctxt:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv" and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "\<bar>spmf (cca_game \<A>) True - 1 / 2\<bar>
    \<le> \<bar>spmf (cpa_game (cca_cpa_reduction fwd \<A>)) True - 1 / 2\<bar>
      + qv * spmf (ctxt_game (cca_ctxt_reduction sel qv \<A>)) True"
  using cca_le_cpa_ctxts[OF assms(2)]
    ctxts_le_ctxt[OF bounded_cca_ctxts_reduction[OF assms(1), where sel = sel]]
  unfolding cca_ctxt_reduction_def by linarith

end \<comment> \<open>end-locale \<open>cca_composition\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CCA_Composition\<close>\<close>
