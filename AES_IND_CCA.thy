subsection \<open>IND-CPA and INT-CTXT imply IND-CCA\<close>

text \<open>\<^latex>\<open>\label{sec:ind-cca}\<close>This subsection states the composition theorem of
  \<^citet>\<open>\<open>Theorem 3.1\<close> in BN00\<close> for the nonce-based AEAD notions of
  \<^latex>\<open>Section~\ref{sec:aead-notions}\<close>. The theorem says that a mode that is
  \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> is \<^latex>\<open>\texttt{IND-CCA}\<close>.

  In the \<^latex>\<open>\texttt{IND-CCA}\<close> game, the adversary has the left-or-right oracle of the
  \<^latex>\<open>\texttt{IND-CPA}\<close> game and, in addition, a decryption oracle. The decryption oracle
  refuses two kinds of query. The first kind is a ciphertext that the left-or-right oracle
  returned for the same nonce and associated data. The second kind is a query that the predicate
  @{text W} does not admit. The predicate @{text W} also restricts the forgery in the
  \<^latex>\<open>\texttt{INT-CTXT}\<close> game.

  The proof idea is that \<^latex>\<open>\texttt{INT-CTXT}\<close> makes the decryption oracle useless. As long as
  no decryption query is a valid forgery, the oracle answers @{text None}. An oracle that always
  answers @{text None} can be simulated without the key. Therefore the
  \<^latex>\<open>\texttt{IND-CCA}\<close> game and the game with the simulated oracle differ only if some
  decryption query is a valid forgery. This is the event of a game with several forgery attempts.

  A reduction guesses the first successful query. Therefore the game with several attempts
  reduces to the game with one attempt. The cost is the factor @{text "q\<^sub>v"}, which bounds the
  number of decryption queries.\<close>

theory AES_IND_CCA
  imports AES_CCM_Security Game_Based_Crypto.Guessing_Many_One
begin \<comment> \<open>begin-theory \<open>AES_IND_CCA\<close>\<close>

type_synonym ('n, 'm) aead_cca_adversary =
  "(bool, 'n \<times> 'm \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + 'm option) gpv"
type_synonym ('n, 'm) aead_multi_forger =
  "(unit, 'n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + unit) gpv"

subsubsection \<open>IND-CCA Game\<close>

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

definition aead_cca_oracle :: "(block, 'n, 'x list) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> bool \<Rightarrow>
    ('n \<times> 'x list \<times> 'x list \<times> 'x list + 'n \<times> 'x list \<times> 'x list, 'x list option + 'x list option,
      'n set \<times> ('n \<times> 'x list \<times> 'x list) set) callee" where
  "aead_cca_oracle M V W k b = (\<lambda>(U, L) q. case q of
     Inl (n, a, m0, m1) \<Rightarrow>
       if n \<notin> U \<and> length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
         let c = aead_encrypt M (cipher k) n a (if b then m0 else m1)
         in return_spmf (Inl (Some c), (insert n U, insert (n, a, c) L))
       else return_spmf (Inl None, (U, L))
   | Inr (n, a, c) \<Rightarrow>
       if W n a c \<and> (n, a, c) \<notin> L then
         return_spmf (Inr (aead_decrypt M (cipher k) (inv_cipher k) n a c), (U, L))
       else return_spmf (Inr None, (U, L)))"

definition aead_ind_cca_game :: "(block, 'n, 'x list) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> bool spmf" where
  "aead_ind_cca_game M V W \<A> = do {
     k \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (aead_cca_oracle M V W k b) \<A> ({}, {});
     return_spmf (b' = b)
   }"

definition aead_ind_cca_advantage :: "(block, 'n, 'x list) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> real" where
  "aead_ind_cca_advantage M V W \<A> = \<bar>spmf (aead_ind_cca_game M V W \<A>) True - 1 / 2\<bar>"

subsubsection \<open>INT-CTXT with Several Forgery Attempts\<close>

text \<open>The adversary has the encryption oracle of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game and a second
  oracle. The adversary submits forgery attempts to the second oracle. The adversary receives no
  answer from the second oracle. The adversary wins if at least one attempt is a valid forgery at
  the time of the query.

  An informal argument shows that the missing answers are no restriction. Assume that the second
  oracle answers as the decryption oracle of the \<^latex>\<open>\texttt{IND-CCA}\<close> game. Then every answer
  before the first valid forgery is @{text None}, and the adversary can compute it without the
  oracle. After the first valid forgery, the adversary has won. This document does not prove
  this equivalence (\<^latex>\<open>Section~\ref{sec:conclusion}\<close>). The proof of @{text aead_ind_cca}
  does not use it.\<close>

definition aead_verify_oracle :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> ('n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + unit,
      bool \<times> 'n set \<times> ('n \<times> 'm \<times> 'm) set) callee" where
  "aead_verify_oracle M V W k = (\<lambda>(w, s) q. case q of
     Inl x \<Rightarrow> map_spmf (\<lambda>(c, s'). (Inl c, (w, s'))) (aead_enc_oracle M V k s x)
   | Inr (n, a, c) \<Rightarrow>
       return_spmf (Inr (), (w \<or> (W n a c \<and> (n, a, c) \<notin> snd s \<and>
         aead_decrypt M (cipher k) (inv_cipher k) n a c \<noteq> None), s)))"

definition aead_int_ctxts_game :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_multi_forger \<Rightarrow> bool spmf" where
  "aead_int_ctxts_game M V W \<A> = do {
     k \<leftarrow> key_gen;
     (_, (w, _)) \<leftarrow> exec_gpv (aead_verify_oracle M V W k) \<A> (False, ({}, {}));
     return_spmf w
   }"

definition aead_int_ctxts_advantage :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_multi_forger \<Rightarrow> real" where
  "aead_int_ctxts_advantage M V W \<A> = spmf (aead_int_ctxts_game M V W \<A>) True"

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

subsubsection \<open>Reductions\<close>

text \<open>The first reduction plays the \<^latex>\<open>\texttt{IND-CPA}\<close> game. It forwards the left-or-right
  queries and answers every decryption query with @{text None}. The second reduction chooses the
  hidden bit itself. It answers the left-or-right queries with its encryption oracle and submits
  every decryption query as a forgery.

  The third reduction is the second reduction followed by the generic reduction of
  \<^citet>\<open>LSB17\<close> from several forgery attempts to one. The library calls a forgery attempt a
  guess. The generic reduction chooses an index below @{text "q\<^sub>v"} uniformly at random. It runs
  the adversary up to the forgery attempt with this index. Then it stops the adversary and
  returns this attempt as its forgery.

  The two callees below answer one query of the adversary in the first and in the second
  reduction.\<close>

definition aead_cca_cpa_callee :: "unit \<Rightarrow> 'n \<times> 'm \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm \<Rightarrow>
    (('m option + 'm option) \<times> unit, 'n \<times> 'm \<times> 'm \<times> 'm, 'm option) gpv" where
  "aead_cca_cpa_callee = (\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> Pause x (\<lambda>c. Done (Inl c, ()))
   | Inr _ \<Rightarrow> Done (Inr None, ()))"

definition aead_cca_ctxts_callee :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> unit \<Rightarrow>
    'n \<times> 'x list \<times> 'x list \<times> 'x list + 'n \<times> 'x list \<times> 'x list \<Rightarrow>
    (('x list option + 'x list option) \<times> unit,
      'n \<times> 'x list \<times> 'x list + 'n \<times> 'x list \<times> 'x list, 'x list option + unit) gpv" where
  "aead_cca_ctxts_callee V b = (\<lambda>(_ :: unit) q. case q of
     Inl (n, a, m0, m1) \<Rightarrow>
       if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
         Pause (Inl (n, a, if b then m0 else m1))
           (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
       else Done (Inl None, ())
   | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ())))"

definition aead_cca_cpa_reduction ::
    "('n, 'm) aead_cca_adversary \<Rightarrow> ('n, 'm) aead_cpa_adversary" where
  "aead_cca_cpa_reduction \<A> = map_gpv fst id (inline aead_cca_cpa_callee \<A> ())"

definition aead_cca_ctxts_reduction :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> ('n, 'x list) aead_multi_forger" where
  "aead_cca_ctxts_reduction V \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     _ \<leftarrow> inline (aead_cca_ctxts_callee V b) \<A> ();
     Done ()
   }"

definition aead_cca_ctxt_reduction :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> ('n, 'x list) aead_forger" where
  "aead_cca_ctxt_reduction V q \<A> =
     guessing_many_one.reduction q (\<lambda>_ :: unit. aead_cca_ctxts_reduction V \<A>) ()"

text \<open>The reduction from several attempts to one runs the adversary in a form that can stop.
  Each answer is optional, and the answer @{text None} stops the adversary. The following
  interface describes these answers. It admits @{text None} and every answer that the original
  interface admits.\<close>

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

subsubsection \<open>Composition Theorem\<close>

text \<open>The proof has two steps. Step 1 bounds the \<^latex>\<open>\texttt{IND-CCA}\<close> advantage by the sum of
  two values (lemma @{text aead_ind_cca_le_cpa_ctxts}). The first value is the
  \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of the first reduction. The second value is the
  \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of the second reduction with several attempts. Step 2 reduces
  several attempts to one with the factor @{text "q\<^sub>v"} (lemma @{text aead_int_ctxts_le_ctxt}).
  The theorem @{text aead_ind_cca} combines the two steps.\<close>

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The following definitions and lemmas serve Step 1. A flag extends the state of the oracle.
  The flag records whether some decryption query is a valid forgery. The oracle with the flag
  answers as the oracle of the \<^latex>\<open>\texttt{IND-CCA}\<close> game. The simulating oracle answers every
  decryption query with @{text None} and updates the flag in the same way.

  The game @{text aead_cca_joint_game} runs the adversary with one of these two oracles. It
  returns two values. The first value says whether the guess of the adversary is correct. The
  second value is the flag.

  The two oracles are identical until the flag is set. Therefore the fundamental lemma of game
  playing applies. For the guess, the game with the simulating oracle is the
  \<^latex>\<open>\texttt{IND-CPA}\<close> game of the first reduction. For the flag, it is the
  \<^latex>\<open>\texttt{INT-CTXT}\<close> game with several attempts of the second reduction.\<close>

type_synonym ('n, 'x) aead_cca_state = "('n set \<times> ('n \<times> 'x list \<times> 'x list) set) \<times> bool"

definition aead_cca_flag_oracle :: "(block, 'n, 'x list) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> bool \<Rightarrow>
    ('n \<times> 'x list \<times> 'x list \<times> 'x list + 'n \<times> 'x list \<times> 'x list, 'x list option + 'x list option,
      ('n set \<times> ('n \<times> 'x list \<times> 'x list) set) \<times> bool) callee" where
  "aead_cca_flag_oracle M V W k b = (\<lambda>(s, bad) q.
     map_spmf (\<lambda>(r, s'). (r, s', bad \<or> (case q of Inr (n, a, c) \<Rightarrow>
         W n a c \<and> (n, a, c) \<notin> snd s \<and> aead_decrypt M (cipher k) (inv_cipher k) n a c \<noteq> None
       | Inl _ \<Rightarrow> False))) (aead_cca_oracle M V W k b s q))"

definition aead_cca_sim_oracle :: "(block, 'n, 'x list) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> bool \<Rightarrow>
    ('n \<times> 'x list \<times> 'x list \<times> 'x list + 'n \<times> 'x list \<times> 'x list, 'x list option + 'x list option,
      ('n set \<times> ('n \<times> 'x list \<times> 'x list) set) \<times> bool) callee" where
  "aead_cca_sim_oracle M V W k b = (\<lambda>(s, bad) q. case q of
     Inl _ \<Rightarrow> map_spmf (\<lambda>(r, s'). (r, s', bad)) (aead_cca_oracle M V W k b s q)
   | Inr (n, a, c) \<Rightarrow> return_spmf (Inr None, s, bad \<or>
       (W n a c \<and> (n, a, c) \<notin> snd s \<and> aead_decrypt M (cipher k) (inv_cipher k) n a c \<noteq> None)))"

definition aead_cca_joint_game ::
    "('key \<Rightarrow> bool \<Rightarrow> ('n \<times> 'x list \<times> 'x list \<times> 'x list + 'n \<times> 'x list \<times> 'x list,
      'x list option + 'x list option, ('n, 'x) aead_cca_state) callee) \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> (bool \<times> bool) spmf" where
  "aead_cca_joint_game orc \<A> =
     bind_spmf key_gen (\<lambda>k. bind_spmf coin_spmf (\<lambda>b.
       map_spmf (\<lambda>p. (fst p = b, snd (snd p))) (exec_gpv (orc k b) \<A> (({}, {}), False))))"

text \<open>The next three lemmas state that each oracle gives only answers that the interface
  @{text "\<I>_full \<oplus>\<^sub>\<I> \<I>_full"} admits.\<close>

lemma WT_aead_cca_oracle: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c aead_cca_oracle M V W k b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (aead_cca_oracle M V W k b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    by (cases s; cases q) (auto simp add: aead_cca_oracle_def Let_def split: if_split_asm)
qed

lemma WT_aead_cca_flag_oracle:
  "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c aead_cca_flag_oracle M V W k b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (aead_cca_flag_oracle M V W k b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    using WT_calleeD[OF WT_aead_cca_oracle[of M V W k b "fst s"], of _ _ q]
    by (cases s; cases q) (auto simp add: aead_cca_flag_oracle_def)
qed

lemma WT_aead_cca_sim_oracle:
  "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c aead_cca_sim_oracle M V W k b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (aead_cca_sim_oracle M V W k b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    using WT_calleeD[OF WT_aead_cca_oracle[of M V W k b "fst s"], of _ _ q]
    by (cases s; cases q) (auto simp add: aead_cca_sim_oracle_def)
qed

text \<open>The oracle with the flag and the simulating oracle set the flag in the same way. Until
  the flag is set, they also give the same result.\<close>

lemma aead_cca_flag_sim_exec:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = snd s2 \<and> (\<not> snd s2 \<longrightarrow> a = c))
      (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (({}, {}), False))
      (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))"
proof -
  have flag_inv: "callee_invariant_on (aead_cca_flag_oracle M V W k b) snd (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales)
      (use WT_aead_cca_flag_oracle[of M V W k b] in
        \<open>auto simp add: aead_cca_flag_oracle_def split: sum.split_asm prod.split_asm\<close>)
  have sim_inv: "callee_invariant_on (aead_cca_sim_oracle M V W k b) snd (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales)
      (use WT_aead_cca_sim_oracle[of M V W k b] in
        \<open>auto simp add: aead_cca_sim_oracle_def split: sum.split_asm prod.split_asm\<close>)
  show ?thesis
  proof (rule exec_gpv_oracle_bisim_bad_trivial[where X = "(=)" and \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full",
        OF refl refl _ _ flag_inv sim_inv _ _ assms WT_aead_cca_flag_oracle
        WT_aead_cca_sim_oracle])
    fix s1 s2 :: "('a, 'b) aead_cca_state" and x
    assume "s1 = s2"
    thus "rel_spmf (\<lambda>(a, s1') (c, s2'). snd s1' = snd s2' \<and> (\<not> snd s2' \<longrightarrow> a = c \<and> s1' = s2'))
      (aead_cca_flag_oracle M V W k b s1 x) (aead_cca_sim_oracle M V W k b s2 x)"
      by (cases s2; cases x)
        (auto simp add: aead_cca_flag_oracle_def aead_cca_sim_oracle_def aead_cca_oracle_def
          Let_def split_def intro!: rel_spmf_reflI)
  qed (auto simp add: aead_cca_flag_oracle_def aead_cca_sim_oracle_def aead_cca_oracle_def Let_def
        split: prod.split sum.split)
qed

lemma aead_cca_flag_sim_rel:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(w1, bad1) (w2, bad2). bad1 = bad2 \<and> (\<not> bad2 \<longrightarrow> w1 = w2))
    (aead_cca_joint_game (aead_cca_flag_oracle M V W) \<A>)
    (aead_cca_joint_game (aead_cca_sim_oracle M V W) \<A>)"
  unfolding aead_cca_joint_game_def
proof (intro rel_spmf_bind_reflI)
  fix k b
  show "rel_spmf (\<lambda>(w1, bad1) (w2, bad2). bad1 = bad2 \<and> (\<not> bad2 \<longrightarrow> w1 = w2))
      (map_spmf (\<lambda>p. (fst p = b, snd (snd p))) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (({},
          {}), False)))
      (map_spmf (\<lambda>p. (fst p = b, snd (snd p))) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({},
          {}), False)))"
    using aead_cca_flag_sim_exec[OF assms, of M V W k b]
    by (simp add: spmf_rel_map) (erule rel_spmf_mono; auto simp add: split_def)
qed

text \<open>Without the flag, the oracle with the flag is the oracle of the
  \<^latex>\<open>\texttt{IND-CCA}\<close> game. Therefore the first value of the joint game with this oracle is
  the result of the \<^latex>\<open>\texttt{IND-CCA}\<close> game.\<close>

lemma aead_cca_flag_exec_proj:
  "map_spmf (apsnd fst) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (s, bad))
    = exec_gpv (aead_cca_oracle M V W k b) \<A> s"
proof -
  have "rel_spmf (\<lambda>(a, s1) (c, s2). a = c \<and> s2 = fst s1)
      (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (s, bad)) (exec_gpv (aead_cca_oracle M V W k b)
          \<A> s)"
    by (rule exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. s2 = fst s1"])
      (auto simp add: aead_cca_flag_oracle_def split_def spmf_rel_map intro!: rel_spmf_reflI)
  hence "rel_spmf (=) (map_spmf (apsnd fst) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (s, bad)))
      (exec_gpv (aead_cca_oracle M V W k b) \<A> s)"
    by (simp add: spmf_rel_map split_def) (erule rel_spmf_mono; auto)
  thus ?thesis by (simp add: spmf_rel_eq)
qed

lemma aead_ind_cca_game_eq_flag:
  "aead_ind_cca_game M V W \<A> = map_spmf fst (aead_cca_joint_game (aead_cca_flag_oracle M V
      W) \<A>)"
proof -
  have "\<And>k b. exec_gpv (aead_cca_oracle M V W k b) \<A> ({}, {})
    = map_spmf (apsnd fst) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (({}, {}), False))"
    by (rule aead_cca_flag_exec_proj[symmetric])
  thus ?thesis
    by (simp add: aead_ind_cca_game_def aead_cca_joint_game_def map_spmf_conv_bind_spmf
        bind_map_spmf o_def split_def)
qed

text \<open>The next three lemmas are for the guess. The first value of the joint game with the
  simulating oracle is the result of the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the first
  reduction.\<close>

lemma aead_cca_sim_oracle_cpa:
  "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s2' = fst (fst s1'))
    (aead_cca_sim_oracle M V W k b ((U, L), bad) x)
    (map_spmf (\<lambda>p. (fst (fst p), (), snd p))
      (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_callee () x) U))"
  by (cases x)
    (auto simp add: aead_cca_sim_oracle_def aead_cca_oracle_def aead_lr_oracle_def
      aead_cca_cpa_callee_def Let_def split_def map_spmf_conv_bind_spmf split: if_split
      intro!: rel_spmf_reflI)

lemma aead_cca_sim_exec_cpa:
  "rel_spmf (\<lambda>(a, s1) (c, s2). a = c)
    (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))
    (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_reduction \<A>) {})"
proof -
  let ?O2 = "\<lambda>p y. map_spmf (\<lambda>p. (fst (fst p), (), snd p))
    (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_callee () y) (snd p))"
  have "rel_spmf (\<lambda>(a, s1) (c, s2). a = c)
    (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False)) (exec_gpv ?O2 \<A> ((), {}))"
    by (rule spmf_rel_mono_strong[OF exec_gpv_oracle_bisim'
          [where X = "\<lambda>s1 s2. snd s2 = fst (fst s1)"]])
      (auto simp add: aead_cca_sim_oracle_cpa)
  thus ?thesis
    unfolding aead_cca_cpa_reduction_def
    by (simp add: exec_gpv_map_gpv_id exec_gpv_inline spmf_rel_map split_def)
qed

lemma aead_cca_joint_sim_eq_cpa:
  "map_spmf fst (aead_cca_joint_game (aead_cca_sim_oracle M V W) \<A>)
    = aead_ind_cpa_game M V (aead_cca_cpa_reduction \<A>)"
proof -
  have "\<And>k b. map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}),
      False))
    = map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_reduction \<A>) {})"
  proof -
    fix k b
    have "rel_spmf (=) (map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({},
        {}), False)))
      (map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_reduction \<A>) {}))"
      using aead_cca_sim_exec_cpa[of M V W k b \<A>]
      by (simp add: spmf_rel_map) (erule rel_spmf_mono; auto simp add: split_def)
    thus "map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))
      = map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_reduction \<A>) {})"
      by (simp add: spmf_rel_eq)
  qed
  thus ?thesis
    by (simp add: aead_ind_cpa_game_def aead_cca_joint_game_def map_spmf_conv_bind_spmf
        bind_map_spmf o_def split_def)
qed

text \<open>The next three lemmas are for the flag. The second value of the joint game with the
  simulating oracle is the result of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game with several
  attempts of the second reduction.\<close>

lemma aead_cca_sim_oracle_ctxts:
  "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s1' = fst (snd s2') \<and> fst s1' = snd (snd s2'))
    (aead_cca_sim_oracle M V W k b ((U, L), bad) x)
    (map_spmf (\<lambda>((x, s'), s). (x, (), s))
      (exec_gpv (aead_verify_oracle M V W k) (aead_cca_ctxts_callee V b () x) (bad, U, L)))"
  by (cases x)
    (auto simp add: aead_cca_sim_oracle_def aead_cca_oracle_def aead_verify_oracle_def
      aead_enc_oracle_def aead_cca_ctxts_callee_def Let_def split_def map_spmf_conv_bind_spmf
      split: if_split intro!: rel_spmf_reflI)

lemma aead_cca_sim_exec_ctxts:
  "map_spmf (\<lambda>p. snd (snd p)) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))
    = map_spmf (\<lambda>(x, s', s). fst s) (exec_gpv (\<lambda>(s', s) y.
        map_spmf (\<lambda>((x, s'), s). (x, s', s))
          (exec_gpv (aead_verify_oracle M V W k) (aead_cca_ctxts_callee V b s' y) s))
      \<A> ((), False, {}, {}))"
proof -
  let ?O2 = "\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
    (exec_gpv (aead_verify_oracle M V W k) (aead_cca_ctxts_callee V b s' y) s)"
  have rel: "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = fst (snd s2))
    (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False)) (exec_gpv ?O2 \<A> ((), False, {},
        {}))"
    by (rule spmf_rel_mono_strong[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. snd s1 = fst (snd s2)
          \<and> fst s1 = snd (snd s2)"]])
      (auto simp add: aead_cca_sim_oracle_ctxts[where bad = True] aead_cca_sim_oracle_ctxts[where
          bad = False])
  have "rel_spmf (=) (map_spmf (\<lambda>p. snd (snd p)) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({},
      {}), False)))
    (map_spmf (\<lambda>(x, s', s). fst s) (exec_gpv ?O2 \<A> ((), False, {}, {})))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF rel]) (auto simp add: split_def)
  thus ?thesis by (simp add: spmf_rel_eq)
qed

lemma aead_cca_joint_sim_eq_ctxts:
  "map_spmf snd (aead_cca_joint_game (aead_cca_sim_oracle M V W) \<A>)
    = aead_int_ctxts_game M V W (aead_cca_ctxts_reduction V \<A>)"
  unfolding aead_cca_joint_game_def aead_int_ctxts_game_def aead_cca_ctxts_reduction_def
  by (simp add: exec_gpv_bind exec_gpv_inline map_spmf_conv_bind_spmf bind_map_spmf o_def)
    (intro bind_spmf_cong[OF refl] ballI,
      use aead_cca_sim_exec_ctxts[of M V W _ _ \<A>] in
        \<open>simp add: map_spmf_conv_bind_spmf split_def o_def\<close>)

text \<open>The next lemma is Step 1. The \<^latex>\<open>\texttt{IND-CCA}\<close> game and the
  \<^latex>\<open>\texttt{IND-CPA}\<close> game of the first reduction are identical until a decryption query is a
  valid forgery. The fundamental lemma of game playing gives the bound.\<close>

lemma aead_ind_cca_le_cpa_ctxts:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_ind_cca_advantage M V W \<A>
    \<le> aead_ind_cpa_advantage M V (aead_cca_cpa_reduction \<A>)
      + aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)"
proof -
  let ?p = "aead_cca_joint_game (aead_cca_flag_oracle M V W) \<A>"
  let ?q = "aead_cca_joint_game (aead_cca_sim_oracle M V W) \<A>"
  have rel: "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y)) ?p ?q"
    by (rule rel_spmf_mono[OF aead_cca_flag_sim_rel[OF assms]]) auto
  have bad_eq: "map_spmf snd ?p = map_spmf snd ?q"
  proof -
    have "rel_spmf (=) (map_spmf snd ?p) (map_spmf snd ?q)"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF rel]) auto
    thus ?thesis by (simp add: spmf_rel_eq)
  qed
  have fl: "\<bar>measure (measure_spmf ?p) {x. fst x} - measure (measure_spmf ?q) {y. fst y}\<bar>
      \<le> measure (measure_spmf ?p) {x. snd x}"
    by (rule fundamental_lemma[where ?bad2.0 = snd]) (use rel in auto)
  have cca: "spmf (aead_ind_cca_game M V W \<A>) True = measure (measure_spmf ?p) {x. fst x}"
    by (simp add: aead_ind_cca_game_eq_flag spmf_conv_measure_spmf measure_map_spmf
        vimage_def)
  have cpa: "spmf (aead_ind_cpa_game M V (aead_cca_cpa_reduction \<A>)) True
      = measure (measure_spmf ?q) {y. fst y}"
  proof -
    have "spmf (aead_ind_cpa_game M V (aead_cca_cpa_reduction \<A>)) True = spmf (map_spmf fst ?q)
        True"
      by (simp add: aead_cca_joint_sim_eq_cpa)
    also have "\<dots> = measure (measure_spmf ?q) {y. fst y}"
      by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
    finally show ?thesis .
  qed
  have bad: "aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)
      = measure (measure_spmf ?p) {x. snd x}"
  proof -
    have "aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>) = spmf (map_spmf snd ?q)
        True"
      by (simp add: aead_int_ctxts_advantage_def aead_cca_joint_sim_eq_ctxts)
    also have "\<dots> = spmf (map_spmf snd ?p) True" by (simp add: bad_eq)
    also have "\<dots> = measure (measure_spmf ?p) {x. snd x}"
      by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
    finally show ?thesis .
  qed
  show ?thesis
    using fl cca cpa bad
    by (simp add: aead_ind_cca_advantage_def aead_ind_cpa_advantage_def)
qed

text \<open>The instance of @{thm [source] guessing_many_one.many_single_reduction} uses the state of the
  encryption oracle of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game. The oracle of the game with several
  forgery attempts is the sum of two parts. The first part is the encryption oracle. The second
  part is the evaluation of a forgery. The flag accumulates the result of this evaluation.\<close>

definition aead_forgery_eval :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> unit \<Rightarrow>
    'n set \<times> ('n \<times> 'm \<times> 'm) set \<Rightarrow> 'n \<times> 'm \<times> 'm \<Rightarrow> bool spmf" where
  "aead_forgery_eval M W k = (\<lambda>_ (U, L) (n, a, c).
     return_spmf (W n a c \<and> (n, a, c) \<notin> L \<and> aead_decrypt M (cipher k) (inv_cipher k) n a c \<noteq> None))"

lemma aead_verify_oracle_eq_plus:
  "aead_verify_oracle M V W k = (\<dagger>(aead_enc_oracle M V k) \<oplus>\<^sub>O
     guessing_many_one.eval_oracle (aead_forgery_eval M W) k ())"
  by (intro ext)
    (auto simp add: aead_verify_oracle_def guessing_many_one.eval_oracle_def
      aead_forgery_eval_def extend_state_oracle_def plus_oracle_def map_spmf_conv_bind_spmf
      split: sum.split prod.split intro!: bind_spmf_cong)

text \<open>Lemma @{thm [source] guessing_many_one.many_single_reduction} of the library reduces
  several guesses to one. The next lemma is Step 2. It is the instance of that lemma, with the
  forgery attempts as the guesses.\<close>

lemma aead_int_ctxts_le_ctxt:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "aead_int_ctxts_advantage M V W \<A>
    \<le> qv * aead_int_ctxt_advantage M V W (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ())"
proof -
  define init :: "('key \<times> unit \<times> 'a set \<times> ('a \<times> 'b \<times> 'b) set) spmf"
    where "init = map_spmf (\<lambda>k. (k, (), ({}, {}))) key_gen"
  interpret guessing_many_one init "aead_enc_oracle M V" "aead_forgery_eval M W" .
  have multi: "game_multi (\<lambda>_. \<A>) = aead_int_ctxts_game M V W \<A>"
    unfolding game_multi_def
    by (simp add: init_def aead_int_ctxts_game_def map_spmf_conv_bind_spmf
        aead_verify_oracle_eq_plus split_def)
  have single: "game_single f = aead_int_ctxt_game M V W (f ())" for f
    unfolding game_single_def
    by (simp add: init_def aead_int_ctxt_game_def map_spmf_conv_bind_spmf
        aead_forgery_eval_def split_def)
  have lossless_enc: "lossless_spmf (aead_enc_oracle M V k s x)" for k s x
    by (cases s, cases x) (simp add: aead_enc_oracle_def Let_def)
  have lossless_eval: "lossless_spmf (aead_forgery_eval M W k c s g)" for k c s g
    by (cases s, cases g) (simp add: aead_forgery_eval_def)
  have "advantage_multi (\<lambda>_. \<A>) \<le> advantage_single (reduction qv (\<lambda>_. \<A>)) * qv"
    by (rule many_single_reduction) (use assms lossless_enc lossless_eval in auto)
  thus ?thesis
    by (simp add: advantage_multi_def advantage_single_def multi single
        aead_int_ctxts_advantage_def aead_int_ctxt_advantage_def mult.commute)
qed

text \<open>The next lemma bounds the interaction of the second reduction. It holds for every
  predicate @{text Q} on truth values. The predicate @{text "Q \<circ> isl"} selects the encryption
  queries for @{text "Q = id"} and the decryption queries for @{text "Q = Not"}. Thus a bound on
  the queries of one kind of the adversary is also a bound for the second reduction.

  The proof uses two facts. A bound on a gpv followed by a computation without queries is a
  bound on the composition. Also, @{const inline} multiplies the bound on the adversary with the
  bound on the oracle.\<close>

lemma interaction_bounded_by_cca_ctxts_reduction:
  assumes "interaction_bounded_by (Q \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Q \<circ> isl) (aead_cca_ctxts_reduction V \<A>) q"
  unfolding aead_cca_ctxts_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix b :: bool
  have inl: "interaction_bounded_by (Q \<circ> isl) (inline (aead_cca_ctxts_callee V b) \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: aead_cca_ctxts_callee_def split: sum.split prod.split)
  show "interaction_bounded_by (Q \<circ> isl)
      (inline (aead_cca_ctxts_callee V b) \<A> () \<bind> (\<lambda>_. Done ())) q"
    using bounded_bind_Done[OF inl] by simp
qed

text \<open>Let the adversary make at most @{text "q\<^sub>v"} decryption queries. Then its
  \<^latex>\<open>\texttt{IND-CCA}\<close> advantage is at most the sum of two values. The first value is the
  \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of the first reduction. The second value is @{text "q\<^sub>v"} times
  the \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of the third reduction.

  The \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{IND-CCA}\<close> advantages are distances from one
  half. They are one half of the advantages of \<^citet>\<open>BN00\<close>. Therefore the factor 2 of that
  bound does not appear.

  The adversary must terminate if each answer comes from the oracle that received the query. The
  interface @{text "\<I>_full \<oplus>\<^sub>\<I> \<I>_full"} states this condition.\<close>

theorem aead_ind_cca:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv" and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_ind_cca_advantage M V W \<A>
    \<le> aead_ind_cpa_advantage M V (aead_cca_cpa_reduction \<A>)
      + qv * aead_int_ctxt_advantage M V W (aead_cca_ctxt_reduction V qv \<A>)"
proof -
  have step1: "aead_ind_cca_advantage M V W \<A>
    \<le> aead_ind_cpa_advantage M V (aead_cca_cpa_reduction \<A>)
      + aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)"
    by (rule aead_ind_cca_le_cpa_ctxts[OF assms(2)])
  have step2: "aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)
    \<le> qv * aead_int_ctxt_advantage M V W (aead_cca_ctxt_reduction V qv \<A>)"
    unfolding aead_cca_ctxt_reduction_def
    by (rule aead_int_ctxts_le_ctxt[OF interaction_bounded_by_cca_ctxts_reduction[OF assms(1)]])
  from step1 step2 show ?thesis by linarith
qed


text \<open>The instance for \<^latex>\<open>\texttt{CCM}\<close> needs the next lemmas on the reductions.
  The reduction from several forgery attempts to one makes at most as many queries as the
  adversary makes encryption queries. The reductions terminate for every answer if the adversary
  terminates for the answers that its interface admits. The reduction from several forgery
  attempts to one chooses an index below @{text "q\<^sub>v"}. Therefore its termination also needs
  @{text "0 < q\<^sub>v"}.\<close>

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

lemma interaction_bounded_by_cca_cpa_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (aead_cca_cpa_reduction \<A>) q"
  unfolding aead_cca_cpa_reduction_def
proof -
  have "interaction_any_bounded_by (inline aead_cca_cpa_callee \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: aead_cca_cpa_callee_def split: sum.split prod.split)
  thus "interaction_any_bounded_by (map_gpv fst id (inline aead_cca_cpa_callee \<A> ())) q"
    by (simp add: interaction_bounded_by_map_gpv_id)
qed

lemma lossless_cca_cpa_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (aead_cca_cpa_reduction \<A>)"
  unfolding aead_cca_cpa_reduction_def
proof -
  have "lossless_gpv \<I>_full (inline aead_cca_cpa_callee \<A> ())"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = \<I>_full, OF assms])
      (auto simp add: aead_cca_cpa_callee_def split: sum.split prod.split)
  thus "lossless_gpv \<I>_full (map_gpv fst id (inline aead_cca_cpa_callee \<A> ()))"
    by simp
qed

lemma lossless_cca_ctxts_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (aead_cca_ctxts_reduction V \<A>)"
  unfolding aead_cca_ctxts_reduction_def
proof (rule gen_lossless_bind_gpvI)
  show "lossless_gpv \<I>_full (lift_spmf coin_spmf)" by simp
next
  fix b :: bool
  have inl: "lossless_gpv \<I>_full (inline (aead_cca_ctxts_callee V b) \<A> ())"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = \<I>_full, OF assms])
      (auto simp add: aead_cca_ctxts_callee_def split: sum.split prod.split)
  show "lossless_gpv \<I>_full (inline (aead_cca_ctxts_callee V b) \<A> () \<bind> (\<lambda>_. Done ()))"
    by (rule gen_lossless_bind_gpvI[OF inl]) simp
qed

text \<open>The next two lemmas combine these results for the third reduction.\<close>

lemma interaction_bounded_by_cca_ctxt_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (aead_cca_ctxt_reduction V qv \<A>) q"
  unfolding aead_cca_ctxt_reduction_def
  by (rule interaction_bounded_by_many_one_reduction
      [OF interaction_bounded_by_cca_ctxts_reduction[where Q = id, simplified, OF assms]])

lemma lossless_cca_ctxt_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "0 < qv"
  shows "lossless_gpv \<I>_full (aead_cca_ctxt_reduction V qv \<A>)"
  unfolding aead_cca_ctxt_reduction_def
  by (rule lossless_many_one_reduction
      [OF lossless_gpv_full_plus[OF lossless_cca_ctxts_reduction[OF assms(1)]] assms(2)])

subsubsection \<open>Instance for CCM\<close>

text \<open>The next lemma is a step in the proofs of the two theorems below. An inequality that holds
  for a positive number @{text "q\<^sub>v"} stays true after the multiplication with @{text "q\<^sub>v"}. For
  @{text "q\<^sub>v = 0"}, both sides are 0. Therefore the two theorems do not assume
  @{text "0 < q\<^sub>v"}.\<close>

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

text \<open>For \<^latex>\<open>\texttt{CCM}\<close>, the theorems of \<^latex>\<open>Section~\ref{sec:ccm}\<close> bound the advantages of the
  reductions. Let an adversary terminate and make at most @{text q} encryption queries and at most
  @{text "q\<^sub>v"} forgery attempts or decryption queries. Then the reductions make at most @{text q}
  queries to the encryption oracle. The first theorem below is for \<^latex>\<open>\texttt{INT-CTXT}\<close> with several
  forgery attempts. The second theorem is for \<^latex>\<open>\texttt{IND-CCA}\<close>.

  The bound of the second theorem has two parts. The first part is the bound of theorem
  @{text ccm_ind_cpa} for the first reduction. The second part is @{text "q\<^sub>v"} times the bound of
  theorem @{text ccm_int_ctxt} for the third reduction. Each part contains the advantage of a
  reduction against the cipher as a pseudo-random function. The collision terms come from the
  tree of \<^latex>\<open>Section~\ref{sec:ccm}\<close>. The term @{text "1/2\<^sup>8\<^sup>t"} is the probability of a guessed
  tag.

  The factor @{text "q\<^sub>v"} multiplies the complete bound of @{text ccm_int_ctxt}. Thus it also
  multiplies the collision term and the advantage of the reduction. The bound of
  \<^citet>\<open>\<open>Theorem 1\<close> in Jon02\<close> for several forgery attempts has this factor only on the tag
  term. This document does not give such a direct proof for several attempts.

  The games refuse a decryption query that does not satisfy @{const ccm_forgery_ok}. The
  decryption oracle answers such a query with @{text None}, and the query is no forgery. For
  such a query, the value @{const ccm_cost} for the payload length that the ciphertext implies
  is larger than @{text len}. The predicate makes no other restriction. Therefore the theorems
  say nothing about the answer of the decryption function to a query above this limit.\<close>

theorem ccm_int_ctxts:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_int_ctxts_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> qv * (cipher_prf.advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len) (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ()))
        + ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
proof -
  let ?R = "guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ()"
  have step2: "aead_int_ctxts_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) ?R"
    by (rule aead_int_ctxts_le_ctxt[OF assms(2)])
  show ?thesis
    by (rule order_trans[OF step2 mult_qv_le])
      (use ccm_int_ctxt[OF interaction_bounded_by_many_one_reduction[OF assms(1)]
          lossless_many_one_reduction[OF assms(3)]] in simp)
qed

theorem ccm_ind_cca:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_ind_cca_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> cipher_prf.advantage
          (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) (aead_cca_cpa_reduction \<A>))
      + (q * len)\<^sup>2 / 2 ^ 128
      + qv * (cipher_prf.advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len) (aead_cca_ctxt_reduction (ccm_admissible t len) qv \<A>))
        + ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
proof -
  let ?V = "ccm_admissible t len"
  let ?R3 = "aead_cca_ctxt_reduction ?V qv \<A>"
  have cca: "aead_ind_cca_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) \<A>
    \<le> aead_ind_cpa_advantage (\<C>\<C>\<M> t) ?V (aead_cca_cpa_reduction \<A>)
      + qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) ?R3"
    by (rule aead_ind_cca[OF assms(2,3)])
  have cpa: "aead_ind_cpa_advantage (\<C>\<C>\<M> t) ?V (aead_cca_cpa_reduction \<A>)
    \<le> cipher_prf.advantage
          (aead_cpa_reduction (ccm_encrypt_gpv t) ?V (aead_cca_cpa_reduction \<A>))
      + (real q * real len)\<^sup>2 / 2 ^ 128"
    by (rule ccm_ind_cpa[OF interaction_bounded_by_cca_cpa_reduction[OF assms(1)]
      lossless_cca_cpa_reduction[OF assms(3)]])
  have "qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) ?R3
    \<le> qv * (cipher_prf.advantage (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
      ?V (ccm_forgery_ok t len) ?R3) + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
    by (rule mult_qv_le)
      (use ccm_int_ctxt[OF interaction_bounded_by_cca_ctxt_reduction[OF assms(1)]
          lossless_cca_ctxt_reduction[OF assms(3)]] in simp)
  with cca cpa show ?thesis by simp
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_IND_CCA\<close>\<close>
