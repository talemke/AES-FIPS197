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
  number of decryption queries.

  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close> proves both steps in a locale. This subsection
  instantiates that locale for an AEAD mode.\<close>

theory AES_IND_CCA
  imports AES_CCM_Security AES_CCA_Composition
begin \<comment> \<open>begin-theory \<open>AES_IND_CCA\<close>\<close>

type_synonym ('n, 'm) aead_cca_adversary =
  "(bool, 'n \<times> 'm \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + 'm option) gpv"
type_synonym ('n, 'm) aead_multi_forger =
  "(unit, 'n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + unit) gpv"
type_synonym ('n, 'm) aead_verdict_forger =
  "(unit, 'n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + bool) gpv"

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

  The missing answers are no restriction. In a second form of the game, the second oracle answers
  each attempt with a verdict. Theorem @{text aead_int_ctxts_verdict} below shows that the two
  forms give the same advantage for an adversary that terminates. The proof of
  @{text aead_ind_cca} does not use this theorem. A game whose second oracle returns the plaintext
  of a valid forgery is not formalized.\<close>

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

text \<open>In the second form of the game, the oracle answers each forgery attempt with a verdict.
  The verdict says whether the attempt is a valid forgery at the time of the query. The
  adversary wins as before.\<close>

definition aead_verdict_oracle :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> ('n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + bool,
      bool \<times> 'n set \<times> ('n \<times> 'm \<times> 'm) set) callee" where
  "aead_verdict_oracle M V W k = (\<lambda>(w, s) q. case q of
     Inl x \<Rightarrow> map_spmf (\<lambda>(c, s'). (Inl c, (w, s'))) (aead_enc_oracle M V k s x)
   | Inr (n, a, c) \<Rightarrow>
       (let v = (W n a c \<and> (n, a, c) \<notin> snd s \<and>
              aead_decrypt M (cipher k) (inv_cipher k) n a c \<noteq> None)
        in return_spmf (Inr v, (w \<or> v, s))))"

definition aead_int_ctxts_verdict_game :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_verdict_forger \<Rightarrow> bool spmf" where
  "aead_int_ctxts_verdict_game M V W \<A> = do {
     k \<leftarrow> key_gen;
     (_, (w, _)) \<leftarrow> exec_gpv (aead_verdict_oracle M V W k) \<A> (False, ({}, {}));
     return_spmf w
   }"

definition aead_int_ctxts_verdict_advantage :: "(block, 'n, 'm) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_verdict_forger \<Rightarrow> real" where
  "aead_int_ctxts_verdict_advantage M V W \<A> = spmf (aead_int_ctxts_verdict_game M V W \<A>) True"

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

subsubsection \<open>Composition Theorem\<close>

text \<open>The proof has two steps. Step 1 bounds the \<^latex>\<open>\texttt{IND-CCA}\<close> advantage by the sum of
  two values (lemma @{text cca_le_cpa_ctxts} of the locale). The first value is the
  \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of the first reduction. The second value is the
  \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of the second reduction with several attempts. Step 2 reduces
  several attempts to one with the factor @{text "q\<^sub>v"} (lemma @{text aead_int_ctxts_le_ctxt}).
  The theorem @{text aead_ind_cca} combines the two steps.

  The function @{text aead_sel} is a parameter of the instance. It selects the message of a
  left-or-right query by the hidden bit. It returns @{text None} for a query that the game
  refuses. The four lemmas after it state that the reductions above are the reductions of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close>.\<close>

definition aead_sel :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow>
    'n \<times> 'x list \<times> 'x list \<times> 'x list \<Rightarrow> ('n \<times> 'x list \<times> 'x list) option" where
  "aead_sel V b = (\<lambda>(n, a, m0, m1).
     if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then Some (n, a, if b then m0 else m1)
     else None)"

lemma aead_cca_cpa_callee_eq: "aead_cca_cpa_callee = cca_cpa_callee (\<lambda>_. True)"
  by (auto simp add: fun_eq_iff aead_cca_cpa_callee_def cca_cpa_callee_def split: sum.split)

lemma aead_cca_cpa_reduction_eq: "aead_cca_cpa_reduction = cca_cpa_reduction (\<lambda>_. True)"
  by (intro ext)
    (simp add: aead_cca_cpa_reduction_def cca_cpa_reduction_def aead_cca_cpa_callee_eq)

lemma aead_cca_ctxts_reduction_eq: "aead_cca_ctxts_reduction V = cca_ctxts_reduction (aead_sel V)"
proof -
  have "aead_cca_ctxts_callee V b = cca_ctxts_callee (aead_sel V) b" for b
    by (auto simp add: fun_eq_iff aead_cca_ctxts_callee_def cca_ctxts_callee_def aead_sel_def
        split: sum.split)
  thus ?thesis
    by (intro ext) (simp add: aead_cca_ctxts_reduction_def cca_ctxts_reduction_def)
qed

lemma aead_cca_ctxt_reduction_eq: "aead_cca_ctxt_reduction V = cca_ctxt_reduction (aead_sel V)"
  by (intro ext) (simp add: aead_cca_ctxt_reduction_def cca_ctxt_reduction_def
      aead_cca_ctxts_reduction_eq)

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The function @{text aead_open} is the decryption function of the instance. It returns
  @{text None} for an answer of the encryption oracle and for an input that @{text W} does not
  admit. The first interpretation below is for the games with forgery attempts. The second
  interpretation is for the composition. Its first reduction forwards every query.\<close>

definition aead_open :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow>
    'n set \<times> ('n \<times> 'm \<times> 'm) set \<Rightarrow> 'n \<times> 'm \<times> 'm \<Rightarrow> 'm option" where
  "aead_open M W k = (\<lambda>(U, L) (n, a, c).
     if W n a c \<and> (n, a, c) \<notin> L then aead_decrypt M (cipher k) (inv_cipher k) n a c else None)"

interpretation aead_ctxt: forgery_attempts key_gen "aead_enc_oracle M V" "aead_open M W" "({}, {})"
  for M V W
proof
  show "lossless_spmf (aead_enc_oracle M V k s y)" for k s y
    by (cases s; cases y) (simp add: aead_enc_oracle_def Let_def)
qed

interpretation aead: cca_composition key_gen "aead_enc_oracle M V" "aead_open M W" "({}, {})"
    "aead_sel V" "aead_lr_oracle M V" "\<lambda>_. True" fst
  for M :: "(block, 'n, 'x list) aead_mode" and V W
proof
  show "(if True then aead_lr_oracle M V k b (fst s) x else return_spmf (None, fst s)) =
      map_spmf (apsnd fst) (case aead_sel V b x of None \<Rightarrow> return_spmf (None, s)
        | Some y \<Rightarrow> aead_enc_oracle M V k s y)" for k b s x
    by (cases s; cases x)
      (auto simp add: aead_lr_oracle_def aead_sel_def aead_enc_oracle_def Let_def)
qed

text \<open>The next three lemmas state that the advantages of this document are the advantages in the
  games of the locale. The lemma after them is Step 2.\<close>

lemma aead_ind_cca_advantage_eq:
  "aead_ind_cca_advantage M V W \<A> = \<bar>spmf (aead.cca_game M V W \<A>) True - 1 / 2\<bar>"
proof -
  have "aead_cca_oracle M V W k b = aead.cca_oracle M V W k b" for k b
    by (auto simp add: fun_eq_iff aead_cca_oracle_def aead.cca_oracle_def aead.sel_enc_def
        aead_sel_def aead_enc_oracle_def aead_open_def Let_def split: sum.split)
  thus ?thesis
    by (simp add: aead_ind_cca_advantage_def aead_ind_cca_game_def aead.cca_game_def)
qed

lemma aead_int_ctxts_advantage_eq:
  "aead_int_ctxts_advantage M V W \<A> = spmf (aead_ctxt.ctxts_game M V W \<A>) True"
proof -
  have "aead_verify_oracle M V W k = aead_ctxt.verify_oracle M V W k" for k
    by (auto simp add: fun_eq_iff aead_verify_oracle_def aead_ctxt.verify_oracle_def aead_open_def
        split: sum.split)
  thus ?thesis
    by (simp add: aead_int_ctxts_advantage_def aead_int_ctxts_game_def aead_ctxt.ctxts_game_def)
qed

lemma aead_int_ctxt_advantage_eq:
  "aead_int_ctxt_advantage M V W \<A> = spmf (aead_ctxt.ctxt_game M V W \<A>) True"
proof -
  have "aead_int_ctxt_game M V W \<A> = aead_ctxt.ctxt_game M V W \<A>"
    unfolding aead_int_ctxt_game_def aead_ctxt.ctxt_game_def
    by (auto simp add: aead_open_def split_def intro!: bind_spmf_cong)
  thus ?thesis
    by (simp add: aead_int_ctxt_advantage_def)
qed

lemma aead_int_ctxts_le_ctxt:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "aead_int_ctxts_advantage M V W \<A>
    \<le> qv * aead_int_ctxt_advantage M V W (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ())"
  unfolding aead_int_ctxts_advantage_eq aead_int_ctxt_advantage_eq
  by (rule aead_ctxt.ctxts_le_ctxt[OF assms])

text \<open>The two forms of the game with several attempts give the same advantage. The reduction
  below runs an adversary of the second form in the first form. It forwards every query and
  answers every forgery attempt with the verdict @{text False}. Until the first valid forgery,
  this is the verdict of the oracle. After the first valid forgery, the adversary has won in
  both games.\<close>

definition aead_verdict_callee :: "unit \<Rightarrow> 'n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm \<Rightarrow>
    (('m option + bool) \<times> unit, 'n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + unit) gpv" where
  "aead_verdict_callee = (\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> Pause (Inl x) (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
   | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr False, ())))"

definition aead_verdict_reduction ::
    "('n, 'm) aead_verdict_forger \<Rightarrow> ('n, 'm) aead_multi_forger" where
  "aead_verdict_reduction \<A> = do { _ \<leftarrow> inline aead_verdict_callee \<A> (); Done () }"

text \<open>The reduction is the generic reduction @{text verdict_reduction} of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close>. The advantage in the game with verdicts is the advantage
  in the game @{text verdict_game} of the locale.\<close>

lemma aead_verdict_reduction_eq: "aead_verdict_reduction \<A> = verdict_reduction \<A>"
  unfolding aead_verdict_reduction_def verdict_reduction_def aead_verdict_callee_def
    verdict_callee_def ..

lemma interaction_bounded_by_verdict_reduction:
  assumes "interaction_bounded_by (Q \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Q \<circ> isl) (aead_verdict_reduction \<A>) q"
  unfolding aead_verdict_reduction_eq by (rule bounded_verdict_reduction[OF assms])

lemma lossless_verdict_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (aead_verdict_reduction \<A>)"
  unfolding aead_verdict_reduction_eq by (rule lossless_verdict[OF assms])

lemma aead_int_ctxts_verdict_advantage_eq:
  "aead_int_ctxts_verdict_advantage M V W \<A> = spmf (aead_ctxt.verdict_game M V W \<A>) True"
proof -
  have "aead_verdict_oracle M V W k = aead_ctxt.verdict_oracle M V W k" for k
    by (auto simp add: fun_eq_iff aead_verdict_oracle_def aead_ctxt.verdict_oracle_def
        aead_open_def Let_def split: sum.split)
  thus ?thesis
    by (simp add: aead_int_ctxts_verdict_advantage_def aead_int_ctxts_verdict_game_def
        aead_ctxt.verdict_game_def)
qed

theorem aead_int_ctxts_verdict:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_int_ctxts_verdict_advantage M V W \<A>
    = aead_int_ctxts_advantage M V W (aead_verdict_reduction \<A>)"
  unfolding aead_int_ctxts_verdict_advantage_eq aead_int_ctxts_advantage_eq
    aead_verdict_reduction_eq aead_ctxt.verdict_game_eq[OF assms] ..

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
  using aead.cca_le_cpa_ctxt[OF assms, of M V W]
  unfolding aead_ind_cca_advantage_eq aead_int_ctxt_advantage_eq aead_cca_cpa_reduction_eq
    aead_cca_ctxt_reduction_eq aead_ind_cpa_advantage_def aead_ind_cpa_game_def aead.cpa_game_def
  by simp

text \<open>The next four lemmas bound the queries of the first and the third reduction and show that
  these reductions terminate.\<close>

lemma interaction_bounded_by_cca_cpa_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (aead_cca_cpa_reduction \<A>) q"
  unfolding aead_cca_cpa_reduction_eq by (rule bounded_cca_cpa_reduction[OF assms])

lemma lossless_cca_cpa_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (aead_cca_cpa_reduction \<A>)"
  unfolding aead_cca_cpa_reduction_eq by (rule lossless_cca_cpa[OF assms])

lemma interaction_bounded_by_cca_ctxt_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (aead_cca_ctxt_reduction V qv \<A>) q"
  unfolding aead_cca_ctxt_reduction_eq by (rule bounded_cca_ctxt_reduction[OF assms])

lemma lossless_cca_ctxt_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "0 < qv"
  shows "lossless_gpv \<I>_full (aead_cca_ctxt_reduction V qv \<A>)"
  unfolding aead_cca_ctxt_reduction_eq by (rule lossless_cca_ctxt[OF assms])

subsubsection \<open>Instance for CCM\<close>

text \<open>For \<^latex>\<open>\texttt{CCM}\<close>, the theorems of \<^latex>\<open>Section~\ref{sec:ccm}\<close> bound the advantages of the
  reductions. Let an adversary terminate and make at most @{text q} encryption queries and at most
  @{text "q\<^sub>v"} forgery attempts or decryption queries. Then the reductions make at most @{text q}
  queries to the encryption oracle. The first theorem below is for \<^latex>\<open>\texttt{INT-CTXT}\<close> with several
  forgery attempts. The second theorem states the same bound in the game with verdicts. The third
  theorem is for \<^latex>\<open>\texttt{IND-CCA}\<close>.

  The bound of the third theorem has two parts. The first part is the bound of theorem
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

text \<open>By theorem @{text aead_int_ctxts_verdict}, the bound of @{text ccm_int_ctxts} also holds
  in the game whose oracle gives verdicts.\<close>

theorem ccm_int_ctxts_verdict:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "aead_int_ctxts_verdict_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> qv * (cipher_prf.advantage
          (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) (ccm_admissible t len)
            (ccm_forgery_ok t len)
            (guessing_many_one.reduction qv (\<lambda>_ :: unit. aead_verdict_reduction \<A>) ()))
        + ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
  unfolding aead_int_ctxts_verdict[OF assms(3)]
  by (rule ccm_int_ctxts
      [OF interaction_bounded_by_verdict_reduction[where Q = id, simplified, OF assms(1)]
        interaction_bounded_by_verdict_reduction[OF assms(2)]
        lossless_verdict_reduction[OF assms(3)]])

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
