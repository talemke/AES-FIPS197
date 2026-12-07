theory AES_IND_CCA
  imports AES_CCM_Security Game_Based_Crypto.Guessing_Many_One
begin

subsection \<open>IND-CPA and INT-CTXT imply IND-CCA\<close>

text \<open>\<^latex>\<open>\label{sec:ind-cca}\<close>This subsection states the composition theorem of
  \<^citet>\<open>\<open>Theorem 3.1\<close> in BN00\<close> for the nonce-based AEAD notions of \<^latex>\<open>Section~\ref{sec:aead-notions}\<close>:
  a mode that is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> is \<^latex>\<open>\texttt{IND-CCA}\<close>. In the
  \<^latex>\<open>\texttt{IND-CCA}\<close> game the adversary has the left-or-right oracle of the \<^latex>\<open>\texttt{IND-CPA}\<close>
  game and, in addition, a decryption oracle. The decryption oracle refuses the ciphertexts that
  the left-or-right oracle returned for the same nonce and associated data, and the queries that
  the predicate @{text W} does not allow; @{text W} is the predicate that restricts the forgery
  in the \<^latex>\<open>\texttt{INT-CTXT}\<close> game.

  The proof idea is that \<^latex>\<open>\texttt{INT-CTXT}\<close> renders the decryption oracle useless. As long as no
  decryption query is a valid forgery, the oracle answers @{text None}, and an oracle that always
  answers @{text None} can be simulated without the key. The two games differ only if some
  decryption query is a valid forgery, which is the event of a game with several forgery
  attempts. That game reduces to the game with one attempt by guessing the first successful
  query, at the cost of a factor @{text q}, the number of decryption queries.\<close>

type_synonym ('n, 'm) aead_cca_adversary =
  "(bool, 'n \<times> 'm \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + 'm option) gpv"
type_synonym ('n, 'm) aead_multi_forger =
  "(unit, 'n \<times> 'm \<times> 'm + 'n \<times> 'm \<times> 'm, 'm option + unit) gpv"

subsubsection \<open>IND-CCA Game\<close>

context block_cipher
begin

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

text \<open>The adversary has the encryption oracle of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game and an oracle to
  which it submits forgeries. It receives no answer from the second oracle, and it wins if at
  least one submission is a valid forgery at the time of the query.\<close>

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

end

subsubsection \<open>Reductions\<close>

text \<open>The first reduction plays the \<^latex>\<open>\texttt{IND-CPA}\<close> game: it forwards the left-or-right
  queries and answers every decryption query with @{text None}. The second chooses the hidden bit
  itself, answers the left-or-right queries with its encryption oracle, and submits every
  decryption query as a forgery. The third is the second followed by the generic reduction of
  \<^citet>\<open>LSB17\<close> from several guesses to one, which submits the forgery with a uniformly chosen index
  and stops.\<close>

definition aead_cca_cpa_reduction ::
    "('n, 'm) aead_cca_adversary \<Rightarrow> ('n, 'm) aead_cpa_adversary" where
  "aead_cca_cpa_reduction \<A> = map_gpv fst id (inline (\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> Pause x (\<lambda>c. Done (Inl c, ()))
   | Inr _ \<Rightarrow> Done (Inr None, ())) \<A> ())"

definition aead_cca_ctxts_reduction :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> ('n, 'x list) aead_multi_forger" where
  "aead_cca_ctxts_reduction V \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     _ \<leftarrow> inline (\<lambda>(_ :: unit) q. case q of
         Inl (n, a, m0, m1) \<Rightarrow>
           if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
             Pause (Inl (n, a, if b then m0 else m1))
               (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
           else Done (Inl None, ())
       | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ()))) \<A> ();
     Done ()
   }"

definition aead_cca_ctxt_reduction :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    ('n, 'x list) aead_cca_adversary \<Rightarrow> ('n, 'x list) aead_forger" where
  "aead_cca_ctxt_reduction V q \<A> =
     guessing_many_one.reduction q (\<lambda>_ :: unit. aead_cca_ctxts_reduction V \<A>) ()"

subsubsection \<open>Theorem\<close>

context block_cipher
begin

text \<open>Auxiliary definitions and results for Step 1. The state of the oracle is extended by a flag
  that records whether some decryption query is a valid forgery. The oracle with the flag answers
  as the oracle of the \<^latex>\<open>\texttt{IND-CCA}\<close> game. The simulating oracle answers every decryption
  query with @{text None} and updates the flag in the same way. The two oracles are identical until
  the flag is set, which allows the application of the fundamental lemma of game playing. The game
  with the simulating oracle is the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the first reduction as far as the
  guess is concerned, and the \<^latex>\<open>\texttt{INT-CTXT}\<close> game with several attempts of the second
  reduction as far as the flag is concerned.\<close>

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

lemma aead_cca_flag_sim_exec:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = snd s2 \<and> (\<not> snd s2 \<longrightarrow> a = c))
      (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (({}, {}), False))
      (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))"
proof -
  have flag_inv: "callee_invariant (aead_cca_flag_oracle M V W k b) snd"
    by (unfold_locales) (auto simp add: aead_cca_flag_oracle_def split: sum.split_asm
        prod.split_asm)
  have sim_inv: "callee_invariant (aead_cca_sim_oracle M V W k b) snd"
    by (unfold_locales) (auto simp add: aead_cca_sim_oracle_def split: sum.split_asm prod.split_asm)
  show ?thesis
  proof (rule exec_gpv_oracle_bisim_bad_full[where X = "(=)", OF refl refl _ flag_inv sim_inv _ _
      assms])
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
  assumes "lossless_gpv \<I>_full \<A>"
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

lemma aead_cca_flag_exec_proj:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "map_spmf (apsnd fst) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (s, bad))
    = exec_gpv (aead_cca_oracle M V W k b) \<A> s"
proof -
  have flag_inv: "callee_invariant (aead_cca_flag_oracle M V W k b) (\<lambda>_. False)"
    by (unfold_locales) auto
  have orc_inv: "callee_invariant (aead_cca_oracle M V W k b) (\<lambda>_. False)"
    by (unfold_locales) auto
  have "rel_spmf (\<lambda>(a, s1) (c, s2). a = c \<and> s2 = fst s1)
      (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (s, bad)) (exec_gpv (aead_cca_oracle M V W k b)
          \<A> s)"
    by (rule exec_gpv_oracle_bisim_bad_full[where X = "\<lambda>s1 s2. s2 = fst s1",
        OF _ _ _ flag_inv orc_inv _ _ assms])
      (auto simp add: aead_cca_flag_oracle_def split_def spmf_rel_map intro!: rel_spmf_reflI)
  hence "rel_spmf (=) (map_spmf (apsnd fst) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (s, bad)))
      (exec_gpv (aead_cca_oracle M V W k b) \<A> s)"
    by (simp add: spmf_rel_map split_def) (erule rel_spmf_mono; auto)
  thus ?thesis by (simp add: spmf_rel_eq)
qed

lemma aead_ind_cca_game_eq_flag:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cca_game M V W \<A> = map_spmf fst (aead_cca_joint_game (aead_cca_flag_oracle M V
      W) \<A>)"
proof -
  have "\<And>k b. exec_gpv (aead_cca_oracle M V W k b) \<A> ({}, {})
    = map_spmf (apsnd fst) (exec_gpv (aead_cca_flag_oracle M V W k b) \<A> (({}, {}), False))"
    by (rule aead_cca_flag_exec_proj[OF assms, symmetric])
  thus ?thesis
    by (simp add: aead_ind_cca_game_def aead_cca_joint_game_def map_spmf_conv_bind_spmf
        bind_map_spmf o_def split_def)
qed

lemma aead_cca_sim_oracle_cpa:
  "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s2' = fst (fst s1'))
    (aead_cca_sim_oracle M V W k b ((U, L), bad) x)
    (map_spmf (\<lambda>p. (fst (fst p), (), snd p)) (exec_gpv (aead_lr_oracle M V k b)
      (case x of Inl x \<Rightarrow> Pause x (\<lambda>c. Done (Inl c, ())) | Inr x \<Rightarrow> Done (Inr None, ())) U))"
  by (cases x)
    (auto simp add: aead_cca_sim_oracle_def aead_cca_oracle_def aead_lr_oracle_def Let_def
      split_def map_spmf_conv_bind_spmf split: if_split intro!: rel_spmf_reflI)

lemma aead_cca_sim_exec_cpa:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). a = c)
    (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))
    (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_reduction \<A>) {})"
proof -
  let ?O2 = "\<lambda>p y. map_spmf (\<lambda>p. (fst (fst p), (), snd p)) (exec_gpv (aead_lr_oracle M V k b)
    (case y of Inl x \<Rightarrow> Pause x (\<lambda>c. Done (Inl c, ())) | Inr x \<Rightarrow> Done (Inr None, ())) (snd p))"
  have sim_inv: "callee_invariant (aead_cca_sim_oracle M V W k b) (\<lambda>_. False)"
    by (unfold_locales) auto
  have o2_inv: "callee_invariant ?O2 (\<lambda>_. False)"
    by (unfold_locales) auto
  have "rel_spmf (\<lambda>(a, s1) (c, s2). a = c)
    (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False)) (exec_gpv ?O2 \<A> ((), {}))"
    by (rule exec_gpv_oracle_bisim_bad_full[where X = "\<lambda>s1 s2. snd s2 = fst (fst s1)",
        OF _ _ _ sim_inv o2_inv _ _ assms])
      (auto simp add: aead_cca_sim_oracle_cpa)
  thus ?thesis
    unfolding aead_cca_cpa_reduction_def
    by (simp add: exec_gpv_map_gpv_id exec_gpv_inline spmf_rel_map split_def)
qed

lemma aead_cca_joint_sim_eq_cpa:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "map_spmf fst (aead_cca_joint_game (aead_cca_sim_oracle M V W) \<A>)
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
      using aead_cca_sim_exec_cpa[OF assms, of M V W k b]
      by (simp add: spmf_rel_map) (erule rel_spmf_mono; auto simp add: split_def)
    thus "map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))
      = map_spmf (\<lambda>p. fst p = b) (exec_gpv (aead_lr_oracle M V k b) (aead_cca_cpa_reduction \<A>) {})"
      by (simp add: spmf_rel_eq)
  qed
  thus ?thesis
    by (simp add: aead_ind_cpa_game_def aead_cca_joint_game_def map_spmf_conv_bind_spmf
        bind_map_spmf o_def split_def)
qed

lemma aead_cca_sim_oracle_ctxts:
  "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s1' = fst (snd s2') \<and> fst s1' = snd (snd s2'))
    (aead_cca_sim_oracle M V W k b ((U, L), bad) x)
    (map_spmf (\<lambda>((x, s'), s). (x, (), s)) (exec_gpv (aead_verify_oracle M V W k)
      ((\<lambda>(_ :: unit) q. case q of
         Inl (n, a, m0, m1) \<Rightarrow>
           if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
             Pause (Inl (n, a, if b then m0 else m1))
               (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
           else Done (Inl None, ())
       | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ()))) () x) (bad, U, L)))"
  by (cases x)
    (auto simp add: aead_cca_sim_oracle_def aead_cca_oracle_def aead_verify_oracle_def
      aead_enc_oracle_def Let_def split_def map_spmf_conv_bind_spmf split: if_split
      intro!: rel_spmf_reflI)

lemma aead_cca_sim_exec_ctxts:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "map_spmf (\<lambda>p. snd (snd p)) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False))
    = map_spmf (\<lambda>(x, s', s). fst s) (exec_gpv (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
        (exec_gpv (aead_verify_oracle M V W k)
          ((\<lambda>(_ :: unit) q. case q of
             Inl (n, a, m0, m1) \<Rightarrow>
               if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
                 Pause (Inl (n, a, if b then m0 else m1))
                   (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
               else Done (Inl None, ())
           | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ()))) s' y) s)) \<A> ((), False, {}, {}))"
proof -
  let ?O2 = "\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
        (exec_gpv (aead_verify_oracle M V W k)
          ((\<lambda>(_ :: unit) q. case q of
             Inl (n, a, m0, m1) \<Rightarrow>
               if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
                 Pause (Inl (n, a, if b then m0 else m1))
                   (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
               else Done (Inl None, ())
           | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ()))) s' y) s)"
  have sim_inv: "callee_invariant (aead_cca_sim_oracle M V W k b) (\<lambda>_. False)"
    by (unfold_locales) auto
  have o2_inv: "callee_invariant ?O2 (\<lambda>_. False)"
    by (unfold_locales) auto
  have rel: "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = fst (snd s2))
    (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({}, {}), False)) (exec_gpv ?O2 \<A> ((), False, {},
        {}))"
    by (rule exec_gpv_oracle_bisim_bad_full[where X = "\<lambda>s1 s2. snd s1 = fst (snd s2) \<and> fst s1 =
        snd (snd s2)",
        OF _ _ _ sim_inv o2_inv _ _ assms])
      (auto simp add: aead_cca_sim_oracle_ctxts[where bad = True] aead_cca_sim_oracle_ctxts[where
          bad = False])
  have "rel_spmf (=) (map_spmf (\<lambda>p. snd (snd p)) (exec_gpv (aead_cca_sim_oracle M V W k b) \<A> (({},
      {}), False)))
    (map_spmf (\<lambda>(x, s', s). fst s) (exec_gpv ?O2 \<A> ((), False, {}, {})))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF rel]) (auto simp add: split_def)
  thus ?thesis by (simp add: spmf_rel_eq)
qed

lemma aead_cca_joint_sim_eq_ctxts:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "map_spmf snd (aead_cca_joint_game (aead_cca_sim_oracle M V W) \<A>)
    = aead_int_ctxts_game M V W (aead_cca_ctxts_reduction V \<A>)"
  unfolding aead_cca_joint_game_def aead_int_ctxts_game_def aead_cca_ctxts_reduction_def
  by (simp add: exec_gpv_bind exec_gpv_inline map_spmf_conv_bind_spmf bind_map_spmf o_def)
    (intro bind_spmf_cong[OF refl] ballI,
      use aead_cca_sim_exec_ctxts[OF assms, of M V W] in
        \<open>simp add: map_spmf_conv_bind_spmf split_def o_def\<close>)

lemma aead_ind_cca_le_cpa_ctxts_aux:
  assumes "lossless_gpv \<I>_full \<A>"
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
    by (simp add: aead_ind_cca_game_eq_flag[OF assms] spmf_conv_measure_spmf measure_map_spmf
        vimage_def)
  have cpa: "spmf (aead_ind_cpa_game M V (aead_cca_cpa_reduction \<A>)) True
      = measure (measure_spmf ?q) {y. fst y}"
  proof -
    have "spmf (aead_ind_cpa_game M V (aead_cca_cpa_reduction \<A>)) True = spmf (map_spmf fst ?q)
        True"
      by (simp add: aead_cca_joint_sim_eq_cpa[OF assms])
    also have "\<dots> = measure (measure_spmf ?q) {y. fst y}"
      by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
    finally show ?thesis .
  qed
  have bad: "aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)
      = measure (measure_spmf ?p) {x. snd x}"
  proof -
    have "aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>) = spmf (map_spmf snd ?q)
        True"
      by (simp add: aead_int_ctxts_advantage_def aead_cca_joint_sim_eq_ctxts[OF assms])
    also have "\<dots> = spmf (map_spmf snd ?p) True" by (simp add: bad_eq)
    also have "\<dots> = measure (measure_spmf ?p) {x. snd x}"
      by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
    finally show ?thesis .
  qed
  show ?thesis
    using fl cca cpa bad
    by (simp add: aead_ind_cca_advantage_def aead_ind_cpa_advantage_def)
qed

text \<open>Step 1: the \<^latex>\<open>\texttt{IND-CCA}\<close> game and the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the first
  reduction are identical until a decryption query is a valid forgery
  (fundamental lemma of game playing).\<close>

lemma aead_ind_cca_le_cpa_ctxts:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cca_advantage M V W \<A>
    \<le> aead_ind_cpa_advantage M V (aead_cca_cpa_reduction \<A>)
      + aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)"
  by (rule aead_ind_cca_le_cpa_ctxts_aux[OF assms])

text \<open>The instance of @{thm [source] guessing_many_one.many_single_reduction} uses the state of the
  encryption oracle of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game. The oracle of the game with several
  forgery attempts is the sum of this oracle and the evaluation of a forgery, whose result is
  accumulated in the flag.\<close>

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

text \<open>Step 2: several forgery attempts reduce to one (an instance of
  @{thm [source] guessing_many_one.many_single_reduction}).\<close>

lemma aead_int_ctxts_le_ctxt:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> q"
  shows "aead_int_ctxts_advantage M V W \<A>
    \<le> q * aead_int_ctxt_advantage M V W (guessing_many_one.reduction q (\<lambda>_ :: unit. \<A>) ())"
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
  have "advantage_multi (\<lambda>_. \<A>) \<le> advantage_single (reduction q (\<lambda>_. \<A>)) * q"
    by (rule many_single_reduction) (use assms lossless_enc lossless_eval in auto)
  thus ?thesis
    by (simp add: advantage_multi_def advantage_single_def multi single
        aead_int_ctxts_advantage_def aead_int_ctxt_advantage_def mult.commute)
qed

text \<open>Bounds on the interaction of the reductions. A bound on a gpv followed by a computation
  without queries is a bound on the composition, and @{const inline} multiplies the bound on the
  adversary with the bound on the oracle.\<close>

lemma bound_bind_Done_aux:
  assumes "interaction_bounded_by P g n"
  shows "interaction_bounded_by P (g \<bind> (\<lambda>_. Done ())) n"
proof -
  have "interaction_bounded_by P (g \<bind> (\<lambda>_. Done ())) (n + (SUP x\<in>results'_gpv g. 0))"
    by (rule interaction_bounded_by_bindI[OF assms, where m = "\<lambda>_. 0"]) simp
  moreover have "(SUP x\<in>results'_gpv g. (0 :: enat)) = 0"
    by (rule antisym) (auto intro: SUP_least)
  ultimately show ?thesis by simp
qed

lemma interaction_bounded_by_cca_ctxts_reduction:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Not \<circ> isl) (aead_cca_ctxts_reduction V \<A>) q"
  unfolding aead_cca_ctxts_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix b :: bool
  let ?h = "(\<lambda>(_ :: unit) q. case q of
         Inl (n, a, m0, m1) \<Rightarrow>
           if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
             Pause (Inl (n, a, if b then m0 else m1))
               (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
           else Done (Inl None, ())
       | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ())))"
  have inl: "interaction_bounded_by (Not \<circ> isl) (inline ?h \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms]) (auto split: sum.split prod.split)
  show "interaction_bounded_by (Not \<circ> isl) (inline ?h \<A> () \<bind> (\<lambda>_. Done ())) q"
    using bound_bind_Done_aux[OF inl] by simp
qed

text \<open>If the adversary makes at most @{text q} decryption queries, its \<^latex>\<open>\texttt{IND-CCA}\<close>
  advantage is at most the \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of the first reduction plus @{text q}
  times the \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of the third. The advantages are distances from one
  half, so the factor 2 of \<^citet>\<open>BN00\<close> does not appear.\<close>

theorem aead_ind_cca:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cca_advantage M V W \<A>
    \<le> aead_ind_cpa_advantage M V (aead_cca_cpa_reduction \<A>)
      + q * aead_int_ctxt_advantage M V W (aead_cca_ctxt_reduction V q \<A>)"
proof -
  have step1: "aead_ind_cca_advantage M V W \<A>
    \<le> aead_ind_cpa_advantage M V (aead_cca_cpa_reduction \<A>)
      + aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)"
    by (rule aead_ind_cca_le_cpa_ctxts[OF assms(2)])
  have step2: "aead_int_ctxts_advantage M V W (aead_cca_ctxts_reduction V \<A>)
    \<le> q * aead_int_ctxt_advantage M V W (aead_cca_ctxt_reduction V q \<A>)"
    unfolding aead_cca_ctxt_reduction_def
    by (rule aead_int_ctxts_le_ctxt[OF interaction_bounded_by_cca_ctxts_reduction[OF assms(1)]])
  from step1 step2 show ?thesis by linarith
qed


text \<open>Auxiliary results for the reductions that the instance for \<^latex>\<open>\texttt{CCM}\<close> needs:
  the reduction from several guesses to one makes as many queries as the adversary makes
  encryption queries, and the reductions are lossless if the adversary is.\<close>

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

lemma gpv_stop_GPV:
  "gpv_stop (GPV p) = GPV (map_spmf (map_generat Some id (\<lambda>rpv input.
      case input of None \<Rightarrow> Done None | Some input' \<Rightarrow> gpv_stop (rpv input'))) p)"
  by (rule gpv.expand) simp

lemma lossless_gpv_stop_full:
  assumes "lossless_gpv \<I>_full g"
  shows "lossless_gpv \<I>_full (gpv_stop g)"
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
    then obtain x where x: "x \<in> set_spmf p" and "IO out c = map_generat Some id (\<lambda>rpv input.
      case input of None \<Rightarrow> Done None | Some input' \<Rightarrow> gpv_stop (rpv input')) x"
      by (auto simp add: gpv_stop_GPV)
    then obtain c' where c': "IO out c' \<in> set_spmf p"
      and c: "c = (\<lambda>input. case input of None \<Rightarrow> Done None | Some input' \<Rightarrow> gpv_stop (c' input'))"
      by (cases x) auto
    show "lossless_gpv \<I>_full (c input)"
      using lossless_gpv(3)[OF c'] by (cases input) (simp_all add: c)
  qed
qed

lemma lossless_reduction_oracle:
  "lossless_gpv \<I>_full (guessing_many_one.reduction_oracle s x)"
  by (cases s; cases x) (simp_all add: guessing_many_one.process_call.simps
      guessing_many_one.process_guess.simps)

lemma results_reduction_oracle:
  "results_gpv \<I>_full (guessing_many_one.reduction_oracle s x) \<subseteq> responses_\<I> \<I>_full x \<times> UNIV"
  by simp

lemma lossless_many_one_reduction:
  assumes "lossless_gpv \<I>_full \<A>'" and "qv > 0"
  shows "lossless_gpv \<I>_full (guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>') ())"
  unfolding guessing_many_one.reduction_def
proof (rule gen_lossless_bind_gpvI)
  have "(0 :: nat) \<in> {..<qv}" using assms(2) by simp
  hence "{..<qv} \<noteq> {}" by auto
  thus "lossless_gpv \<I>_full (lift_spmf (spmf_of_set {..<qv}))" by simp
next
  fix j
  have stop: "lossless_gpv \<I>_full (gpv_stop \<A>')"
    by (rule lossless_gpv_stop_full[OF assms(1)])
  have inl: "lossless_gpv \<I>_full (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j))"
    by (rule lossless_inline[OF stop])
      (simp_all add: lossless_reduction_oracle results_reduction_oracle)
  show "lossless_gpv \<I>_full (inline_stop guessing_many_one.reduction_oracle \<A>' (Inr j)
      \<bind> (\<lambda>(_, s). Done (projl s)))"
    by (rule gen_lossless_bind_gpvI[OF inl]) (auto split: prod.split)
qed

lemma interaction_bounded_by_cca_cpa_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (aead_cca_cpa_reduction \<A>) q"
  unfolding aead_cca_cpa_reduction_def
proof -
  let ?h = "(\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> Pause x (\<lambda>c. Done (Inl c, ()))
   | Inr _ \<Rightarrow> Done (Inr None, ()))"
  have "interaction_any_bounded_by (inline ?h \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms]) (auto split: sum.split prod.split)
  thus "interaction_any_bounded_by (map_gpv fst id (inline ?h \<A> ())) q"
    by (simp add: interaction_bounded_by_map_gpv_id)
qed

lemma lossless_cca_cpa_reduction:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "lossless_gpv \<I>_full (aead_cca_cpa_reduction \<A>)"
  unfolding aead_cca_cpa_reduction_def
proof -
  let ?h = "(\<lambda>(_ :: unit) q. case q of
     Inl x \<Rightarrow> Pause x (\<lambda>c. Done (Inl c, ()))
   | Inr _ \<Rightarrow> Done (Inr None, ()))"
  have "lossless_gpv \<I>_full (inline ?h \<A> ())"
    by (rule lossless_inline[OF assms]) (auto split: sum.split prod.split)
  thus "lossless_gpv \<I>_full (map_gpv fst id (inline ?h \<A> ()))"
    by simp
qed

lemma interaction_bounded_by_isl_cca_ctxts_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_bounded_by isl (aead_cca_ctxts_reduction V \<A>) q"
  unfolding aead_cca_ctxts_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix b :: bool
  let ?h = "(\<lambda>(_ :: unit) q. case q of
         Inl (n, a, m0, m1) \<Rightarrow>
           if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
             Pause (Inl (n, a, if b then m0 else m1))
               (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
           else Done (Inl None, ())
       | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ())))"
  have inl: "interaction_bounded_by isl (inline ?h \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms]) (auto split: sum.split prod.split)
  show "interaction_bounded_by isl (inline ?h \<A> () \<bind> (\<lambda>_. Done ())) q"
    using bound_bind_Done_aux[OF inl] by simp
qed

lemma lossless_cca_ctxts_reduction:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "lossless_gpv \<I>_full (aead_cca_ctxts_reduction V \<A>)"
  unfolding aead_cca_ctxts_reduction_def
proof (rule gen_lossless_bind_gpvI)
  show "lossless_gpv \<I>_full (lift_spmf coin_spmf)" by simp
next
  fix b :: bool
  let ?h = "(\<lambda>(_ :: unit) q. case q of
         Inl (n, a, m0, m1) \<Rightarrow>
           if length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
             Pause (Inl (n, a, if b then m0 else m1))
               (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
           else Done (Inl None, ())
       | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ())))"
  have inl: "lossless_gpv \<I>_full (inline ?h \<A> ())"
    by (rule lossless_inline[OF assms]) (auto split: sum.split prod.split)
  show "lossless_gpv \<I>_full (inline ?h \<A> () \<bind> (\<lambda>_. Done ()))"
    by (rule gen_lossless_bind_gpvI[OF inl]) simp
qed

subsubsection \<open>Instance for CCM\<close>

text \<open>For \<^latex>\<open>\texttt{CCM}\<close>, the theorems of \<^latex>\<open>Section~\ref{sec:ccm}\<close> bound the
  advantages of the reductions. An adversary with at most @{text q} encryption queries and at most
  @{text "q\<^sub>v"} forgery attempts or decryption queries yields the following bounds; the
  reductions make at most @{text q} queries to the encryption oracle.\<close>

theorem ccm_int_ctxts:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv \<I>_full \<A>"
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
  proof (cases "qv = 0")
    case True
    thus ?thesis using step2 by simp
  next
    case False
    hence "qv > 0" by simp
    note int_ctxt = ccm_int_ctxt[OF interaction_bounded_by_many_one_reduction[OF assms(1)]
            lossless_many_one_reduction[OF assms(3) \<open>qv > 0\<close>]]
    from step2 show ?thesis
      by (rule order_trans) (rule mult_left_mono[OF int_ctxt], simp)
  qed
qed

theorem ccm_ind_cca:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv \<I>_full \<A>"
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
  have eq: "real ((q * len)\<^sup>2) = (real q * real len)\<^sup>2" by simp
  have eq2: "real (((q + 1) * len)\<^sup>2) = ((real q + 1) * real len)\<^sup>2"
    by (simp add: algebra_simps)
  show ?thesis
  proof (cases "qv = 0")
    case True
    thus ?thesis using cca cpa eq by simp
  next
    case False
    hence "qv > 0" by simp
    have bnd: "interaction_any_bounded_by ?R3 q"
      unfolding aead_cca_ctxt_reduction_def
      by (rule interaction_bounded_by_many_one_reduction
          [OF interaction_bounded_by_isl_cca_ctxts_reduction[OF assms(1)]])
    have ll: "lossless_gpv \<I>_full ?R3"
      unfolding aead_cca_ctxt_reduction_def
      by (rule lossless_many_one_reduction[OF lossless_cca_ctxts_reduction[OF assms(3)] \<open>qv > 0\<close>])
    note int_ctxt = ccm_int_ctxt[OF bnd ll]
    have "qv * aead_int_ctxt_advantage (\<C>\<C>\<M> t) ?V (ccm_forgery_ok t len) ?R3
      \<le> qv * (cipher_prf.advantage (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
        ?V (ccm_forgery_ok t len) ?R3) + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ (8 * t))"
      by (rule mult_left_mono[OF int_ctxt]) simp
    with cca cpa eq eq2 show ?thesis by simp
  qed
qed

end

end
