theory AES_Library_Notions
  imports
    AES_Security
    Game_Based_Crypto.IND_CPA
    Game_Based_Crypto.IND_CCA2_sym
    Game_Based_Crypto.Guessing_Many_One
begin

subsection \<open>Results in the Notions of the CryptHOL Library\<close>

text \<open>\<^latex>\<open>\label{sec:library-notions}\<close>The games of this document are defined for the modes as they
  are standardized: with an initial value, with a bound on the length of a message, and with
  left-or-right queries. This subsection relates them to the games that the CryptHOL library of
  game-based proofs defines independently \<^citep>\<open>LSB17\<close>: the find-then-guess \<^latex>\<open>\texttt{IND-CPA}\<close> game
  (theory @{text IND_CPA}) and the left-or-right \<^latex>\<open>\texttt{IND-CCA}\<close> game for symmetric
  encryption (theory @{text IND_CCA2_sym}). The library checks a message with a predicate on that
  message alone, so both statements are for messages of exactly @{text n} blocks. The
  pseudo-random function and the random permutation of \<^latex>\<open>Section~\ref{sec:prf}\<close> are already the
  notions of the library.\<close>

context block_cipher
begin

subsubsection \<open>Find-then-Guess IND-CPA\<close>

text \<open>A confidentiality mode with a uniformly random initial value is a probabilistic
  encryption scheme in the sense of the library.\<close>

definition rand_iv_encrypt :: "('iv::finite, block) block_mode \<Rightarrow> 'key \<Rightarrow> block list \<Rightarrow>
    ('iv \<times> block list) spmf" where
  "rand_iv_encrypt M k m =
     map_spmf (\<lambda>iv. (iv, mode_encrypt M (cipher k) iv m)) (spmf_of_set UNIV)"

definition rand_iv_decrypt :: "('iv, block) block_mode \<Rightarrow> 'key \<Rightarrow> 'iv \<times> block list \<Rightarrow>
    block list option" where
  "rand_iv_decrypt M k = (\<lambda>(iv, c). Some (mode_decrypt M (cipher k) (inv_cipher k) iv c))"

text \<open>The reduction answers an encryption query for @{text m} with the left-or-right query
  @{text "(m, m)"} and passes the challenge on as it is.\<close>

definition ftg_enc_callee :: "unit \<Rightarrow> block list \<Rightarrow>
    (('iv \<times> block list) \<times> unit, block list \<times> block list, ('iv \<times> block list) option) gpv" where
  "ftg_enc_callee = (\<lambda>_ m. Pause (m, m) (\<lambda>r. case r of Some c \<Rightarrow> Done (c, ()) | None \<Rightarrow> Fail))"

definition ftg_lr_reduction :: "nat \<Rightarrow>
    ((block list \<times> block list) \<times> 's, block list, 'iv \<times> block list) gpv \<times>
      ('iv \<times> block list \<Rightarrow> 's \<Rightarrow> (bool, block list, 'iv \<times> block list) gpv) \<Rightarrow>
    'iv cpa_adversary" where
  "ftg_lr_reduction n = (\<lambda>(\<A>1, \<A>2). do {
     (((m0, m1), \<sigma>), _) \<leftarrow> inline ftg_enc_callee \<A>1 ();
     if length m0 = n \<and> length m1 = n then do {
       r \<leftarrow> Pause (m0, m1) Done;
       case r of
         Some c \<Rightarrow> do { (b', _) \<leftarrow> inline ftg_enc_callee (\<A>2 c \<sigma>) (); Done b' }
       | None \<Rightarrow> Fail
     } else lift_spmf coin_spmf
   })"

text \<open>Auxiliary results for the reduction. The first states that two oracles that agree on the
  queries that an interface admits give related executions for a program that makes only
  admitted queries. The reduction wraps every query of the adversary into a left-or-right query
  of two equal messages; the oracle that results is related to the encryption oracle of the
  library for the queries of at most @{text len} blocks.\<close>

lemma exec_gpv_oracle_bisim_WT:
  assumes "X s1 s2" and "\<I> \<turnstile>g gpv \<surd>"
    and "\<And>s1. \<I> \<turnstile>c o1 s1 \<surd>" and "\<And>s2. \<I> \<turnstile>c o2 s2 \<surd>"
    and "\<And>s1 s2 x. \<lbrakk> X s1 s2; x \<in> outs_\<I> \<I> \<rbrakk> \<Longrightarrow>
      rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> X s1' s2') (o1 s1 x) (o2 s2 x)"
  shows "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> X s1' s2') (exec_gpv o1 gpv s1)
    (exec_gpv o2 gpv s2)"
  including lifting_syntax
proof -
  let ?C = "eq_onp (\<lambda>out. out \<in> outs_\<I> \<I>)"
  have g: "rel_gpv (=) ?C (restrict_gpv \<I> gpv) (restrict_gpv \<I> gpv)"
    by (fold eq_onp_top_eq_eq)
      (auto simp add: gpv.rel_eq_onp eq_onp_same_args pred_gpv_def dest: in_outs'_restrict_gpvD)
  have o: "(X ===> ?C ===> rel_spmf (rel_prod (=) X)) o1 o2"
    unfolding rel_fun_def eq_onp_def
  proof (clarify)
    fix s1 s2 x
    assume s: "X s1 s2" and x: "x \<in> outs_\<I> \<I>"
    show "rel_spmf (rel_prod (=) X) (o1 s1 x) (o2 s2 x)"
      by (rule rel_spmf_mono[OF assms(5)[OF s x]]) auto
  qed
  have "rel_spmf (rel_prod (=) X) (exec_gpv o1 (restrict_gpv \<I> gpv) s1)
    (exec_gpv o2 (restrict_gpv \<I> gpv) s2)"
    by (rule exec_gpv_parametric[THEN rel_funD, THEN rel_funD, THEN rel_funD, OF o g assms(1)])
  thus ?thesis
    by (simp add: exec_gpv_restrict_gpv[OF assms(2,3)] exec_gpv_restrict_gpv[OF assms(2,4)]
        rel_prod_conv split_def)
qed

lemma WT_gpv_uniform_of_outs_full:
  assumes "outs_gpv \<I>_full g \<subseteq> S"
  shows "\<I>_uniform S UNIV \<turnstile>g g \<surd>"
proof (rule WT_gpv_outs_gpvI)
  have "outs_gpv (\<I>_uniform S UNIV) g \<subseteq> outs_gpv \<I>_full g"
  proof
    fix x assume "x \<in> outs_gpv (\<I>_uniform S UNIV) g"
    thus "x \<in> outs_gpv \<I>_full g" by induction (auto intro: outs_gpv.intros)
  qed
  also have "\<dots> \<subseteq> S" by (fact assms)
  finally show "outs_gpv (\<I>_uniform S UNIV) g \<subseteq> outs_\<I> (\<I>_uniform S UNIV)" by simp
qed

lemma WT_callee_uniform_UNIV: "\<I>_uniform S UNIV \<turnstile>c orc \<surd>"
  by (rule WT_calleeI) simp

definition ftg_lr_inline_oracle :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow> 'key \<Rightarrow> bool \<Rightarrow>
    unit \<times> unit \<Rightarrow> block list \<Rightarrow> (('iv \<times> block list) \<times> unit \<times> unit) spmf" where
  "ftg_lr_inline_oracle M len k b = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
     (exec_gpv (lr_oracle M len k b) (ftg_enc_callee s' y) s))"

lemma ftg_lr_inline_oracle_rel:
  assumes "length y \<le> len"
  shows "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> True)
    (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k () y)
    (ftg_lr_inline_oracle M len k b s2 y)"
  using assms
  by (cases s2)
    (auto simp add: ftg_lr_inline_oracle_def ftg_enc_callee_def lr_oracle_def
      ind_cpa.encrypt_oracle_def rand_iv_encrypt_def map_spmf_conv_bind_spmf
      intro!: rel_spmf_bind_reflI)

lemma ftg_inline_exec_rel:
  assumes "outs_gpv \<I>_full g \<subseteq> {m. length m \<le> len}"
  shows "rel_spmf (\<lambda>(a, s1) (b, s2). a = fst b)
    (exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k) g ())
    (exec_gpv (lr_oracle M len k b) (inline ftg_enc_callee g ()) ())"
proof -
  have "rel_spmf (\<lambda>(a, s1) (b, s2). a = b \<and> True)
    (exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k) g ())
    (exec_gpv (ftg_lr_inline_oracle M len k b) g ((), ()))"
    by (rule exec_gpv_oracle_bisim_WT[where \<I> = "\<I>_uniform {m. length m \<le> len} UNIV"])
      (simp_all add: WT_gpv_uniform_of_outs_full[OF assms] WT_callee_uniform_UNIV,
        rule rel_spmf_mono[OF ftg_lr_inline_oracle_rel], simp_all)
  thus ?thesis
    unfolding exec_gpv_inline ftg_lr_inline_oracle_def[symmetric] spmf_rel_map
    by (rule rel_spmf_mono) (auto simp add: split_def)
qed

text \<open>The game of the library and the left-or-right game of the reduction are the same
  experiment. The hidden bit selects the first message of the challenge in both games, and the
  reduction asks the challenge with the same pair of messages as the library encrypts. If the
  messages are not valid, both games return a uniformly random guess.\<close>

lemma ftg_game_eq:
  fixes \<A>1 :: "((block list \<times> block list) \<times> 's, block list, 'iv::finite \<times> block list) gpv"
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len"
  shows "ind_cpa.ind_cpa key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    = ind_cpa_game M len (ftg_lr_reduction n (\<A>1, \<A>2))"
  unfolding ind_cpa.ind_cpa_def ind_cpa_game_def ftg_lr_reduction_def spmf_rel_eq[symmetric]
proof (simp only: Let_def prod.case, intro rel_spmf_bind_reflI,
    simp only: exec_gpv_bind bind_spmf_assoc,
    rule rel_spmf_bindI[OF ftg_inline_exec_rel[OF assms(1)]])
  fix k b
  fix p :: "((block list \<times> block list) \<times> 's) \<times> unit"
  fix q :: "(((block list \<times> block list) \<times> 's) \<times> unit) \<times> unit"
  assume rel: "(case p of (a, s1) \<Rightarrow> \<lambda>(b, s2). a = fst b) q"
  obtain m0 m1 \<sigma> u where p: "p = (((m0, m1), \<sigma>), u)" by (metis prod.exhaust)
  obtain u1 u2 where q: "q = ((((m0, m1), \<sigma>), u1), u2)"
    using rel by (cases q) (auto simp add: p)
  show "rel_spmf (=)
      ((case p of (xb, xc) \<Rightarrow> exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k)
        (case xb of (xb, xc) \<Rightarrow> (case xb of (m0, m1) \<Rightarrow> \<lambda>\<sigma>.
          if length m0 = n \<and> length m1 = n
          then lift_spmf (rand_iv_encrypt M k (if b then m0 else m1)) \<bind> (\<lambda>cipher. \<A>2 cipher \<sigma>)
          else lift_spmf coin_spmf) xc) xc) \<bind> (\<lambda>(guess, _). return_spmf (guess = b)))
      ((case q of (xb, xc) \<Rightarrow> exec_gpv (lr_oracle M len k b)
        (case xb of (x, xa) \<Rightarrow> (case x of (x, xa) \<Rightarrow> (case x of (m0, m1) \<Rightarrow> \<lambda>\<sigma> _.
          if length m0 = n \<and> length m1 = n
          then Pause (m0, m1) Done \<bind> case_option Fail
            (\<lambda>c. inline ftg_enc_callee (\<A>2 c \<sigma>) () \<bind> (\<lambda>(b', _). Done b'))
          else lift_spmf coin_spmf) xa) xa) xc) \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
  proof (cases "length m0 = n \<and> length m1 = n")
    case True
    hence le: "length m0 \<le> len" "length m0 = length m1" using assms(3) by auto
    let ?m = "if b then m0 else m1"
    have lhs: "exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k)
        (lift_spmf (rand_iv_encrypt M k ?m) \<bind> (\<lambda>cipher. \<A>2 cipher \<sigma>)) ()
      = rand_iv_encrypt M k ?m \<bind> (\<lambda>c. exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k)
          (\<A>2 c \<sigma>) ())"
      by (simp add: exec_gpv_bind)
    have rhs: "exec_gpv (lr_oracle M len k b) (Pause (m0, m1) Done \<bind> case_option Fail
          (\<lambda>c. inline ftg_enc_callee (\<A>2 c \<sigma>) () \<bind> (\<lambda>(b', _). Done b'))) ()
      = rand_iv_encrypt M k ?m \<bind> (\<lambda>c. exec_gpv (lr_oracle M len k b)
          (inline ftg_enc_callee (\<A>2 c \<sigma>) () \<bind> (\<lambda>(b', _). Done b')) ())"
      using le by (simp add: exec_gpv_bind lr_oracle_def rand_iv_encrypt_def
          map_spmf_conv_bind_spmf cong: if_cong)
    have step: "rel_spmf (=)
        (rand_iv_encrypt M k ?m \<bind> (\<lambda>c. exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k)
          (\<A>2 c \<sigma>) () \<bind> (\<lambda>(guess, _). return_spmf (guess = b))))
        (rand_iv_encrypt M k ?m \<bind> (\<lambda>c. exec_gpv (lr_oracle M len k b)
          (inline ftg_enc_callee (\<A>2 c \<sigma>) () \<bind> (\<lambda>(b', _). Done b')) ()
          \<bind> (\<lambda>(b', _). return_spmf (b' = b))))"
    proof (rule rel_spmf_bind_reflI)
      fix c
      show "rel_spmf (=)
        (exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k) (\<A>2 c \<sigma>) ()
          \<bind> (\<lambda>(guess, _). return_spmf (guess = b)))
        (exec_gpv (lr_oracle M len k b) (inline ftg_enc_callee (\<A>2 c \<sigma>) ()
          \<bind> (\<lambda>(b', _). Done b')) () \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
        by (simp only: exec_gpv_bind bind_spmf_assoc,
            rule rel_spmf_bindI[OF ftg_inline_exec_rel[OF assms(2)]], auto split: prod.splits)
    qed
    have uu: "u = ()" "u2 = ()" by simp_all
    show ?thesis
      unfolding p q prod.case if_P[OF True] uu lhs rhs bind_spmf_assoc by (rule step)
  next
    case False
    have uu: "u = ()" "u2 = ()" by simp_all
    show ?thesis
      unfolding p q prod.case if_not_P[OF False] uu
      by (simp add: spmf_rel_eq)
  qed
qed

text \<open>Left-or-right security implies find-then-guess security without loss
  \<^citep>\<open>BDJR97\<close>. The encryption oracle of the library accepts messages of every length, so the
  queries of the adversary are assumed to respect the bound @{text len} of the left-or-right
  oracle. Together with @{text ctr_ind_cpa} and @{text cbc_ind_cpa} this bounds the advantage
  against \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> in the game of the library.\<close>

theorem ind_cpa_ftg_le_lr:
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> ind_cpa_advantage M len (ftg_lr_reduction n (\<A>1, \<A>2))"
  by (simp add: ind_cpa.advantage_def ind_cpa_advantage_def ftg_game_eq[OF assms])

subsubsection \<open>IND-CCA of Encrypt-then-MAC\<close>

text \<open>Encrypt-then-MAC with a uniformly random initial value, as an encryption scheme of the
  library. Decryption first checks the predicate @{text V} on the initial value and the
  ciphertext, for instance the length of the ciphertext, and rejects what the MAC is not meant
  to authenticate.\<close>

definition etm_rand_encrypt :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> 'key \<times> 'key \<Rightarrow> block list \<Rightarrow>
    ('iv \<times> block list \<times> 't) spmf" where
  "etm_rand_encrypt M T ks m = map_spmf (\<lambda>iv. etm_encrypt M T ks iv m) (spmf_of_set UNIV)"

definition etm_checked_decrypt :: "('iv, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> 'key \<times> 'key \<Rightarrow>
    'iv \<times> block list \<times> 't \<Rightarrow> block list option" where
  "etm_checked_decrypt M T V ks = (\<lambda>(iv, c, tag).
     if V (iv, c) then etm_decrypt M T ks (iv, c, tag) else None)"

text \<open>The first reduction plays the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the composition and answers every
  decryption query with @{text None}. The second chooses the hidden bit, encrypts with its
  oracle and submits every decryption query as a forgery; the generic reduction from several
  guesses to one turns it into an adversary of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game.\<close>

definition etm_cca_cpa_reduction :: "nat \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow>
    ('iv, 't) etm_cpa_adversary" where
  "etm_cca_cpa_reduction n \<A> = map_gpv fst id (inline (\<lambda>(_ :: unit) q. case q of
     Inl (m1, m0) \<Rightarrow>
       if length m1 = n \<and> length m0 = n then Pause (m1, m0) (\<lambda>c. Done (Inl c, ()))
       else Done (Inl None, ())
   | Inr _ \<Rightarrow> Done (Inr None, ())) \<A> ())"

definition etm_cca_ctxts_reduction :: "nat \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow>
    (unit, block list + 'iv \<times> block list \<times> 't, ('iv \<times> block list \<times> 't) option + unit) gpv" where
  "etm_cca_ctxts_reduction n \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     _ \<leftarrow> inline (\<lambda>(_ :: unit) q. case q of
         Inl (m1, m0) \<Rightarrow>
           if length m1 = n \<and> length m0 = n then
             Pause (Inl (if b then m1 else m0))
               (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
           else Done (Inl None, ())
       | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ()))) \<A> ();
     Done ()
   }"

definition etm_cca_ctxt_reduction :: "nat \<Rightarrow> nat \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow> ('iv, 't) etm_forger" where
  "etm_cca_ctxt_reduction n q \<A> =
     guessing_many_one.reduction q (\<lambda>_ :: unit. etm_cca_ctxts_reduction n \<A>) ()"

text \<open>Auxiliary definitions and results for the proof. The oracle of the game of the library is
  the sum of its encryption and decryption oracle. The state of the oracle with the flag
  additionally records whether some decryption query is a valid forgery. The simulating oracle
  answers every decryption query with @{text None} and updates the flag in the same way. The two
  oracles are identical until the flag is set, which allows the application of the fundamental
  lemma of game playing. The game with the simulating oracle is the \<^latex>\<open>\texttt{IND-CPA}\<close> game
  of the first reduction as far as the guess is concerned, and the \<^latex>\<open>\texttt{INT-CTXT}\<close> game
  with several attempts of the second reduction as far as the flag is concerned.\<close>

definition etm_cca_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    'key \<times> 'key \<Rightarrow> bool \<Rightarrow>
    (block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option, ('iv \<times> block list \<times> 't) set) callee" where
  "etm_cca_oracle M T V n ks b =
     ind_cca.oracle_encrypt (etm_rand_encrypt M T) (\<lambda>m. length m = n) ks b
     \<oplus>\<^sub>O ind_cca.oracle_decrypt (etm_checked_decrypt M T V) ks"

definition etm_cca_flag_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    'key \<times> 'key \<Rightarrow> bool \<Rightarrow>
    (block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option,
      ('iv \<times> block list \<times> 't) set \<times> bool) callee" where
  "etm_cca_flag_oracle M T V n ks b = (\<lambda>(L, bad) q.
     map_spmf (\<lambda>(r, L'). (r, L', bad \<or> (case q of Inr c \<Rightarrow>
         c \<notin> L \<and> etm_checked_decrypt M T V ks c \<noteq> None | Inl _ \<Rightarrow> False)))
       (etm_cca_oracle M T V n ks b L q))"

definition etm_cca_sim_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    'key \<times> 'key \<Rightarrow> bool \<Rightarrow>
    (block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option,
      ('iv \<times> block list \<times> 't) set \<times> bool) callee" where
  "etm_cca_sim_oracle M T V n ks b = (\<lambda>(L, bad) q. case q of
     Inl _ \<Rightarrow> map_spmf (\<lambda>(r, L'). (r, L', bad)) (etm_cca_oracle M T V n ks b L q)
   | Inr c \<Rightarrow> return_spmf (Inr None, L, bad \<or>
       (c \<notin> L \<and> etm_checked_decrypt M T V ks c \<noteq> None)))"

definition etm_cca_joint_game ::
    "('key \<times> 'key \<Rightarrow> bool \<Rightarrow> (block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option,
      ('iv \<times> block list \<times> 't) set \<times> bool) callee) \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow> (bool \<times> bool) spmf" where
  "etm_cca_joint_game orc \<A> =
     bind_spmf (pair_spmf key_gen key_gen) (\<lambda>ks. bind_spmf coin_spmf (\<lambda>b.
       map_spmf (\<lambda>p. (b = fst p, snd (snd p))) (exec_gpv (orc ks b) \<A> ({}, False))))"

lemma exec_gpv_oracle_bisim_bad_trivial:
  assumes "X s1 s2" and "bad1 s1 = bad2 s2" and "\<I>_trivial \<I>"
    and "\<And>s1 s2 x. X s1 s2 \<Longrightarrow> rel_spmf (\<lambda>(a, s1') (b, s2').
      bad1 s1' = bad2 s2' \<and> (\<not> bad2 s2' \<longrightarrow> a = b \<and> X s1' s2')) (oracle1 s1 x) (oracle2 s2 x)"
    and "callee_invariant_on oracle1 bad1 \<I>" and "callee_invariant_on oracle2 bad2 \<I>"
    and "\<And>s1 x. bad1 s1 \<Longrightarrow> lossless_spmf (oracle1 s1 x)"
    and "\<And>s2 x. bad2 s2 \<Longrightarrow> lossless_spmf (oracle2 s2 x)"
    and "lossless_gpv \<I> gpv"
    and "\<And>s1. \<I> \<turnstile>c oracle1 s1 \<surd>" and "\<And>s2. \<I> \<turnstile>c oracle2 s2 \<surd>"
    and R: "\<And>a s1 b s2. \<lbrakk> bad1 s1 = bad2 s2; \<not> bad2 s2 \<Longrightarrow> a = b \<and> X s1 s2 \<rbrakk> \<Longrightarrow>
      R (a, s1) (b, s2)"
  shows "rel_spmf R (exec_gpv oracle1 gpv s1) (exec_gpv oracle2 gpv s2)"
proof (rule exec_gpv_oracle_bisim_bad[of bad2 s2 "\<lambda>_ _. True" s1 X bad1 oracle1 oracle2 \<I> gpv R])
  show "if bad2 s2 then True else X s1 s2" using assms(1) by simp
  show "bad1 s1 = bad2 s2" by (fact assms(2))
  show "\<And>s1 s2 x. X s1 s2 \<Longrightarrow> rel_spmf (\<lambda>(a, s1') (b, s2'). bad1 s1' = bad2 s2' \<and>
      (if bad2 s2' then True else a = b \<and> X s1' s2')) (oracle1 s1 x) (oracle2 s2 x)"
    by (rule rel_spmf_mono[OF assms(4)]) auto
  show "\<And>s2. bad2 s2 \<Longrightarrow> callee_invariant_on oracle1 (\<lambda>s1. bad1 s1 \<and> True) \<I>" using assms(5) by simp
  show "\<And>s1. bad1 s1 \<Longrightarrow> callee_invariant_on oracle2 (\<lambda>s2. bad2 s2 \<and> True) \<I>" using assms(6) by simp
  show "\<I> \<turnstile>g gpv \<surd>" using assms(3) by simp
qed (use assms in auto)

lemma lossless_etm_rand_encrypt [simp]:
  "lossless_spmf (etm_rand_encrypt (M :: ('iv::finite, block) block_mode) T ks m)"
  by (simp add: etm_rand_encrypt_def)

lemma WT_etm_cca_oracle: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_oracle M T V n ks b L \<surd>"
proof (rule WT_calleeI)
  fix q r L'
  assume "(r, L') \<in> set_spmf (etm_cca_oracle M T V n ks b L q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    by (cases q) (auto simp add: etm_cca_oracle_def ind_cca.oracle_encrypt_def
        ind_cca.oracle_decrypt_def split: if_split_asm bool.split_asm)
qed

lemma etm_cca_flag_sim_exec:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = snd s2 \<and> (\<not> snd s2 \<longrightarrow> a = c))
      (exec_gpv (etm_cca_flag_oracle M T V n ks b) \<A> ({}, False))
      (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))"
proof -
  have wt_flag: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_flag_oracle M T V n ks b s \<surd>" for s
  proof (rule WT_calleeI)
    fix q r s'
    assume "(r, s') \<in> set_spmf (etm_cca_flag_oracle M T V n ks b s q)"
    thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
      using WT_calleeD[OF WT_etm_cca_oracle[of M T V n ks b "fst s"], of _ _ q]
      by (cases s; cases q) (auto simp add: etm_cca_flag_oracle_def)
  qed
  have wt_sim: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_sim_oracle M T V n ks b s \<surd>" for s
  proof (rule WT_calleeI)
    fix q r s'
    assume "(r, s') \<in> set_spmf (etm_cca_sim_oracle M T V n ks b s q)"
    thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
      using WT_calleeD[OF WT_etm_cca_oracle[of M T V n ks b "fst s"], of _ _ q]
      by (cases s; cases q) (auto simp add: etm_cca_sim_oracle_def)
  qed
  have flag_inv: "callee_invariant_on (etm_cca_flag_oracle M T V n ks b) snd
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales)
      (use wt_flag in \<open>auto simp add: etm_cca_flag_oracle_def split: prod.split_asm\<close>)
  have sim_inv: "callee_invariant_on (etm_cca_sim_oracle M T V n ks b) snd
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales)
      (use wt_sim in \<open>auto simp add: etm_cca_sim_oracle_def split: sum.split_asm prod.split_asm\<close>)
  show ?thesis
  proof (rule exec_gpv_oracle_bisim_bad_trivial[where X = "(=)" and \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full",
        OF refl refl _ _ flag_inv sim_inv _ _ assms wt_flag wt_sim])
    fix s1 s2 :: "('iv \<times> block list \<times> 't) set \<times> bool" and x
    assume "s1 = s2"
    thus "rel_spmf (\<lambda>(a, s1') (c, s2'). snd s1' = snd s2' \<and> (\<not> snd s2' \<longrightarrow> a = c \<and> s1' = s2'))
      (etm_cca_flag_oracle M T V n ks b s1 x) (etm_cca_sim_oracle M T V n ks b s2 x)"
      by (cases s2; cases x)
        (auto simp add: etm_cca_flag_oracle_def etm_cca_sim_oracle_def etm_cca_oracle_def
          ind_cca.oracle_encrypt_def ind_cca.oracle_decrypt_def split_def intro!: rel_spmf_reflI)
  qed (auto simp add: etm_cca_flag_oracle_def etm_cca_sim_oracle_def etm_cca_oracle_def
        ind_cca.oracle_encrypt_def ind_cca.oracle_decrypt_def
        split: prod.split sum.split bool.split)
qed

lemma etm_cca_flag_sim_rel:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(w1, bad1) (w2, bad2). bad1 = bad2 \<and> (\<not> bad2 \<longrightarrow> w1 = w2))
    (etm_cca_joint_game (etm_cca_flag_oracle M T V n) \<A>)
    (etm_cca_joint_game (etm_cca_sim_oracle M T V n) \<A>)"
  unfolding etm_cca_joint_game_def
proof (intro rel_spmf_bind_reflI)
  fix ks b
  show "rel_spmf (\<lambda>(w1, bad1) (w2, bad2). bad1 = bad2 \<and> (\<not> bad2 \<longrightarrow> w1 = w2))
      (map_spmf (\<lambda>p. (b = fst p, snd (snd p)))
        (exec_gpv (etm_cca_flag_oracle M T V n ks b) \<A> ({}, False)))
      (map_spmf (\<lambda>p. (b = fst p, snd (snd p)))
        (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False)))"
    using etm_cca_flag_sim_exec[OF assms, of M T V n ks b]
    by (simp add: spmf_rel_map) (erule rel_spmf_mono; auto simp add: split_def)
qed

lemma etm_cca_flag_exec_proj:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "map_spmf (apsnd fst) (exec_gpv (etm_cca_flag_oracle M T V n ks b) \<A> (s, bad))
    = exec_gpv (etm_cca_oracle M T V n ks b) \<A> s"
proof -
  have wt_flag: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_flag_oracle M T V n ks b s \<surd>" for s
  proof (rule WT_calleeI)
    fix q r s'
    assume "(r, s') \<in> set_spmf (etm_cca_flag_oracle M T V n ks b s q)"
    thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
      using WT_calleeD[OF WT_etm_cca_oracle[of M T V n ks b "fst s"], of _ _ q]
      by (cases s; cases q) (auto simp add: etm_cca_flag_oracle_def)
  qed
  have flag_inv: "callee_invariant_on (etm_cca_flag_oracle M T V n ks b) (\<lambda>_. False)
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales) (use wt_flag in auto)
  have orc_inv: "callee_invariant_on (etm_cca_oracle M T V n ks b) (\<lambda>_. False)
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales) (use WT_etm_cca_oracle in auto)
  have "rel_spmf (\<lambda>(a, s1) (c, s2). a = c \<and> s2 = fst s1)
      (exec_gpv (etm_cca_flag_oracle M T V n ks b) \<A> (s, bad))
      (exec_gpv (etm_cca_oracle M T V n ks b) \<A> s)"
    by (rule exec_gpv_oracle_bisim_bad_trivial[where X = "\<lambda>s1 s2. s2 = fst s1"
          and \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full", OF _ _ _ _ flag_inv orc_inv _ _ assms wt_flag
          WT_etm_cca_oracle])
      (auto simp add: etm_cca_flag_oracle_def split_def spmf_rel_map intro!: rel_spmf_reflI)
  hence "rel_spmf (=) (map_spmf (apsnd fst)
        (exec_gpv (etm_cca_flag_oracle M T V n ks b) \<A> (s, bad)))
      (exec_gpv (etm_cca_oracle M T V n ks b) \<A> s)"
    by (simp add: spmf_rel_map split_def) (erule rel_spmf_mono; auto)
  thus ?thesis by (simp add: spmf_rel_eq)
qed

lemma etm_ind_cca_game_eq_flag:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "ind_cca.game (pair_spmf key_gen key_gen) (etm_rand_encrypt M T) (etm_checked_decrypt M T V)
      (\<lambda>m. length m = n) \<A>
    = map_spmf fst (etm_cca_joint_game (etm_cca_flag_oracle M T V n) \<A>)"
proof -
  have "\<And>ks b. exec_gpv (etm_cca_oracle M T V n ks b) \<A> {}
    = map_spmf (apsnd fst) (exec_gpv (etm_cca_flag_oracle M T V n ks b) \<A> ({}, False))"
    by (rule etm_cca_flag_exec_proj[OF assms, symmetric])
  thus ?thesis
    by (simp add: ind_cca.game_def etm_cca_oracle_def[symmetric] etm_cca_joint_game_def
        map_spmf_conv_bind_spmf bind_map_spmf o_def split_def)
qed

definition etm_cca_cpa_callee :: "nat \<Rightarrow> unit \<Rightarrow> block list \<times> block list + 'iv \<times> block list \<times> 't \<Rightarrow>
    ((('iv \<times> block list \<times> 't) option + block list option) \<times> unit,
      block list \<times> block list, ('iv \<times> block list \<times> 't) option) gpv" where
  "etm_cca_cpa_callee n = (\<lambda>(_ :: unit) q. case q of
     Inl (m1, m0) \<Rightarrow>
       if length m1 = n \<and> length m0 = n then Pause (m1, m0) (\<lambda>c. Done (Inl c, ()))
       else Done (Inl None, ())
   | Inr _ \<Rightarrow> Done (Inr None, ()))"

lemma etm_cca_cpa_reduction_eq:
  "etm_cca_cpa_reduction n \<A> = map_gpv fst id (inline (etm_cca_cpa_callee n) \<A> ())"
  by (simp add: etm_cca_cpa_reduction_def etm_cca_cpa_callee_def)

definition etm_cca_cpa_inline_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> nat \<Rightarrow> 'key \<times> 'key \<Rightarrow> bool \<Rightarrow>
    unit \<times> unit \<Rightarrow> block list \<times> block list + 'iv \<times> block list \<times> 't \<Rightarrow>
    ((('iv \<times> block list \<times> 't) option + block list option) \<times> unit \<times> unit) spmf" where
  "etm_cca_cpa_inline_oracle M T n ks b = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
     (exec_gpv (etm_lr_oracle M T n ks b) (etm_cca_cpa_callee n s' y) s))"

lemma etm_cca_sim_oracle_cpa:
  "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c)
    (etm_cca_sim_oracle M T V n ks b s x) (etm_cca_cpa_inline_oracle M T n ks b t x)"
  by (cases s; cases t; cases x)
    (auto simp add: etm_cca_sim_oracle_def etm_cca_oracle_def ind_cca.oracle_encrypt_def
      etm_cca_cpa_inline_oracle_def etm_cca_cpa_callee_def etm_lr_oracle_def etm_rand_encrypt_def
      map_spmf_conv_bind_spmf split_def intro!: rel_spmf_reflI rel_spmf_bindI[where R = "(=)"])

lemma WT_etm_cca_cpa_inline_oracle:
  "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_cpa_inline_oracle M T n ks b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (etm_cca_cpa_inline_oracle M T n ks b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    by (cases s; cases q)
      (auto simp add: etm_cca_cpa_inline_oracle_def etm_cca_cpa_callee_def etm_lr_oracle_def
        split: if_split_asm)
qed

lemma etm_cca_sim_exec_cpa:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (c, s2). a = c)
    (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))
    (exec_gpv (etm_lr_oracle M T n ks b) (etm_cca_cpa_reduction n \<A>) ())"
proof -
  have wt_sim: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_sim_oracle M T V n ks b s \<surd>" for s
  proof (rule WT_calleeI)
    fix q r s'
    assume "(r, s') \<in> set_spmf (etm_cca_sim_oracle M T V n ks b s q)"
    thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
      using WT_calleeD[OF WT_etm_cca_oracle[of M T V n ks b "fst s"], of _ _ q]
      by (cases s; cases q) (auto simp add: etm_cca_sim_oracle_def)
  qed
  have sim_inv: "callee_invariant_on (etm_cca_sim_oracle M T V n ks b) (\<lambda>_. False)
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales) (use wt_sim in auto)
  have o2_inv: "callee_invariant_on (etm_cca_cpa_inline_oracle M T n ks b) (\<lambda>_. False)
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales) (use WT_etm_cca_cpa_inline_oracle in auto)
  have "rel_spmf (\<lambda>(a, s1) (c, s2). a = c)
    (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))
    (exec_gpv (etm_cca_cpa_inline_oracle M T n ks b) \<A> ((), ()))"
    by (rule exec_gpv_oracle_bisim_bad_trivial[where X = "\<lambda>_ _. True"
          and \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full", OF _ _ _ _ sim_inv o2_inv _ _ assms wt_sim
          WT_etm_cca_cpa_inline_oracle])
      (auto simp add: etm_cca_sim_oracle_cpa)
  thus ?thesis
    unfolding etm_cca_cpa_reduction_eq exec_gpv_map_gpv_id exec_gpv_inline
      etm_cca_cpa_inline_oracle_def[symmetric] spmf_rel_map
    by (rule rel_spmf_mono) (auto simp add: split_def)
qed

lemma etm_cca_joint_sim_eq_cpa:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "map_spmf fst (etm_cca_joint_game (etm_cca_sim_oracle M T V n) \<A>)
    = bind_spmf (pair_spmf key_gen key_gen) (\<lambda>ks. bind_spmf coin_spmf (\<lambda>b.
        map_spmf (\<lambda>x. fst x = b) (exec_gpv (etm_lr_oracle M T n ks b)
          (etm_cca_cpa_reduction n \<A>) ())))"
proof -
  have "\<And>ks b. map_spmf (\<lambda>p. b = fst p)
        (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))
    = map_spmf (\<lambda>x. fst x = b)
        (exec_gpv (etm_lr_oracle M T n ks b) (etm_cca_cpa_reduction n \<A>) ())"
  proof -
    fix ks b
    have "rel_spmf (=)
      (map_spmf (\<lambda>p. b = fst p) (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False)))
      (map_spmf (\<lambda>x. fst x = b) (exec_gpv (etm_lr_oracle M T n ks b)
        (etm_cca_cpa_reduction n \<A>) ()))"
      using etm_cca_sim_exec_cpa[OF assms, of M T V n ks b]
      by (simp add: spmf_rel_map) (erule rel_spmf_mono; auto simp add: split_def)
    thus "map_spmf (\<lambda>p. b = fst p) (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))
      = map_spmf (\<lambda>x. fst x = b) (exec_gpv (etm_lr_oracle M T n ks b)
        (etm_cca_cpa_reduction n \<A>) ())"
      by (simp add: spmf_rel_eq)
  qed
  thus ?thesis
    by (simp add: etm_cca_joint_game_def map_spmf_conv_bind_spmf bind_map_spmf o_def split_def)
qed

definition etm_verify_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    'key \<times> 'key \<Rightarrow> (block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + unit, bool \<times> ('iv \<times> block list \<times> 't) set) callee" where
  "etm_verify_oracle M T V n ks = (\<lambda>(w, L) q. case q of
     Inl m \<Rightarrow> map_spmf (\<lambda>(c, L'). (Inl c, (w, L'))) (etm_enc_oracle M T n ks L m)
   | Inr (iv, c, tag) \<Rightarrow> return_spmf (Inr (), (w \<or> (V (iv, c) \<and> (iv, c, tag) \<notin> L \<and>
       etm_decrypt M T ks (iv, c, tag) \<noteq> None), L)))"

definition etm_int_ctxts_game :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    (unit, block list + 'iv \<times> block list \<times> 't, ('iv \<times> block list \<times> 't) option + unit) gpv \<Rightarrow>
    bool spmf" where
  "etm_int_ctxts_game M T V n \<A> = bind_spmf (pair_spmf key_gen key_gen) (\<lambda>ks.
     map_spmf (\<lambda>p. fst (snd p)) (exec_gpv (etm_verify_oracle M T V n ks) \<A> (False, {})))"

definition etm_int_ctxts_advantage :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    (unit, block list + 'iv \<times> block list \<times> 't, ('iv \<times> block list \<times> 't) option + unit) gpv \<Rightarrow>
    real" where
  "etm_int_ctxts_advantage M T V n \<A> = spmf (etm_int_ctxts_game M T V n \<A>) True"

definition etm_cca_ctxts_callee :: "nat \<Rightarrow> bool \<Rightarrow> unit \<Rightarrow>
    block list \<times> block list + 'iv \<times> block list \<times> 't \<Rightarrow>
    ((('iv \<times> block list \<times> 't) option + block list option) \<times> unit,
      block list + 'iv \<times> block list \<times> 't, ('iv \<times> block list \<times> 't) option + unit) gpv" where
  "etm_cca_ctxts_callee n b = (\<lambda>(_ :: unit) q. case q of
     Inl (m1, m0) \<Rightarrow>
       if length m1 = n \<and> length m0 = n then
         Pause (Inl (if b then m1 else m0))
           (\<lambda>r. Done (Inl (case r of Inl c \<Rightarrow> c | Inr _ \<Rightarrow> None), ()))
       else Done (Inl None, ())
   | Inr f \<Rightarrow> Pause (Inr f) (\<lambda>_. Done (Inr None, ())))"

lemma etm_cca_ctxts_reduction_eq:
  "etm_cca_ctxts_reduction n \<A> = lift_spmf coin_spmf \<bind> (\<lambda>b.
     inline (etm_cca_ctxts_callee n b) \<A> () \<bind> (\<lambda>_. Done ()))"
  by (simp add: etm_cca_ctxts_reduction_def etm_cca_ctxts_callee_def)

definition etm_cca_ctxts_inline_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    'key \<times> 'key \<Rightarrow> bool \<Rightarrow> unit \<times> bool \<times> ('iv \<times> block list \<times> 't) set \<Rightarrow>
    block list \<times> block list + 'iv \<times> block list \<times> 't \<Rightarrow>
    ((('iv \<times> block list \<times> 't) option + block list option) \<times> unit \<times> bool \<times>
      ('iv \<times> block list \<times> 't) set) spmf" where
  "etm_cca_ctxts_inline_oracle M T V n ks b = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
     (exec_gpv (etm_verify_oracle M T V n ks) (etm_cca_ctxts_callee n b s' y) s))"

lemma etm_cca_sim_oracle_ctxts:
  "rel_spmf (\<lambda>(a, s1') (c, s2'). a = c \<and> snd s1' = fst (snd s2') \<and> fst s1' = snd (snd s2'))
    (etm_cca_sim_oracle M T V n ks b (L, bad) x)
    (etm_cca_ctxts_inline_oracle M T V n ks b ((), bad, L) x)"
  by (cases x)
    (auto simp add: etm_cca_sim_oracle_def etm_cca_oracle_def ind_cca.oracle_encrypt_def
      etm_cca_ctxts_inline_oracle_def etm_cca_ctxts_callee_def etm_verify_oracle_def
      etm_enc_oracle_def etm_checked_decrypt_def etm_rand_encrypt_def Let_def
      map_spmf_conv_bind_spmf split_def split: if_split
      intro!: rel_spmf_reflI rel_spmf_bindI[where R = "(=)"])

lemma WT_etm_cca_ctxts_inline_oracle:
  "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_ctxts_inline_oracle M T V n ks b s \<surd>"
proof (rule WT_calleeI)
  fix q r s'
  assume "(r, s') \<in> set_spmf (etm_cca_ctxts_inline_oracle M T V n ks b s q)"
  thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
    by (cases s; cases q)
      (auto simp add: etm_cca_ctxts_inline_oracle_def etm_cca_ctxts_callee_def
        etm_verify_oracle_def etm_enc_oracle_def Let_def split_def split: if_split_asm)
qed

lemma etm_cca_sim_exec_ctxts:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "map_spmf (\<lambda>p. snd (snd p)) (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))
    = map_spmf (\<lambda>p. fst (snd (snd p)))
        (exec_gpv (etm_cca_ctxts_inline_oracle M T V n ks b) \<A> ((), False, {}))"
proof -
  have wt_sim: "\<I>_full \<oplus>\<^sub>\<I> \<I>_full \<turnstile>c etm_cca_sim_oracle M T V n ks b s \<surd>" for s
  proof (rule WT_calleeI)
    fix q r s'
    assume "(r, s') \<in> set_spmf (etm_cca_sim_oracle M T V n ks b s q)"
    thus "r \<in> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q"
      using WT_calleeD[OF WT_etm_cca_oracle[of M T V n ks b "fst s"], of _ _ q]
      by (cases s; cases q) (auto simp add: etm_cca_sim_oracle_def)
  qed
  have sim_inv: "callee_invariant_on (etm_cca_sim_oracle M T V n ks b) (\<lambda>_. False)
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales) (use wt_sim in auto)
  have o2_inv: "callee_invariant_on (etm_cca_ctxts_inline_oracle M T V n ks b) (\<lambda>_. False)
      (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)"
    by (unfold_locales) (use WT_etm_cca_ctxts_inline_oracle in auto)
  have rel: "rel_spmf (\<lambda>(a, s1) (c, s2). snd s1 = fst (snd s2))
    (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False))
    (exec_gpv (etm_cca_ctxts_inline_oracle M T V n ks b) \<A> ((), False, {}))"
    by (rule exec_gpv_oracle_bisim_bad_trivial[where
          X = "\<lambda>s1 s2. snd s1 = fst (snd s2) \<and> fst s1 = snd (snd s2)"
          and \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full", OF _ _ _ _ sim_inv o2_inv _ _ assms wt_sim
          WT_etm_cca_ctxts_inline_oracle])
      (auto simp add: etm_cca_sim_oracle_ctxts[where bad = True]
        etm_cca_sim_oracle_ctxts[where bad = False] split: prod.split)
  have "rel_spmf (=) (map_spmf (\<lambda>p. snd (snd p))
        (exec_gpv (etm_cca_sim_oracle M T V n ks b) \<A> ({}, False)))
      (map_spmf (\<lambda>p. fst (snd (snd p)))
        (exec_gpv (etm_cca_ctxts_inline_oracle M T V n ks b) \<A> ((), False, {})))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF rel]) (auto simp add: split_def)
  thus ?thesis by (simp add: spmf_rel_eq)
qed

lemma etm_cca_ctxts_reduction_exec:
  "map_spmf (\<lambda>p. fst (snd p)) (exec_gpv (etm_verify_oracle M T V n ks)
      (etm_cca_ctxts_reduction n \<A>) (False, {}))
    = coin_spmf \<bind> (\<lambda>b. map_spmf (\<lambda>p. fst (snd (snd p)))
        (exec_gpv (etm_cca_ctxts_inline_oracle M T V n ks b) \<A> ((), False, {})))"
  unfolding etm_cca_ctxts_reduction_eq
  by (simp only: exec_gpv_bind exec_gpv_lift_spmf exec_gpv_inline
      etm_cca_ctxts_inline_oracle_def[symmetric])
    (simp add: map_spmf_conv_bind_spmf split_def)

lemma etm_cca_joint_sim_eq_ctxts:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "map_spmf snd (etm_cca_joint_game (etm_cca_sim_oracle M T V n) \<A>)
    = etm_int_ctxts_game M T V n (etm_cca_ctxts_reduction n \<A>)"
  unfolding etm_cca_joint_game_def etm_int_ctxts_game_def etm_cca_ctxts_reduction_exec
  by (simp add: map_spmf_conv_bind_spmf bind_map_spmf o_def split_def
      etm_cca_sim_exec_ctxts[OF assms, unfolded map_spmf_conv_bind_spmf o_def split_def])

lemma etm_ind_cca_le_cpa_ctxts:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    \<le> etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
      + etm_int_ctxts_advantage M T V n (etm_cca_ctxts_reduction n \<A>)"
proof -
  let ?p = "etm_cca_joint_game (etm_cca_flag_oracle M T V n) \<A>"
  let ?q = "etm_cca_joint_game (etm_cca_sim_oracle M T V n) \<A>"
  have rel: "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y)) ?p ?q"
    by (rule rel_spmf_mono[OF etm_cca_flag_sim_rel[OF assms]]) auto
  have bad_eq: "map_spmf snd ?p = map_spmf snd ?q"
  proof -
    have "rel_spmf (=) (map_spmf snd ?p) (map_spmf snd ?q)"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF rel]) auto
    thus ?thesis by (simp add: spmf_rel_eq)
  qed
  have fl: "\<bar>measure (measure_spmf ?p) {x. fst x} - measure (measure_spmf ?q) {y. fst y}\<bar>
      \<le> measure (measure_spmf ?p) {x. snd x}"
    by (rule fundamental_lemma[where ?bad2.0 = snd]) (use rel in auto)
  have cca: "spmf (ind_cca.game (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
        (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>) True
      = measure (measure_spmf ?p) {x. fst x}"
    by (simp add: etm_ind_cca_game_eq_flag[OF assms] spmf_conv_measure_spmf measure_map_spmf
        vimage_def)
  have cpa: "etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
      = \<bar>spmf (map_spmf fst ?q) True - 1 / 2\<bar>"
    unfolding etm_cca_joint_sim_eq_cpa[OF assms] etm_ind_cpa_advantage_def
    by (simp add: map_spmf_conv_bind_spmf split_def o_def)
  have bad: "etm_int_ctxts_advantage M T V n (etm_cca_ctxts_reduction n \<A>)
      = measure (measure_spmf ?p) {x. snd x}"
  proof -
    have "etm_int_ctxts_advantage M T V n (etm_cca_ctxts_reduction n \<A>)
        = spmf (map_spmf snd ?q) True"
      by (simp add: etm_int_ctxts_advantage_def etm_cca_joint_sim_eq_ctxts[OF assms])
    also have "\<dots> = spmf (map_spmf snd ?p) True" by (simp add: bad_eq)
    also have "\<dots> = measure (measure_spmf ?p) {x. snd x}"
      by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
    finally show ?thesis .
  qed
  have cpa_q: "spmf (map_spmf fst ?q) True = measure (measure_spmf ?q) {y. fst y}"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  show ?thesis
    using fl cca cpa bad cpa_q by (simp add: ind_cca.advantage_def)
qed

text \<open>The instance of @{thm [source] guessing_many_one.many_single_reduction} uses the state of the
  encryption oracle of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game. The oracle of the game with several
  forgery attempts is the sum of this oracle and the evaluation of a forgery, whose result is
  accumulated in the flag. The game with several attempts is the experiment against
  @{const etm_verify_oracle}: the adversary wins if some forgery is valid at the time of its
  query.\<close>

definition etm_forgery_eval :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow>
    'key \<times> 'key \<Rightarrow> unit \<Rightarrow> ('iv \<times> block list \<times> 't) set \<Rightarrow> 'iv \<times> block list \<times> 't \<Rightarrow>
    bool spmf" where
  "etm_forgery_eval M T V ks = (\<lambda>_ L (iv, c, tag).
     return_spmf (V (iv, c) \<and> (iv, c, tag) \<notin> L \<and> etm_decrypt M T ks (iv, c, tag) \<noteq> None))"

lemma etm_verify_oracle_eq_plus:
  "etm_verify_oracle M T V n ks = (\<dagger>(etm_enc_oracle M T n ks) \<oplus>\<^sub>O
     guessing_many_one.eval_oracle (etm_forgery_eval M T V) ks ())"
  by (intro ext)
    (auto simp add: etm_verify_oracle_def guessing_many_one.eval_oracle_def
      etm_forgery_eval_def extend_state_oracle_def plus_oracle_def map_spmf_conv_bind_spmf
      split: sum.split prod.split intro!: bind_spmf_cong)

text \<open>Several forgery attempts reduce to one (an instance of
  @{thm [source] guessing_many_one.many_single_reduction}).\<close>

lemma etm_int_ctxts_le_ctxt:
  fixes M :: "('iv::finite, block) block_mode" and T :: "(block, 'iv \<times> block list, 't) mac_mode"
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> q"
  shows "etm_int_ctxts_advantage M T V n \<A>
    \<le> q * etm_int_ctxt_advantage M T V n (guessing_many_one.reduction q (\<lambda>_ :: unit. \<A>) ())"
proof -
  define init :: "(('key \<times> 'key) \<times> unit \<times> ('iv \<times> block list \<times> 't) set) spmf"
    where "init = map_spmf (\<lambda>ks. (ks, (), {})) (pair_spmf key_gen key_gen)"
  interpret guessing_many_one init "etm_enc_oracle M T n" "etm_forgery_eval M T V" .
  have multi: "game_multi (\<lambda>_. \<A>) = etm_int_ctxts_game M T V n \<A>"
    unfolding game_multi_def
    by (simp add: init_def etm_int_ctxts_game_def map_spmf_conv_bind_spmf
        etm_verify_oracle_eq_plus split_def)
  have single: "game_single f = bind_spmf (pair_spmf key_gen key_gen) (\<lambda>ks.
      bind_spmf (exec_gpv (etm_enc_oracle M T n ks) (f ()) {}) (\<lambda>p.
        etm_forgery_eval M T V ks () (snd p) (fst p)))" for f
    unfolding game_single_def
    by (simp add: init_def map_spmf_conv_bind_spmf split_def)
  have lossless_enc: "lossless_spmf (etm_enc_oracle M T n k s x)" for k s x
    by (simp add: etm_enc_oracle_def)
  have lossless_eval: "lossless_spmf (etm_forgery_eval M T V k c s g)" for k c s g
    by (cases g) (simp add: etm_forgery_eval_def)
  have "advantage_multi (\<lambda>_. \<A>) \<le> advantage_single (reduction q (\<lambda>_. \<A>)) * q"
    by (rule many_single_reduction) (use assms lossless_enc lossless_eval in auto)
  thus ?thesis
    by (simp add: advantage_multi_def advantage_single_def multi single
        etm_int_ctxts_advantage_def etm_int_ctxt_advantage_def etm_forgery_eval_def
        map_spmf_conv_bind_spmf split_def mult.commute)
qed

text \<open>A bound on a gpv followed by a computation without queries is a bound on the composition,
  and @{const inline} multiplies the bound on the adversary with the bound on the oracle.\<close>

lemma etm_bound_bind_Done:
  assumes "interaction_bounded_by P g n"
  shows "interaction_bounded_by P (g \<bind> (\<lambda>_. Done ())) n"
proof -
  have "interaction_bounded_by P (g \<bind> (\<lambda>_. Done ())) (n + (SUP x\<in>results'_gpv g. 0))"
    by (rule interaction_bounded_by_bindI[OF assms, where m = "\<lambda>_. 0"]) simp
  moreover have "(SUP x\<in>results'_gpv g. (0 :: enat)) = 0"
    by (rule antisym) (auto intro: SUP_least)
  ultimately show ?thesis by simp
qed

lemma interaction_bounded_by_etm_cca_ctxts_reduction:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Not \<circ> isl) (etm_cca_ctxts_reduction n \<A>) q"
  unfolding etm_cca_ctxts_reduction_eq
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix b :: bool
  have inl: "interaction_bounded_by (Not \<circ> isl) (inline (etm_cca_ctxts_callee n b) \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: etm_cca_ctxts_callee_def split: sum.split prod.split)
  show "interaction_bounded_by (Not \<circ> isl) (inline (etm_cca_ctxts_callee n b) \<A> ()
      \<bind> (\<lambda>_. Done ())) q"
    using etm_bound_bind_Done[OF inl] by simp
qed

text \<open>If the adversary makes at most @{text q} decryption queries, its advantage in the
  \<^latex>\<open>\texttt{IND-CCA}\<close> game of the library is at most the \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of the
  first reduction plus @{text q} times the \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of the second
  \<^citep>\<open>\<open>Theorem 3.1\<close> in BN00\<close>. With @{text etm_ind_cpa} and @{text etm_int_ctxt}, these are bounded
  by the \<^latex>\<open>\texttt{IND-CPA}\<close> advantage against the mode and the unforgeability of the MAC.\<close>

theorem etm_ind_cca:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> q"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    \<le> etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
      + q * etm_int_ctxt_advantage M T V n (etm_cca_ctxt_reduction n q \<A>)"
proof -
  have step1: "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    \<le> etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
      + etm_int_ctxts_advantage M T V n (etm_cca_ctxts_reduction n \<A>)"
    by (rule etm_ind_cca_le_cpa_ctxts[OF assms(2)])
  have step2: "etm_int_ctxts_advantage M T V n (etm_cca_ctxts_reduction n \<A>)
    \<le> q * etm_int_ctxt_advantage M T V n (etm_cca_ctxt_reduction n q \<A>)"
    unfolding etm_cca_ctxt_reduction_def
    by (rule etm_int_ctxts_le_ctxt[OF interaction_bounded_by_etm_cca_ctxts_reduction[OF assms(1)]])
  from step1 step2 show ?thesis by linarith
qed

end

end
