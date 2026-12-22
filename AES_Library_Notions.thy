subsection \<open>Results in the Games of the Library\<close>

text \<open>\<^latex>\<open>\label{sec:library-notions}\<close>This subsection relates the games of this document to two
  games of the library \<^latex>\<open>\texttt{Game\_Based\_Crypto}\<close> of game-based proofs in CryptHOL
  \<^citep>\<open>LSB17\<close>. The first game is the find-then-guess \<^latex>\<open>\texttt{IND-CPA}\<close> game (theory
  @{text IND_CPA}). The second game is the left-or-right \<^latex>\<open>\texttt{IND-CCA}\<close> game for
  symmetric encryption (theory @{text IND_CCA2_sym}). The library defines these games
  independently of this document.

  The games of the library differ from the games of this document in three respects:
    \<^item> The encryption scheme of the library is probabilistic. It has no explicit initial value.
    \<^item> The \<^latex>\<open>\texttt{IND-CPA}\<close> game of the library is a find-then-guess game. The adversary has
      an encryption oracle for single messages and no left-or-right oracle. It has two parts. The
      first part returns two messages and a state. The second part gets the state and one
      challenge ciphertext, which is the encryption of one of the two messages. Then it returns a
      guess.
    \<^item> The library has no bound on the length of a message. It checks a message with a predicate
      on that message alone.

  This predicate cannot compare the lengths of two messages. Therefore the statements below use
  the predicate that accepts the messages of exactly @{text n} blocks. In the find-then-guess
  statement, this predicate applies to the two challenge messages. In the
  \<^latex>\<open>\texttt{IND-CCA}\<close> statement, it applies to all messages.

  The first part of this subsection reduces the find-then-guess game to the left-or-right game
  without loss in the advantage. The second part instantiates the composition step of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close> for the Encrypt-then-MAC composition. Its result
  is in the \<^latex>\<open>\texttt{IND-CCA}\<close> game of the library. The pseudo-random function and the random
  permutation of \<^latex>\<open>Section~\ref{sec:prf}\<close> are already the notions of the library.\<close>

theory AES_Library_Notions
  imports
    AES_CCA_Composition
    AES_CTR_IND_CPA
    AES_CBC_IND_CPA
    Game_Based_Crypto.IND_CPA
    Game_Based_Crypto.IND_CCA2_sym
begin \<comment> \<open>begin-theory \<open>AES_Library_Notions\<close>\<close>

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

subsubsection \<open>Find-then-Guess IND-CPA\<close>

text \<open>A confidentiality mode with a uniformly random initial value is a probabilistic
  encryption scheme in the sense of the library.\<close>

definition rand_iv_encrypt :: "('iv::finite, block) block_mode \<Rightarrow> 'key \<Rightarrow> block list \<Rightarrow>
    ('iv \<times> block list) spmf" where
  "rand_iv_encrypt M k m =
     map_spmf (\<lambda>iv. (iv, mode_encrypt M (cipher k) iv m)) (spmf_of_set UNIV)"

text \<open>The reduction answers an encryption query for @{text m} with the left-or-right query
  @{text "(m, m)"} and passes the challenge on as it is. The left-or-right oracle answers
  @{text None} only for a query that is not admissible. The theorem below assumes that the
  adversary makes no such query.

  Therefore the reduction takes the ciphertext out of each answer with the function @{const the}.
  For the answer @{text None}, this function returns an arbitrary value. This case does not occur
  under the assumption of the theorem. The reduction terminates for every answer.\<close>

definition ftg_enc_callee :: "unit \<Rightarrow> block list \<Rightarrow>
    (('iv \<times> block list) \<times> unit, block list \<times> block list, ('iv \<times> block list) option) gpv" where
  "ftg_enc_callee = (\<lambda>_ m. Pause (m, m) (\<lambda>r. Done (the r, ())))"

definition ftg_lr_reduction :: "nat \<Rightarrow>
    ((block list \<times> block list) \<times> 's, block list, 'iv \<times> block list) gpv \<times>
      ('iv \<times> block list \<Rightarrow> 's \<Rightarrow> (bool, block list, 'iv \<times> block list) gpv) \<Rightarrow>
    'iv cpa_adversary" where
  "ftg_lr_reduction n = (\<lambda>(\<A>1, \<A>2). do {
     (((m0, m1), \<sigma>), _) \<leftarrow> inline ftg_enc_callee \<A>1 ();
     if length m0 = n \<and> length m1 = n then do {
       r \<leftarrow> Pause (m0, m1) Done;
       (b', _) \<leftarrow> inline ftg_enc_callee (\<A>2 (the r) \<sigma>) ();
       Done b'
     } else lift_spmf coin_spmf
   })"

text \<open>The next lemmas are auxiliary results for the reduction. Let two oracles agree on the
  queries that an interface admits, and let both give only answers that the interface admits.
  Then they give related executions for a program that makes only admitted queries (lemma
  @{text exec_gpv_oracle_bisim_WT}). The reduction wraps every query of the adversary into a
  left-or-right query of two equal messages. The resulting oracle is related to the encryption
  oracle of the library for the queries of at most @{text len} blocks.\<close>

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
  assumes "\<I> \<turnstile>g g \<surd>" and "outs_\<I> \<I> \<subseteq> {m. length m \<le> len}"
    and "\<And>m iv. m \<in> outs_\<I> \<I> \<Longrightarrow> (iv, mode_encrypt M (cipher k) iv m) \<in> responses_\<I> \<I> m"
  shows "rel_spmf (\<lambda>(a, s1) (b, s2). a = fst b)
    (exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k) g ())
    (exec_gpv (lr_oracle M len k b) (inline ftg_enc_callee g ()) ())"
proof -
  have "rel_spmf (\<lambda>(a, s1) (b, s2). a = b \<and> True)
    (exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k) g ())
    (exec_gpv (ftg_lr_inline_oracle M len k b) g ((), ()))"
  proof (rule exec_gpv_oracle_bisim_WT[where \<I> = \<I>, OF _ assms(1)])
    show "\<I> \<turnstile>c ind_cpa.encrypt_oracle (rand_iv_encrypt M) k s1 \<surd>" for s1
      by (rule WT_calleeI)
        (auto simp add: ind_cpa.encrypt_oracle_def rand_iv_encrypt_def intro: assms(3))
    show "\<I> \<turnstile>c ftg_lr_inline_oracle M len k b s2 \<surd>" for s2
      using assms(2)
      by (intro WT_calleeI)
        (auto simp add: ftg_lr_inline_oracle_def ftg_enc_callee_def lr_oracle_def subset_iff
          intro: assms(3) split: if_splits)
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> True)
        (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k s1 x) (ftg_lr_inline_oracle M len k b s2 x)"
      if "x \<in> outs_\<I> \<I>" for s1 s2 x
      unfolding unit_eq[of s1] by (rule ftg_lr_inline_oracle_rel) (use that assms(2) in auto)
  qed simp
  thus ?thesis
    unfolding exec_gpv_inline ftg_lr_inline_oracle_def[symmetric] spmf_rel_map
    by (rule rel_spmf_mono) (auto simp add: split_def)
qed

text \<open>The set @{text "ftg_answers M m"} holds the answers that the encryption oracle of the library
  can give to the query @{text m}. Each answer is an initial value and the encryption of
  @{text m} under this value and a key of the key generator.\<close>

definition ftg_answers :: "('iv::finite, block) block_mode \<Rightarrow> block list \<Rightarrow>
    ('iv \<times> block list) set" where
  "ftg_answers M m = {(iv, mode_encrypt M (cipher k) iv m) | iv k. k \<in> set_spmf key_gen}"

text \<open>The game of the library and the left-or-right game of the reduction are the same
  experiment. In both games, the hidden bit selects the first message of the pair if it is set,
  and the second message otherwise. The reduction sends the pair of messages of the adversary to
  its left-or-right oracle. The library encrypts the selected message of the same pair. If the
  messages are not valid, both games return a uniformly random guess.\<close>

lemma ftg_game_eq:
  fixes \<A>1 :: "((block list \<times> block list) \<times> 's, block list, 'iv::finite \<times> block list) gpv"
  assumes "\<I> \<turnstile>g \<A>1 \<surd>"
    and "\<And>m c \<sigma>. length m = n \<Longrightarrow> c \<in> ftg_answers M m \<Longrightarrow> \<I> \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "outs_\<I> \<I> \<subseteq> {m. length m \<le> len}"
    and "\<And>m. m \<in> outs_\<I> \<I> \<Longrightarrow> ftg_answers M m \<subseteq> responses_\<I> \<I> m"
    and "n \<le> len"
  shows "ind_cpa.ind_cpa key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    = ind_cpa_game M len (ftg_lr_reduction n (\<A>1, \<A>2))"
  unfolding ind_cpa.ind_cpa_def ind_cpa_game_def ftg_lr_reduction_def spmf_rel_eq[symmetric]
    Let_def prod.case exec_gpv_bind bind_spmf_assoc
proof (intro rel_spmf_bind_reflI, rule rel_spmf_bindI[OF ftg_inline_exec_rel[OF assms(1,3)]])
  fix k b m iv
  assume "k \<in> set_spmf key_gen" and "m \<in> outs_\<I> \<I>"
  then show "(iv, mode_encrypt M (cipher k) iv m) \<in> responses_\<I> \<I> m"
    using assms(4) by (fastforce simp add: ftg_answers_def)
next
  fix k b
  fix p :: "((block list \<times> block list) \<times> 's) \<times> unit"
  fix q :: "(((block list \<times> block list) \<times> 's) \<times> unit) \<times> unit"
  assume k: "k \<in> set_spmf key_gen" and rel: "(case p of (a, s1) \<Rightarrow> \<lambda>(b, s2). a = fst b) q"
  have resp: "(iv, mode_encrypt M (cipher k) iv m) \<in> responses_\<I> \<I> m"
    if "m \<in> outs_\<I> \<I>" for m iv
    using assms(4)[OF that] k by (auto simp add: ftg_answers_def)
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
          then Pause (m0, m1) Done \<bind> (\<lambda>r.
            inline ftg_enc_callee (\<A>2 (the r) \<sigma>) () \<bind> (\<lambda>(b', _). Done b'))
          else lift_spmf coin_spmf) xa) xa) xc) \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
  proof (cases "length m0 = n \<and> length m1 = n")
    case True
    hence le: "length m0 \<le> len" "length m0 = length m1" using assms(5) by auto
    let ?m = "if b then m0 else m1"
    have lhs: "exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k)
        (lift_spmf (rand_iv_encrypt M k ?m) \<bind> (\<lambda>cipher. \<A>2 cipher \<sigma>)) ()
      = rand_iv_encrypt M k ?m \<bind> (\<lambda>c. exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k)
          (\<A>2 c \<sigma>) ())"
      by (simp add: exec_gpv_bind)
    have rhs: "exec_gpv (lr_oracle M len k b) (Pause (m0, m1) Done \<bind> (\<lambda>r.
          inline ftg_enc_callee (\<A>2 (the r) \<sigma>) () \<bind> (\<lambda>(b', _). Done b'))) ()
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
      assume "c \<in> set_spmf (rand_iv_encrypt M k ?m)"
      then have "c \<in> ftg_answers M ?m"
        using k by (auto simp add: rand_iv_encrypt_def ftg_answers_def)
      then have WT2: "\<I> \<turnstile>g \<A>2 c \<sigma> \<surd>"
        using True by (intro assms(2)[of ?m]) auto
      show "rel_spmf (=)
        (exec_gpv (ind_cpa.encrypt_oracle (rand_iv_encrypt M) k) (\<A>2 c \<sigma>) ()
          \<bind> (\<lambda>(guess, _). return_spmf (guess = b)))
        (exec_gpv (lr_oracle M len k b) (inline ftg_enc_callee (\<A>2 c \<sigma>) ()
          \<bind> (\<lambda>(b', _). Done b')) () \<bind> (\<lambda>(b', _). return_spmf (b' = b)))"
        by (simp only: exec_gpv_bind bind_spmf_assoc,
            rule rel_spmf_bindI[OF ftg_inline_exec_rel[OF WT2 assms(3) resp]],
            auto split: prod.splits)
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

text \<open>Left-or-right security implies find-then-guess security without loss in the advantage
  \<^citep>\<open>\<open>Theorem 3\<close> in BDJR97\<close>. The advantage in the find-then-guess game of the library is equal
  to the advantage of the reduction in the left-or-right game. As in that theorem, the reduction
  makes one more query, which is the query for the challenge.

  The encryption oracle of the library accepts messages of every length. Therefore an interface
  @{text \<I>} states the bound @{text len} of the left-or-right oracle. Each query that @{text \<I>}
  admits has at most @{text len} blocks. For each such query @{text m}, @{text \<I>} also admits
  every answer that the oracle can give (the set @{text "ftg_answers M m"}). The adversary must
  make only queries that @{text \<I>} admits. The second part of the adversary must do so for every
  challenge that the oracle can give for a message of @{text n} blocks.\<close>

theorem ind_cpa_ftg_eq_lr_WT:
  assumes "\<I> \<turnstile>g \<A>1 \<surd>"
    and "\<And>m c \<sigma>. length m = n \<Longrightarrow> c \<in> ftg_answers M m \<Longrightarrow> \<I> \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "outs_\<I> \<I> \<subseteq> {m. length m \<le> len}"
    and "\<And>m. m \<in> outs_\<I> \<I> \<Longrightarrow> ftg_answers M m \<subseteq> responses_\<I> \<I> m"
    and "n \<le> len"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    = ind_cpa_advantage M len (ftg_lr_reduction n (\<A>1, \<A>2))"
  by (simp add: ind_cpa.advantage_def ind_cpa_advantage_def ftg_game_eq[OF assms])

text \<open>The next theorem is the case of the interface that admits the queries of at most
  @{text len} blocks and every answer. Its assumptions cover every query that the adversary can make
  for any answer of the oracle. This includes the answers that the oracle never gives. Thus an
  adversary that submits a received ciphertext as a query must first check its length.

  Let the mode keep the number of blocks, as \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> do. Let
  @{text \<I>} admit the queries of at most @{text len} blocks and the answers that the oracle can
  give. With this interface, an adversary in theorem @{text ind_cpa_ftg_eq_lr_WT} needs no length
  check, because each received ciphertext is an admitted query. The interface @{text ftg_\<I>} below is
  such an interface.\<close>

theorem ind_cpa_ftg_eq_lr:
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    = ind_cpa_advantage M len (ftg_lr_reduction n (\<A>1, \<A>2))"
  by (rule ind_cpa_ftg_eq_lr_WT[where \<I> = "\<I>_uniform {m. length m \<le> len} UNIV"])
    (simp_all add: WT_gpv_uniform_of_outs_full assms)

text \<open>The interface @{text "ftg_\<I> len"} admits the queries of at most @{text len} blocks. For such
  a query @{text m}, it admits every pair of an initial value and a ciphertext with the same
  number of blocks as @{text m}. Let the mode keep the number of blocks. Then the interface admits
  every answer that the oracle can give (lemma @{text ftg_answers_ftg_\<I>}).
  \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> keep the number of blocks (lemmas
  @{text length_ctr_encrypt} and @{text length_cbc_encrypt}).\<close>

definition ftg_\<I> :: "nat \<Rightarrow> (block list, 'iv \<times> block list) \<I>" where
  "ftg_\<I> len = Abs_\<I> (\<lambda>m. if length m \<le> len then {(iv, c). length c = length m} else {})"

lemma responses_ftg_\<I>:
  "responses_\<I> (ftg_\<I> len) m = (if length m \<le> len then {(iv, c). length c = length m} else {})"
  by (simp add: ftg_\<I>_def responses_\<I>.rep_eq Abs_\<I>_inverse)

lemma outs_ftg_\<I>: "outs_\<I> (ftg_\<I> len) = {m. length m \<le> len}"
  by (auto simp add: in_outs_\<I>_iff_responses_\<I> responses_ftg_\<I>)

lemma ftg_answers_ftg_\<I>:
  assumes "\<And>E iv m. length (mode_encrypt M E iv m) = length m"
    and "m \<in> outs_\<I> (ftg_\<I> len)"
  shows "ftg_answers M m \<subseteq> responses_\<I> (ftg_\<I> len) m"
  using assms by (auto simp add: ftg_answers_def responses_ftg_\<I> outs_ftg_\<I>)

lemma length_ctr_encrypt [simp]: "length (mode_encrypt \<C>\<T>\<R> E iv m) = length m"
proof -
  have "length (ctr_crypt E c m) = length m" for c
    by (induct m arbitrary: c) simp_all
  then show ?thesis by (simp add: ctr_def)
qed

lemma length_cbc_encrypt [simp]: "length (mode_encrypt \<C>\<B>\<C> E iv m) = length m"
proof -
  have "length (cbc_encrypt E y m) = length m" for y
    by (induct m arbitrary: y) (simp_all add: Let_def)
  then show ?thesis by (simp add: cbc_def)
qed

text \<open>The reduction makes one query for each query of the adversary and at most one query for
  the challenge. It terminates if both parts of the adversary terminate. Therefore the theorems of
  \<^latex>\<open>Sections~\ref{sec:ctr} and~\ref{sec:cbc}\<close> apply to the reduction. Let the first part of
  the adversary make at most @{text "q\<^sub>1"} queries and the second part at most @{text "q\<^sub>2"}
  queries. Then the reduction makes at most @{text "q\<^sub>1 + q\<^sub>2 + 1"} queries (lemma
  @{text ftg_lr_reduction_bounded}). The corollaries below give the bounds for
  \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> in the game of the library.\<close>

lemma ftg_lr_reduction_bounded:
  fixes q1 q2 :: nat
  assumes "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
  shows "interaction_any_bounded_by (ftg_lr_reduction n (\<A>1, \<A>2)) (q1 + q2 + 1)"
proof -
  have cb: "\<And>s x. interaction_any_bounded_by (ftg_enc_callee s x) (enat 1)"
    by (simp add: ftg_enc_callee_def one_enat_def)
  have inl1: "interaction_any_bounded_by (inline ftg_enc_callee \<A>1 ()) (enat q1)"
    using any_bounded_inline[where callee = ftg_enc_callee and s = "()", OF assms(1) cb] by simp
  have inl2b: "\<And>c \<sigma>. interaction_any_bounded_by
      (inline ftg_enc_callee (\<A>2 c \<sigma>) ()) (enat q2)"
    using any_bounded_inline[where callee = ftg_enc_callee and s = "()", OF assms(2) cb] by simp
  have inl2: "\<And>c \<sigma>. interaction_any_bounded_by
      (inline ftg_enc_callee (\<A>2 c \<sigma>) () \<bind> (\<lambda>(b', _). Done b')) (enat q2)"
    by (rule any_bounded_bind_Done[OF inl2b]) (auto split: prod.splits)
  have "interaction_any_bounded_by (ftg_lr_reduction n (\<A>1, \<A>2)) (enat (q1 + Suc q2))"
    unfolding ftg_lr_reduction_def prod.case
    by (rule any_bounded_bind[OF inl1])
      (auto simp del: bind_gpv_Pause split: prod.splits if_splits
        intro!: any_bounded_Pause_bind inl2)
  then show ?thesis
    by (simp add: one_enat_def)
qed

lemma ftg_lr_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "lossless_gpv \<I>_full (ftg_lr_reduction n (\<A>1, \<A>2))"
proof -
  have cl: "\<And>s x. lossless_gpv \<I>_full (ftg_enc_callee s x)"
    by (simp add: ftg_enc_callee_def)
  have inl1: "lossless_gpv \<I>_full (inline ftg_enc_callee \<A>1 ())"
    by (rule lossless_inline_all[OF assms(1) cl])
  have inl2: "\<And>c \<sigma>. lossless_gpv \<I>_full (inline ftg_enc_callee (\<A>2 c \<sigma>) ())"
    by (rule lossless_inline_all[OF assms(2) cl])
  show ?thesis
    unfolding ftg_lr_reduction_def prod.case
    by (rule lossless_bind_gpvI[OF inl1])
      (auto split: prod.splits if_splits intro!: lossless_bind_gpvI inl2)
qed

text \<open>The next lemmas are the common step of the corollaries. Let a bound @{text B} hold for the
  left-or-right advantage of every adversary that terminates and makes at most
  @{text "q\<^sub>1 + q\<^sub>2 + 1"} queries. Then the value of @{text B} for the reduction bounds the
  advantage in the game of the library. Lemma @{text ftg_advantage_le_WT} has the assumptions of
  theorem @{text ind_cpa_ftg_eq_lr_WT}, and lemma @{text ftg_advantage_le} has those of theorem
  @{text ind_cpa_ftg_eq_lr}. Lemma @{text ftg_advantage_le_\<I>} uses the interface
  @{text ftg_\<I>}.\<close>

lemma ftg_advantage_le_WT:
  fixes q1 q2 :: nat
  assumes "\<I> \<turnstile>g \<A>1 \<surd>"
    and "\<And>m c \<sigma>. length m = n \<Longrightarrow> c \<in> ftg_answers M m \<Longrightarrow> \<I> \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "outs_\<I> \<I> \<subseteq> {m. length m \<le> len}"
    and "\<And>m. m \<in> outs_\<I> \<I> \<Longrightarrow> ftg_answers M m \<subseteq> responses_\<I> \<I> m"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
    and "\<And>\<R>. interaction_any_bounded_by \<R> (enat (q1 + q2 + 1)) \<Longrightarrow> lossless_gpv \<I>_full \<R>
      \<Longrightarrow> ind_cpa_advantage M len \<R> \<le> B \<R>"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> B (ftg_lr_reduction n (\<A>1, \<A>2))"
proof -
  have bnd: "interaction_any_bounded_by (ftg_lr_reduction n (\<A>1, \<A>2)) (enat (q1 + q2 + 1))"
    using ftg_lr_reduction_bounded[OF assms(6,7)] by (simp add: one_enat_def)
  have "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    = ind_cpa_advantage M len (ftg_lr_reduction n (\<A>1, \<A>2))"
    by (rule ind_cpa_ftg_eq_lr_WT[OF assms(1-5)])
  also have "\<dots> \<le> B (ftg_lr_reduction n (\<A>1, \<A>2))"
    by (rule assms(10)[OF bnd ftg_lr_reduction_lossless[OF assms(8,9)]])
  finally show ?thesis .
qed

lemma ftg_advantage_le:
  fixes q1 q2 :: nat
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
    and "\<And>\<R>. interaction_any_bounded_by \<R> (enat (q1 + q2 + 1)) \<Longrightarrow> lossless_gpv \<I>_full \<R>
      \<Longrightarrow> ind_cpa_advantage M len \<R> \<le> B \<R>"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> B (ftg_lr_reduction n (\<A>1, \<A>2))"
  by (rule ftg_advantage_le_WT[where \<I> = "\<I>_uniform {m. length m \<le> len} UNIV", OF _ _ _ _
        assms(3-8)]) (simp_all add: WT_gpv_uniform_of_outs_full assms(1,2))

lemma ftg_advantage_le_\<I>:
  fixes q1 q2 :: nat
  assumes "\<And>E iv m. length (mode_encrypt M E iv m) = length m"
    and "ftg_\<I> len \<turnstile>g \<A>1 \<surd>" and "\<And>c \<sigma>. length (snd c) = n \<Longrightarrow> ftg_\<I> len \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
    and "\<And>\<R>. interaction_any_bounded_by \<R> (enat (q1 + q2 + 1)) \<Longrightarrow> lossless_gpv \<I>_full \<R>
      \<Longrightarrow> ind_cpa_advantage M len \<R> \<le> B \<R>"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt M) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> B (ftg_lr_reduction n (\<A>1, \<A>2))"
proof (rule ftg_advantage_le_WT[OF assms(2) _ _ _ assms(4-9)])
  fix m c \<sigma>
  assume "length m = n" and "c \<in> ftg_answers M m"
  then show "ftg_\<I> len \<turnstile>g \<A>2 c \<sigma> \<surd>"
    by (intro assms(3)) (auto simp add: ftg_answers_def assms(1))
qed (simp_all add: outs_ftg_\<I> ftg_answers_ftg_\<I> assms(1))

corollary ctr_ind_cpa_ftg:
  fixes q1 q2 :: nat
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len" and "len \<le> 2 ^ 128"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<T>\<R>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> cipher_prf.advantage (cpa_reduction ctr_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + 2 * len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128"
  by (rule ftg_advantage_le[where B = "\<lambda>R. cipher_prf.advantage (cpa_reduction ctr_gpv len R)
        + 2 * len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128", OF assms(1,2,3,5,6,7,8)])
    (rule order_trans[OF ctr_ind_cpa[OF _ _ assms(4)]], assumption, assumption, simp)

corollary cbc_ind_cpa_ftg:
  fixes q1 q2 :: nat
  assumes "outs_gpv \<I>_full \<A>1 \<subseteq> {m. length m \<le> len}"
    and "\<And>c \<sigma>. outs_gpv \<I>_full (\<A>2 c \<sigma>) \<subseteq> {m. length m \<le> len}"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<B>\<C>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> cipher_prf.advantage (cpa_reduction cbc_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128"
  by (rule ftg_advantage_le[where B = "\<lambda>R. cipher_prf.advantage (cpa_reduction cbc_gpv len R)
        + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128", OF assms(1,2,3,4,5,6,7)])
    (rule order_trans[OF cbc_ind_cpa], assumption, assumption, simp add: algebra_simps)

text \<open>The next two corollaries give the same bounds under the interface @{text "ftg_\<I> len"}. The
  first part of the adversary must send only queries of at most @{text len} blocks, if it gets
  only answers that the interface admits. The second part must do so for every challenge of
  @{text n} blocks. Thus the adversary can submit a received ciphertext as a query without a check
  of its length.\<close>

corollary ctr_ind_cpa_ftg_WT:
  fixes q1 q2 :: nat
  assumes "ftg_\<I> len \<turnstile>g \<A>1 \<surd>" and "\<And>c \<sigma>. length (snd c) = n \<Longrightarrow> ftg_\<I> len \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "n \<le> len" and "len \<le> 2 ^ 128"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<T>\<R>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> cipher_prf.advantage (cpa_reduction ctr_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + 2 * len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128"
  by (rule ftg_advantage_le_\<I>[where B = "\<lambda>R. cipher_prf.advantage (cpa_reduction ctr_gpv len R)
        + 2 * len * (q1 + q2 + 1)\<^sup>2 / 2 ^ 128", OF length_ctr_encrypt assms(1) _ assms(3,5-8)])
    (rule assms(2), assumption, rule order_trans[OF ctr_ind_cpa[OF _ _ assms(4)]], assumption,
      assumption, simp)

corollary cbc_ind_cpa_ftg_WT:
  fixes q1 q2 :: nat
  assumes "ftg_\<I> len \<turnstile>g \<A>1 \<surd>" and "\<And>c \<sigma>. length (snd c) = n \<Longrightarrow> ftg_\<I> len \<turnstile>g \<A>2 c \<sigma> \<surd>"
    and "n \<le> len"
    and "interaction_any_bounded_by \<A>1 q1" and "\<And>c \<sigma>. interaction_any_bounded_by (\<A>2 c \<sigma>) q2"
    and "lossless_gpv \<I>_full \<A>1" and "\<And>c \<sigma>. lossless_gpv \<I>_full (\<A>2 c \<sigma>)"
  shows "ind_cpa.advantage key_gen (rand_iv_encrypt \<C>\<B>\<C>) (\<lambda>m. length m = n) (\<A>1, \<A>2)
    \<le> cipher_prf.advantage (cpa_reduction cbc_gpv len (ftg_lr_reduction n (\<A>1, \<A>2)))
      + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128"
  by (rule ftg_advantage_le_\<I>[where B = "\<lambda>R. cipher_prf.advantage (cpa_reduction cbc_gpv len R)
        + ((q1 + q2 + 1) * len)\<^sup>2 / 2 ^ 128", OF length_cbc_encrypt assms(1) _ assms(3-7)])
    (rule assms(2), assumption, rule order_trans[OF cbc_ind_cpa], assumption, assumption,
      simp add: algebra_simps)

subsubsection \<open>IND-CCA of Encrypt-then-MAC\<close>

text \<open>Encrypt-then-MAC with a uniformly random initial value is here an encryption scheme of the
  library. The number @{text n} is the number of blocks of each message. As in
  \<^latex>\<open>Section~\ref{sec:etm}\<close>, @{text V} is a predicate on the pair of the initial value and the
  ciphertext. Decryption first checks this predicate, for example the length of the ciphertext.
  Thus decryption rejects what the MAC is not meant to authenticate.\<close>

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
  decryption query with @{text None}. The second reduction chooses the hidden bit, encrypts with its
  oracle and submits every decryption query as a forgery. The third reduction is the second
  reduction followed by the generic reduction from several forgery attempts to one. It is an
  adversary of the \<^latex>\<open>\texttt{INT-CTXT}\<close> game. The two callees below answer one query of the
  adversary in the first and in the second reduction.\<close>

definition etm_cca_cpa_callee :: "nat \<Rightarrow> unit \<Rightarrow> block list \<times> block list + 'iv \<times> block list \<times> 't \<Rightarrow>
    ((('iv \<times> block list \<times> 't) option + block list option) \<times> unit,
      block list \<times> block list, ('iv \<times> block list \<times> 't) option) gpv" where
  "etm_cca_cpa_callee n = (\<lambda>(_ :: unit) q. case q of
     Inl (m1, m0) \<Rightarrow>
       if length m1 = n \<and> length m0 = n then Pause (m1, m0) (\<lambda>c. Done (Inl c, ()))
       else Done (Inl None, ())
   | Inr _ \<Rightarrow> Done (Inr None, ()))"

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

definition etm_cca_cpa_reduction :: "nat \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow>
    ('iv, 't) etm_cpa_adversary" where
  "etm_cca_cpa_reduction n \<A> = map_gpv fst id (inline (etm_cca_cpa_callee n) \<A> ())"

definition etm_cca_ctxts_reduction :: "nat \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow>
    (unit, block list + 'iv \<times> block list \<times> 't, ('iv \<times> block list \<times> 't) option + unit) gpv" where
  "etm_cca_ctxts_reduction n \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     _ \<leftarrow> inline (etm_cca_ctxts_callee n b) \<A> ();
     Done ()
   }"

definition etm_cca_ctxt_reduction :: "nat \<Rightarrow> nat \<Rightarrow>
    (bool, block list \<times> block list + 'iv \<times> block list \<times> 't,
      ('iv \<times> block list \<times> 't) option + block list option) gpv \<Rightarrow> ('iv, 't) etm_forger" where
  "etm_cca_ctxt_reduction n q \<A> =
     guessing_many_one.reduction q (\<lambda>_ :: unit. etm_cca_ctxts_reduction n \<A>) ()"

text \<open>The proof instantiates the locale @{text cca_composition} of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close>. The next three definitions are parameters of the
  instance. The predicate @{text etm_fwd} holds for the pairs of messages that the first reduction
  forwards. The function @{text etm_sel} selects one message of such a pair by the hidden bit.
  The function @{text etm_open} decrypts each input that is not an answer of the encryption
  oracle.\<close>

definition etm_fwd :: "nat \<Rightarrow> block list \<times> block list \<Rightarrow> bool" where
  "etm_fwd n = (\<lambda>(m1, m0). length m1 = n \<and> length m0 = n)"

definition etm_sel :: "nat \<Rightarrow> bool \<Rightarrow> block list \<times> block list \<Rightarrow> block list option" where
  "etm_sel n b = (\<lambda>(m1, m0).
     if length m1 = n \<and> length m0 = n then Some (if b then m1 else m0) else None)"

definition etm_open :: "('iv, block) block_mode \<Rightarrow> (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow>
    ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> 'key \<times> 'key \<Rightarrow> ('iv \<times> block list \<times> 't) set \<Rightarrow>
    'iv \<times> block list \<times> 't \<Rightarrow> block list option" where
  "etm_open M T V ks L c = (if c \<in> L then None else etm_checked_decrypt M T V ks c)"

text \<open>The next four lemmas state that the reductions of this subsection are the reductions of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close> with these parameters.\<close>

lemma etm_cca_cpa_callee_eq: "etm_cca_cpa_callee n = cca_cpa_callee (etm_fwd n)"
  by (auto simp add: fun_eq_iff etm_cca_cpa_callee_def cca_cpa_callee_def etm_fwd_def
      split: sum.split)

lemma etm_cca_cpa_reduction_eq: "etm_cca_cpa_reduction n = cca_cpa_reduction (etm_fwd n)"
  by (intro ext)
    (simp add: etm_cca_cpa_reduction_def cca_cpa_reduction_def etm_cca_cpa_callee_eq)

lemma etm_cca_ctxts_callee_eq: "etm_cca_ctxts_callee n b = cca_ctxts_callee (etm_sel n) b"
  by (auto simp add: fun_eq_iff etm_cca_ctxts_callee_def cca_ctxts_callee_def etm_sel_def
      split: sum.split)

lemma etm_cca_ctxt_reduction_eq: "etm_cca_ctxt_reduction n = cca_ctxt_reduction (etm_sel n)"
  by (intro ext) (simp add: etm_cca_ctxt_reduction_def cca_ctxt_reduction_def
      etm_cca_ctxts_reduction_def cca_ctxts_reduction_def etm_cca_ctxts_callee_eq)

text \<open>In the instance, the state of the \<^latex>\<open>\texttt{IND-CCA}\<close> oracle is the set of the
  answers of the encryption oracle. The \<^latex>\<open>\texttt{IND-CPA}\<close> oracle has no state.\<close>

interpretation etm: cca_composition "pair_spmf key_gen key_gen" "etm_enc_oracle M T n"
    "etm_open M T V" "{}" "etm_sel n" "etm_lr_oracle M T n" "etm_fwd n" "\<lambda>_. ()"
  for M :: "('iv::finite, block) block_mode" and T V n
proof
  show "lossless_spmf (etm_enc_oracle M T n ks L m)" for ks L m
    by (simp add: etm_enc_oracle_def)
  show "(if etm_fwd n x then etm_lr_oracle M T n ks b () x else return_spmf (None, ())) =
      map_spmf (apsnd (\<lambda>_. ())) (case etm_sel n b x of None \<Rightarrow> return_spmf (None, L)
        | Some m \<Rightarrow> etm_enc_oracle M T n ks L m)" for ks b L x
    by (cases x) (auto simp add: etm_fwd_def etm_sel_def etm_lr_oracle_def etm_enc_oracle_def
        spmf.map_comp o_def Let_def)
qed

text \<open>The next two lemmas relate the games of the instance to the games of the theorem. The
  first lemma is for the \<^latex>\<open>\texttt{IND-CCA}\<close> game of the library. The second lemma is for
  the \<^latex>\<open>\texttt{INT-CTXT}\<close> game of \<^latex>\<open>Section~\ref{sec:etm}\<close>.\<close>

lemma etm_ind_cca_advantage_eq:
  "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    = \<bar>spmf (etm.cca_game M T n V \<A>) True - 1 / 2\<bar>"
proof -
  have "ind_cca.oracle_encrypt (etm_rand_encrypt M T) (\<lambda>m. length m = n) ks b
      \<oplus>\<^sub>O ind_cca.oracle_decrypt (etm_checked_decrypt M T V) ks = etm.cca_oracle M T n V ks b"
    for ks b
  proof (intro ext)
    fix L q
    show "(ind_cca.oracle_encrypt (etm_rand_encrypt M T) (\<lambda>m. length m = n) ks b
        \<oplus>\<^sub>O ind_cca.oracle_decrypt (etm_checked_decrypt M T V) ks) L q =
        etm.cca_oracle M T n V ks b L q"
      by (cases q) (auto simp add: ind_cca.oracle_encrypt_def ind_cca.oracle_decrypt_def
          etm.cca_oracle_def etm.sel_enc_def etm_sel_def etm_open_def etm_enc_oracle_def
          etm_rand_encrypt_def spmf.map_comp o_def Let_def map_spmf_conv_bind_spmf)
  qed
  thus ?thesis
    by (simp add: ind_cca.advantage_def ind_cca.game_def etm.cca_game_def eq_commute)
qed

lemma etm_int_ctxt_advantage_eq:
  "etm_int_ctxt_advantage M T V n \<A> = spmf (etm.ctxt_game M T n V \<A>) True"
proof -
  have "(case c of (iv, c', tag) \<Rightarrow> V (iv, c') \<and> (iv, c', tag) \<notin> L \<and>
      etm_decrypt M T ks (iv, c', tag) \<noteq> None) = (etm_open M T V ks L c \<noteq> None)" for ks L c
    by (cases c) (simp add: etm_open_def etm_checked_decrypt_def)
  thus ?thesis
    by (simp add: etm_int_ctxt_advantage_def etm.ctxt_game_def split_def)
qed

text \<open>Let the adversary terminate and make at most @{text "q\<^sub>v"} decryption queries. Then its
  advantage in the \<^latex>\<open>\texttt{IND-CCA}\<close> game of the library is at most the sum of two values
  \<^citep>\<open>\<open>Theorem 3.1\<close> in BN00\<close>. The first value is the \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of the
  first reduction. The second value is @{text "q\<^sub>v"} times the \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of
  the third reduction. \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> compares this form of the bound with
  the bound of that theorem.\<close>

theorem etm_ind_cca:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    \<le> etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
      + qv * etm_int_ctxt_advantage M T V n (etm_cca_ctxt_reduction n qv \<A>)"
  using etm.cca_le_cpa_ctxt[OF assms, of M T n V]
  unfolding etm_ind_cca_advantage_eq etm_int_ctxt_advantage_eq etm_cca_cpa_reduction_eq
    etm_cca_ctxt_reduction_eq etm_ind_cpa_advantage_def etm.cpa_game_def .

text \<open>Theorems @{text etm_ind_cpa} and @{text etm_int_ctxt} of \<^latex>\<open>Section~\ref{sec:etm}\<close> bound
  these two values by advantages against the components. The result is a bound in terms of the
  mode and the MAC alone. As in @{text etm_int_ctxt}, the predicate @{text V} must hold for the
  initial value and the ciphertext of every message of at most @{text n} blocks.\<close>

corollary etm_ind_cca_upf:
  assumes "\<And>k iv m. length m \<le> n \<Longrightarrow> V (iv, mode_encrypt M (cipher k) iv m)"
    and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    \<le> ind_cpa_advantage M n (etm_cpa_reduction T (etm_cca_cpa_reduction n \<A>))
      + qv * upf_advantage T V (etm_upf_reduction M n (etm_cca_ctxt_reduction n qv \<A>))"
proof -
  have "etm_int_ctxt_advantage M T V n (etm_cca_ctxt_reduction n qv \<A>)
    \<le> upf_advantage T V (etm_upf_reduction M n (etm_cca_ctxt_reduction n qv \<A>))"
    by (rule etm_int_ctxt) (use assms(1) in blast)
  then have "qv * etm_int_ctxt_advantage M T V n (etm_cca_ctxt_reduction n qv \<A>)
    \<le> qv * upf_advantage T V (etm_upf_reduction M n (etm_cca_ctxt_reduction n qv \<A>))"
    by (rule mult_left_mono) simp
  moreover have "ind_cca.advantage (pair_spmf key_gen key_gen) (etm_rand_encrypt M T)
      (etm_checked_decrypt M T V) (\<lambda>m. length m = n) \<A>
    \<le> etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
      + qv * etm_int_ctxt_advantage M T V n (etm_cca_ctxt_reduction n qv \<A>)"
    by (rule etm_ind_cca[OF assms(2,3)])
  moreover have "etm_ind_cpa_advantage M T n (etm_cca_cpa_reduction n \<A>)
    = ind_cpa_advantage M n (etm_cpa_reduction T (etm_cca_cpa_reduction n \<A>))"
    by (rule etm_ind_cpa)
  ultimately show ?thesis by linarith
qed

text \<open>The two adversaries in the bound of @{text etm_ind_cca_upf} are compositions of two
  reductions each. The next lemmas bound the queries of the reductions of this subsection and
  show that they terminate. Let the adversary make at most @{text q} encryption queries. Then the
  first and the third reduction make at most @{text q} queries.

  The third reduction chooses one of the @{text "q\<^sub>v"} decryption queries at random. Therefore its
  termination needs @{text "0 < q\<^sub>v"}. With the lemmas of \<^latex>\<open>Section~\ref{sec:etm}\<close>, a theorem for
  the mode applies to the first adversary of the bound. A theorem for a MAC on pairs of an initial
  value and a ciphertext applies to the second adversary. \<^latex>\<open>Section~\ref{sec:etm-ctr-cmac}\<close>
  does this for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CMAC}\<close>.\<close>

lemma interaction_bounded_by_etm_cca_cpa_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (etm_cca_cpa_reduction n \<A>) q"
  unfolding etm_cca_cpa_reduction_eq by (rule bounded_cca_cpa_reduction[OF assms])

lemma lossless_etm_cca_cpa_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv \<I>_full (etm_cca_cpa_reduction n \<A>)"
  unfolding etm_cca_cpa_reduction_eq by (rule lossless_cca_cpa[OF assms])

lemma interaction_bounded_by_etm_cca_ctxt_reduction:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (etm_cca_ctxt_reduction n qv \<A>) q"
  unfolding etm_cca_ctxt_reduction_eq by (rule bounded_cca_ctxt_reduction[OF assms])

lemma lossless_etm_cca_ctxt_reduction:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "0 < qv"
  shows "lossless_gpv \<I>_full (etm_cca_ctxt_reduction n qv \<A>)"
  unfolding etm_cca_ctxt_reduction_eq by (rule lossless_cca_ctxt[OF assms])

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_Library_Notions\<close>\<close>
