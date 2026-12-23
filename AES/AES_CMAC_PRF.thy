subsection \<open>CMAC is a PRF on Messages of Variable Length\<close>

text \<open>\<^latex>\<open>\label{sec:cmac}\<close>This subsection proves that \<^latex>\<open>\texttt{CMAC}\<close> is a pseudo-random function on
  messages of at most @{text "16 \<cdot> len"} bytes (theorem @{text cmac_prf}). It also derives the
  unforgeability of \<^latex>\<open>\texttt{CMAC}\<close> (theorem @{text cmac_upf}). \<^citet>\<open>IK03\<close> prove that
  \<^latex>\<open>\texttt{CMAC}\<close>, which they call \<^latex>\<open>\texttt{OMAC1}\<close>, is a pseudo-random function.
  \<^citet>\<open>BDFG18\<close> verified a proof in EasyCrypt. The proof given here follows the proof of
  @{text cbc_mac_prf} in \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>. It uses a tree whose labels also record
  how the last block of a message is masked.

  A message of @{text n} blocks calls the cipher at three kinds of places.
    \<^item> The first kind is the input 0. Its value @{text l} gives the subkeys
      @{text "K\<^sub>1 = dbl l"} and @{text "K\<^sub>2 = dbl (dbl l)"}. This input is the node @{text cz},
      which is the path of the one label @{text "(0, Inner)"}. It is also the inner node of a
      message of at least two blocks whose first block is 0.
    \<^item> The second kind is the inner nodes. There is one inner node for every nonempty prefix of
      the first @{text "n - 1"} blocks.
    \<^item> The third kind is the last node. It is the first @{text "n - 1"} blocks followed by the
      last block. The last block is complete (@{text Full}, masked with @{text "K\<^sub>1"}) or padded
      (@{text Padded}, masked with @{text "K\<^sub>2"}).

  The answers are the values of last nodes, which are never parents. This replaces the
  restriction to prefix-free messages. The values of the inner nodes are hidden from the
  adversary, and @{text l} is one of them. The collision bound averages over shifts of these
  values.

  A collision between two nodes that involves the subkeys is an equation @{text "f l = c"}. The
  block @{text c} does not depend on the shift at @{text cz}. The map @{text f} multiplies by a
  nonzero constant of @{text "GF(2\<^sup>1\<^sup>2\<^sup>8)"}, and it is injective (@{text cmac_coeff} in the
  part on the coefficient maps below). Therefore the collision fixes the shifted value of
  @{text l}. The node @{text cz} adds one node to the tree, which gives the term
  @{text "(q \<cdot> len + 1)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"}.

  The reduction asks the cipher for @{text l} at the first admissible message and keeps the
  answer. Therefore the reduction makes at most @{text "q \<cdot> len + 1"} queries. This number is also
  the bound on the nodes of the tree. Relative to a pseudo-random permutation, the term of
  @{text prf_le_prp} for these queries adds to the collision term. The sum is
  @{text "3(q \<cdot> len + 1)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"} (theorem @{text cmac_prf_prp} in
  \<^latex>\<open>Section~\ref{sec:prp-bounds}\<close>).

  \<^citet>\<open>\<open>Lemma 5.2\<close> in IK03\<close> prove the term @{text "(5 \<cdot> len\<^sup>2 + 1) \<cdot> q\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"} relative to
  a random permutation, for messages of at most @{text len} blocks with
  @{text "len \<le> 2\<^sup>3\<^sup>2"}. For large @{text len}, the term of @{text cmac_prf_prp} is smaller by a
  factor of about 3.3. The two proofs count the collisions in different ways.\<close>

theory AES_CMAC_PRF
  imports AES_CBC_MAC_PRF
begin \<comment> \<open>begin-theory \<open>AES_CMAC_PRF\<close>\<close>

unbundle bit_operations_syntax

subsubsection \<open>Tree of CMAC\<close>

text \<open>The tree of \<^latex>\<open>\texttt{CMAC}\<close> is an instance of the tree of \<^latex>\<open>\texttt{CBC-MAC}\<close> in
  \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>. A label is a block together with its kind. A label of the kind
  @{text Inner} contributes its block. A label of the kind @{text Full} or @{text Padded}
  contributes its block XOR the subkey @{text "K\<^sub>1"} or @{text "K\<^sub>2"}. The value of the node
  @{text cz} determines the subkeys.

  The names with the prefix @{text c} are the instances for \<^latex>\<open>\texttt{CMAC}\<close>. The
  abbreviations @{text clabel}, @{text cin}, @{text ccoll}, @{text cwalk} and @{text cshift} are
  the instances of @{text lv}, @{text node_in}, @{text node_coll}, @{text node_walk} and
  @{text node_shift}. A tree is closed (@{text cclosed}) if it is closed as a tree of
  \<^latex>\<open>\texttt{CBC-MAC}\<close> and, if it is not empty, contains @{text cz}.\<close>

datatype cmac_kind = Inner | Full | Padded

lemma UNIV_cmac_kind: "UNIV = {Inner, Full, Padded}"
  using cmac_kind.exhaust by auto

instance cmac_kind :: finite
  by standard (simp add: UNIV_cmac_kind)

type_synonym cnode = "(block \<times> cmac_kind) list"

definition cmac_mask :: "cmac_kind \<Rightarrow> block \<Rightarrow> block" where
  "cmac_mask i l = (case i of Inner \<Rightarrow> 0 | Full \<Rightarrow> dbl l | Padded \<Rightarrow> dbl (dbl l))"

definition mlabel :: "block \<Rightarrow> block \<times> cmac_kind \<Rightarrow> block" where
  "mlabel l a = fst a XOR cmac_mask (snd a) l"

definition cz :: cnode where
  "cz = [(0, Inner)]"

abbreviation clabel :: "(cnode \<rightharpoonup> block) \<Rightarrow> block \<times> cmac_kind \<Rightarrow> block" where
  "clabel \<equiv> \<lambda>Y. mlabel (chain_val Y cz)"

abbreviation cin :: "(cnode \<rightharpoonup> block) \<Rightarrow> cnode \<Rightarrow> block" where
  "cin \<equiv> node_in clabel"

abbreviation ccoll :: "(cnode \<rightharpoonup> block) \<Rightarrow> bool" where
  "ccoll \<equiv> node_coll clabel"

abbreviation cwalk :: "cnode \<Rightarrow> cnode \<Rightarrow> (cnode \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow>
    ((cnode \<rightharpoonup> block) \<times> bool) spmf" where
  "cwalk \<equiv> node_walk clabel"

abbreviation cshift :: "(cnode \<Rightarrow> block) \<Rightarrow> (cnode \<rightharpoonup> block) \<Rightarrow> (cnode \<rightharpoonup> block)" where
  "cshift \<equiv> node_shift (\<lambda>Q. snd (last Q) = Inner)"

definition cclosed :: "(cnode \<rightharpoonup> block) \<Rightarrow> bool" where
  "cclosed Y \<longleftrightarrow> tree_closed Y \<and> (dom Y \<noteq> {} \<longrightarrow> cz \<in> dom Y)"

definition cmac_path :: "byte list \<Rightarrow> cnode" where
  "cmac_path m = (let n = max 1 ((length m + 15) div 16); lb = drop (16 * (n - 1)) m in
     map (\<lambda>x. (x, Inner)) (blocks_of (take (16 * (n - 1)) m)) @
     [if length lb = 16 then (of_bytes lb, Full) else (of_bytes (cmac_pad lb), Padded)])"

text \<open>In the tree world, every admissible query first visits @{const cz} and then the path of
  the message. The oracle refuses the other queries.\<close>

definition ctree_oracle :: "(byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list, block option, (cnode \<rightharpoonup> block) \<times> nat \<times> bool) callee" where
  "ctree_oracle V = (\<lambda>(Y, k, b) x. if V x then
     bind_spmf (cwalk [] cz Y b) (\<lambda>(Y1, b1). bind_spmf (cwalk [] (cmac_path x) Y1 b1)
       (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k, b')))
     else return_spmf (None, Y, k, b))"

lemma cz_ne [simp]: "cz \<noteq> []"
  by (simp add: cz_def)

lemma mlabel_Inner [simp]: "mlabel l (x, Inner) = x"
  by (simp add: mlabel_def cmac_mask_def)

text \<open>Once @{const cz} is in the tree, the subkeys do not change.\<close>

lemma label_stable_cz:
  assumes "cz \<in> dom Y"
  shows "label_stable clabel Y"
  unfolding label_stable_def
proof (intro allI impI)
  fix Y' Q v
  assume "Y \<subseteq>\<^sub>m Y'" and "Q \<notin> dom Y'"
  then have "cz \<noteq> Q"
    using assms map_le_implies_dom_le by blast
  then show "mlabel (chain_val (Y'(Q \<mapsto> v)) cz) = mlabel (chain_val Y' cz)"
    by (simp add: chain_val_upd_other)
qed

lemma cclosed_empty: "cclosed Y \<Longrightarrow> cz \<notin> dom Y \<Longrightarrow> Y = Map.empty"
  by (auto simp: cclosed_def)

text \<open>The walk to @{const cz} finds it, or adds it to the empty tree.\<close>

lemma cwalk_cz:
  assumes m: "(Y1, b1) \<in> set_spmf (cwalk [] cz Y b)" and closed: "cclosed Y"
  shows "cclosed Y1 \<and> cz \<in> dom Y1 \<and> b1 = b \<and> (Y1 = Y \<or> (Y = Map.empty \<and> dom Y1 = {cz}))"
proof (cases "cz \<in> dom Y")
  case True
  have "cwalk [] cz Y b = return_spmf (Y, b)"
    by (rule node_walk_known) (use closed True in \<open>simp_all add: cclosed_def\<close>)
  then show ?thesis
    using m closed True by simp
next
  case False
  then have "Y = Map.empty"
    using closed cclosed_empty by blast
  then show ?thesis
    using m by (auto simp: cclosed_def tree_closed_def cz_def)
qed

subsubsection \<open>Random Function under CMAC\<close>

text \<open>The masked blocks of the path are the blocks that \<^latex>\<open>\texttt{CMAC}\<close> passes to
  \<^latex>\<open>\texttt{CBC-MAC}\<close>.\<close>

lemma cmac_path_mlabel:
  "map (mlabel l) (cmac_path m) =
      (let n = max 1 ((length m + 15) div 16); lb = drop (16 * (n - 1)) m in
     blocks_of (take (16 * (n - 1)) m) @
     [if length lb = 16 then of_bytes lb XOR dbl l else of_bytes (cmac_pad lb) XOR dbl (dbl l)])"
proof -
  have i: "map (mlabel l) (map (\<lambda>x. (x, Inner)) xs) = xs" for xs
    by (induct xs) simp_all
  have g: "map (mlabel l) (map (\<lambda>x. (x, Inner)) xs @ [if c then (u, Full) else (w, Padded)]) =
      xs @ [if c then u XOR dbl l else w XOR dbl (dbl l)]" for xs c u w
    by (cases c) (simp_all only: map_append i list.map if_True if_False, simp_all add: mlabel_def
        cmac_mask_def)
  show ?thesis
    unfolding cmac_path_def Let_def by (rule g)
qed

lemma cmac_gpv_path: "cmac_gpv x = Pause 0 (\<lambda>l. cbc_mac_gpv (map (mlabel l) (cmac_path x)))"
  by (simp add: cmac_gpv_def cmac_keyed_gpv_def cmac_path_mlabel Let_def)

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The oracle @{text cro_oracle} is the random function under \<^latex>\<open>\texttt{CMAC}\<close>. It has the
  tree as ghost state and the flag of the tree world. It computes the subkeys from the value
  @{text l} that the first call returned.\<close>

abbreviation cro_walk :: "block \<Rightarrow> cnode \<Rightarrow> cnode \<Rightarrow> (block \<rightharpoonup> block) \<Rightarrow> (cnode \<rightharpoonup> block) \<Rightarrow>
    bool \<Rightarrow> ((block \<rightharpoonup> block) \<times> (cnode \<rightharpoonup> block) \<times> bool) spmf" where
  "cro_walk l \<equiv> node_ro_walk clabel (mlabel l)"

definition cro_oracle :: "(byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list, block option, (block \<rightharpoonup> block) \<times> (cnode \<rightharpoonup> block) \<times> bool) callee" where
  "cro_oracle V = (\<lambda>(\<sigma>, Y, b) x. if V x then
     bind_spmf (cro_walk 0 [] cz \<sigma> Y b) (\<lambda>(\<sigma>1, Y1, b1).
       bind_spmf (cro_walk (chain_val Y1 cz) [] (cmac_path x) \<sigma>1 Y1 b1)
       (\<lambda>(\<sigma>', Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), \<sigma>', Y', b')))
     else return_spmf (None, \<sigma>, Y, b))"

lemma exec_ro_cmac_gpv:
  "exec_gpv cipher_prf.random_oracle (cmac_gpv x) \<sigma> =
    map_spmf (\<lambda>(\<sigma>', Y', b'). (chain_val Y' (cmac_path x), \<sigma>'))
      (bind_spmf (cro_walk 0 [] cz \<sigma> Y b)
          (\<lambda>(\<sigma>1, Y1, b1). cro_walk (chain_val Y1 cz) [] (cmac_path x) \<sigma>1 Y1 b1))"
proof -
  let ?b = "b \<or> (cz \<notin> dom Y \<and> 0 \<in> cin Y ` dom Y)"
  have chain: "exec_gpv cipher_prf.random_oracle (cbc_mac_gpv (map (mlabel v) (cmac_path x))) \<sigma>1 =
      map_spmf (\<lambda>(\<sigma>', Y', b'). (chain_val Y' (cmac_path x), \<sigma>'))
          (cro_walk v [] (cmac_path x) \<sigma>1 (Y(cz \<mapsto> v)) ?b)"
    for v \<sigma>1
    using exec_ro_node_chain[where Y = "Y(cz \<mapsto> v)" and P = "[]" and f = "mlabel v"
        and as = "cmac_path x" and \<sigma> = \<sigma>1 and lv = clabel and b = ?b]
    by (simp add: cbc_mac_gpv_def)
  have z: "cro_walk 0 [] cz \<sigma> Y b = bind_spmf (cipher_prf.random_oracle \<sigma> 0)
      (\<lambda>(v, \<sigma>'). return_spmf (\<sigma>', Y(cz \<mapsto> v), ?b))"
    by (simp add: cz_def)
  show ?thesis
    unfolding z cmac_gpv_path
    by (simp add: exec_gpv_bind map_bind_spmf split_def o_def chain)
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

subsubsection \<open>Until Two Cipher Inputs collide, the Random Function is the Tree World\<close>

text \<open>The table of the random function is the tree, read at the cipher inputs.\<close>

definition ctree_rel :: "(block \<rightharpoonup> block) \<Rightarrow> (cnode \<rightharpoonup> block) \<Rightarrow> bool" where
  "ctree_rel \<sigma> Y \<longleftrightarrow> node_rel clabel \<sigma> Y \<and> (dom Y \<noteq> {} \<longrightarrow> cz \<in> dom Y)"

definition cro_tree_rel :: "(block \<rightharpoonup> block) \<times> (cnode \<rightharpoonup> block) \<times> bool \<Rightarrow>
    (cnode \<rightharpoonup> block) \<times> nat \<times> bool \<Rightarrow> bool" where
  "cro_tree_rel s1 s2 \<longleftrightarrow> fst (snd s1) = fst s2 \<and> snd (snd s1) = snd (snd s2) \<and> ctree_rel (fst s1)
      (fst s2)"

lemma lossless_ctree_oracle: "lossless_spmf (ctree_oracle V s x)"
  by (cases s) (simp add: ctree_oracle_def split_def)

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The label of @{const cz} is not masked. Therefore, if @{const cz} is in the tree, the walk to
  @{const cz} is coupled as in @{text node_ro_tree_walk}. Otherwise both tables are empty, and
  both sides add @{const cz} with the same fresh value.\<close>

lemma cro_tree_walk_cz:
  assumes rel: "ctree_rel \<sigma> Y"
  shows "rel_spmf (\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> ctree_rel \<sigma>' Y2))
    (cro_walk 0 [] cz \<sigma> Y b) (cwalk [] cz Y b)"
proof (cases "cz \<in> dom Y")
  case True
  have closed: "cclosed Y"
    using rel by (simp add: ctree_rel_def node_rel_def cclosed_def)
  have "rel_spmf (\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> node_rel clabel \<sigma>' Y2))
      (cro_walk 0 [] cz \<sigma> Y b) (cwalk [] cz Y b)"
    by (rule node_ro_tree_walk[OF _ _ label_stable_cz[OF True]])
      (use rel in \<open>simp_all add: ctree_rel_def cz_def\<close>)
  then show ?thesis
    by (rule rel_spmf_mono_strong) (auto dest: cwalk_cz[OF _ closed] simp: ctree_rel_def)
next
  case False
  have Y: "Y = Map.empty"
    using rel False by (auto simp: ctree_rel_def)
  then have \<sigma>: "\<sigma> = Map.empty"
    using rel by (auto simp: ctree_rel_def node_rel_def)
  show ?thesis
    unfolding Y \<sigma>
    by (simp add: cz_def cipher_prf.random_oracle_def map_spmf_conv_bind_spmf)
      (rule rel_spmf_bind_reflI, simp add: ctree_rel_def node_rel_def tree_closed_def node_in_def
          cz_def)
qed

lemma lossless_cro_oracle: "lossless_spmf (cro_oracle V s x)"
  by (cases s) (simp add: cro_oracle_def split_def)

lemma cro_tree_step:
  assumes "cro_tree_rel s1 s2"
  shows "rel_spmf (\<lambda>(a, s1') (a', s2').
     snd (snd s1') = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = a' \<and> cro_tree_rel s1' s2'))
    (cro_oracle V s1 x) (ctree_oracle V s2 x)"
proof -
  obtain \<sigma> Y b k where s1: "s1 = (\<sigma>, Y, b)" and s2: "s2 = (Y, k, b)" and rel: "ctree_rel \<sigma> Y"
    using assms by (cases s1; cases s2) (auto simp: cro_tree_rel_def)
  have closed: "cclosed Y"
    using rel by (simp add: ctree_rel_def node_rel_def cclosed_def)
  let ?R = "\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> ctree_rel \<sigma>' Y2)"
  let ?F = "\<lambda>(a, s1') (a', s2').
     snd (snd s1') = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = a' \<and> cro_tree_rel s1' s2')"
  have cont: "rel_spmf ?F
      (cro_walk (chain_val Y1 cz) [] (cmac_path x) \<sigma>1 Y1 b1 \<bind>
          (\<lambda>(\<sigma>', Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), \<sigma>', Y', b')))
      (cwalk [] (cmac_path x) Y2 b2 \<bind>
          (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k, b')))"
    if R: "?R (\<sigma>1, Y1, b1) (Y2, b2)" and m: "(Y2, b2) \<in> set_spmf (cwalk [] cz Y b)" for \<sigma>1 Y1 b1
        Y2 b2
  proof (cases b2)
    case True
    then show ?thesis
      using R by (intro rel_spmf_lossless) (auto dest: node_ro_walk_flag node_walk_flag)
  next
    case False
    then have eq: "Y1 = Y2" "b1 = b2" and rel1: "node_rel clabel \<sigma>1 Y2"
      using R by (simp_all add: ctree_rel_def)
    have c2: "tree_closed Y2" and z: "cz \<in> dom Y2"
      using cwalk_cz[OF m closed] by (simp_all add: cclosed_def)
    note st = label_stable_cz[OF z]
    have zz: "cz \<in> dom Y'" if "(Y', b') \<in> set_spmf (cwalk [] (cmac_path x) Y2 b2)" for Y' b'
      using node_walk_inv[OF that c2 disjI1[OF refl] st] z by blast
    have "rel_spmf (\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> node_rel clabel \<sigma>' Y2))
        (cro_walk (chain_val Y1 cz) [] (cmac_path x) \<sigma>1 Y1 b1) (cwalk [] (cmac_path x) Y2 b2)"
      unfolding eq by (rule node_ro_tree_walk[OF rel1 _ st]) simp_all
    then show ?thesis
      by (rule rel_spmf_bindI')
        (auto simp: cro_tree_rel_def ctree_rel_def dest!: zz)
  qed
  show ?thesis
  proof (cases "V x")
    case True
    then show ?thesis
      unfolding s1 s2 cro_oracle_def ctree_oracle_def
      by (simp only: split_conv if_True) (rule rel_spmf_bindI'[OF cro_tree_walk_cz[OF rel]],
          auto intro: cont)
  next
    case False
    then show ?thesis
      using rel by (simp add: s1 s2 cro_oracle_def ctree_oracle_def cro_tree_rel_def)
  qed
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

lemma cwalk_flag2:
  "(Y1, b1) \<in> set_spmf (cwalk P as Y True) \<Longrightarrow> (Y2, b2) \<in> set_spmf (cwalk P' as' Y1 b1) \<Longrightarrow> b2"
  by (blast dest: node_walk_flag)

lemma ctree_oracle_flag:
  assumes "(y, s') \<in> set_spmf (ctree_oracle V s x)" and "snd (snd s)"
  shows "snd (snd s')"
proof -
  obtain Y k where s: "s = (Y, k, True)"
    using assms(2) by (cases s) auto
  show ?thesis
  proof (cases "V x")
    case True
    then obtain Y1 b1 Y2 b2 where m1: "(Y1, b1) \<in> set_spmf (cwalk [] cz Y True)"
      and m2: "(Y2, b2) \<in> set_spmf (cwalk [] (cmac_path x) Y1 b1)" and s': "s' = (Y2, Suc k, b2)"
      using assms(1) by (auto simp: s ctree_oracle_def)
    show ?thesis
      by (simp add: s' cwalk_flag2[OF m1 m2])
  next
    case False
    then show ?thesis
      using assms by (simp add: s ctree_oracle_def)
  qed
qed

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

lemma cro_walk_flag2:
  "(\<sigma>1, Y1, b1) \<in> set_spmf (cro_walk l P as \<sigma> Y True) \<Longrightarrow>
      (\<sigma>2, Y2, b2) \<in> set_spmf (cro_walk l' P' as' \<sigma>1 Y1 b1) \<Longrightarrow> b2"
  by (blast dest: node_ro_walk_flag)

lemma cro_oracle_flag:
  assumes "(y, s') \<in> set_spmf (cro_oracle V s x)" and "snd (snd s)"
  shows "snd (snd s')"
proof -
  obtain \<sigma> Y where s: "s = (\<sigma>, Y, True)"
    using assms(2) by (cases s) auto
  show ?thesis
  proof (cases "V x")
    case True
    then obtain \<sigma>1 Y1 b1 \<sigma>2 Y2 b2 where m1: "(\<sigma>1, Y1, b1) \<in> set_spmf (cro_walk 0 [] cz \<sigma> Y True)"
      and m2: "(\<sigma>2, Y2, b2) \<in> set_spmf (cro_walk (chain_val Y1 cz) [] (cmac_path x) \<sigma>1 Y1 b1)"
      and s': "s' = (\<sigma>2, Y2, b2)"
      using assms(1) by (auto simp: s cro_oracle_def)
    show ?thesis
      by (simp add: s' cro_walk_flag2[OF m1 m2])
  next
    case False
    then show ?thesis
      using assms by (simp add: s cro_oracle_def)
  qed
qed

text \<open>The tree as ghost state does not change the random function under \<^latex>\<open>\texttt{CMAC}\<close>
  (lemma @{text mac_rf_cro}). The game with the random function and the tree world agree until
  the flag is set (lemma @{text cro_tree_coupling}).\<close>

lemma mac_rf_cro:
  "run_gpv (mac_rf_oracle cmac_gpv V) \<A> Map.empty =
      run_gpv (cro_oracle V) \<A> (Map.empty, Map.empty, False)"
proof -
  have step: "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> s1' = fst s2')
      (mac_rf_oracle cmac_gpv V \<sigma> x) (cro_oracle V s x)" if sig: "\<sigma> = fst s" for \<sigma> s x
  proof -
    obtain Y b where s: "s = (\<sigma>, Y, b)"
      using sig by (cases s) auto
    show ?thesis
      by (simp add: s mac_rf_oracle_def cro_oracle_def exec_ro_cmac_gpv[where Y = Y and b = b]
          map_spmf_conv_bind_spmf split_def)
        (intro impI rel_spmf_bind_reflI, simp)
  qed
  show ?thesis
    by (rule run_gpv_oracle_bisim[where X = "\<lambda>\<sigma> s. \<sigma> = fst s"]) (auto intro: step)
qed

lemma cro_tree_coupling:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (a', s2). snd (snd s1) = snd (snd s2) \<and> (\<not> snd (snd s2) \<longrightarrow> a = a'))
    (exec_gpv (cro_oracle V) \<A> (Map.empty, Map.empty, False))
        (exec_gpv (ctree_oracle V) \<A> (Map.empty, 0, False))"
proof (rule exec_gpv_oracle_bisim_bad_full[where X = cro_tree_rel and ?bad1.0 = "\<lambda>s. snd (snd s)"
    and ?bad2.0 = "\<lambda>s. snd (snd s)"])
  show "cro_tree_rel (Map.empty, Map.empty, False) (Map.empty, 0, False)"
    by (simp add: cro_tree_rel_def ctree_rel_def node_rel_def tree_closed_def)
  show "callee_invariant (cro_oracle V) (\<lambda>s. snd (snd s))"
    by unfold_locales (auto intro: cro_oracle_flag)
  show "callee_invariant (ctree_oracle V) (\<lambda>s. snd (snd s))"
    by unfold_locales (auto intro: ctree_oracle_flag)
  fix s1 s2 x
  assume "cro_tree_rel s1 s2"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2').
     snd (snd s1') = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = b \<and> cro_tree_rel s1' s2'))
      (cro_oracle V s1 x) (ctree_oracle V s2 x)"
    by (rule cro_tree_step)
qed (simp_all add: assms lossless_cro_oracle lossless_ctree_oracle)

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

subsubsection \<open>Messages have Distinct Paths\<close>

text \<open>The path of a message determines the message. The reason is that the full blocks are
  recovered from their bytes, and the padding @{const cmac_pad} is injective on lists shorter
  than a block. Also, only the last label of a path is not @{const Inner}. These two properties
  of paths replace the prefix-freeness argument of \<^latex>\<open>\texttt{CBC-MAC}\<close>.\<close>

lemma length_cmac_pad: "length xs < 16 \<Longrightarrow> length (cmac_pad xs) = 16"
  by (simp add: cmac_pad_def)

lemma cmac_pad_inj:
  assumes "length xs < 16" and "length ys < 16" and eq: "cmac_pad xs = cmac_pad ys"
  shows "xs = ys"
proof -
  have nth80: "cmac_pad zs ! length zs = 0x80" for zs
    by (simp add: cmac_pad_def)
  have nth0: "cmac_pad zs ! i = 0" if "length zs < i" "i < 16" for zs i
    using that by (simp add: cmac_pad_def nth_append)
  have len: "length xs = length ys"
  proof (rule ccontr)
    assume "length xs \<noteq> length ys"
    then consider "length xs < length ys" | "length ys < length xs"
      by linarith
    then show False
    proof cases
      case 1
      then have "cmac_pad xs ! length ys = 0"
        using assms(2) by (rule nth0)
      then show False
        using nth80[of ys] eq by simp
    next
      case 2
      then have "cmac_pad ys ! length xs = 0"
        using assms(1) by (rule nth0)
      then show False
        using nth80[of xs] eq by simp
    qed
  qed
  have "take (length xs) (cmac_pad xs) = take (length ys) (cmac_pad ys)"
    using eq len by simp
  then show ?thesis
    by (simp add: cmac_pad_def)
qed

lemma cmac_split_len:
  fixes L :: nat
  defines "n \<equiv> max 1 ((L + 15) div 16)"
  shows "16 * (n - 1) \<le> L" and "L - 16 * (n - 1) \<le> 16" and "16 * (n - 1) < L \<or> L = 0"
  unfolding n_def by linarith+

lemma cmac_label_inj:
  assumes "length lb \<le> 16" and "length lb' \<le> 16"
    and eq:
        "(if length lb = 16 then
            (of_bytes lb :: block, Full)
          else (of_bytes (cmac_pad lb), Padded)) =
      (if length lb' = 16 then (of_bytes lb', Full) else (of_bytes (cmac_pad lb'), Padded))"
  shows "lb = lb'"
proof (cases "length lb = 16")
  case True
  then have l': "length lb' = 16" and "(of_bytes lb :: block) = of_bytes lb'"
    using eq by (auto split: if_splits)
  then have "bytes_of_block (of_bytes lb :: block) = bytes_of_block (of_bytes lb' :: block)"
    by simp
  then show ?thesis
    using True l' by (simp add: bytes_of_block_of_bytes)
next
  case False
  then have l': "length lb' \<noteq> 16" and "(of_bytes (cmac_pad lb) :: block) = of_bytes (cmac_pad lb')"
    using eq by (auto split: if_splits)
  then have "bytes_of_block (of_bytes (cmac_pad lb) :: block) =
      bytes_of_block (of_bytes (cmac_pad lb') :: block)"
    by simp
  moreover have "length lb < 16" "length lb' < 16"
    using assms(1,2) False l' by simp_all
  ultimately have "cmac_pad lb = cmac_pad lb'"
    by (simp add: bytes_of_block_of_bytes length_cmac_pad)
  then show ?thesis
    using \<open>length lb < 16\<close> \<open>length lb' < 16\<close> by (rule cmac_pad_inj[rotated 2])
qed

lemma cmac_path_parts:
  fixes m :: "byte list"
  defines "n \<equiv> max 1 ((length m + 15) div 16)"
  defines "A \<equiv> take (16 * (n - 1)) m" and "lb \<equiv> drop (16 * (n - 1)) m"
  shows "cmac_path m = map (\<lambda>x. (x, Inner)) (blocks_of A) @
      [if length lb = 16 then (of_bytes lb, Full) else (of_bytes (cmac_pad lb), Padded)]"
    and "m = A @ lb" and "length A = 16 * (n - 1)" and "length lb \<le> 16"
proof -
  have le: "16 * (n - 1) \<le> length m" and le2: "length m - 16 * (n - 1) \<le> 16"
    unfolding n_def by (rule cmac_split_len)+
  show "cmac_path m = map (\<lambda>x. (x, Inner)) (blocks_of A) @
      [if length lb = 16 then (of_bytes lb, Full) else (of_bytes (cmac_pad lb), Padded)]"
    unfolding cmac_path_def Let_def n_def A_def lb_def ..
  show "m = A @ lb"
    by (simp only: A_def lb_def append_take_drop_id)
  show "length A = 16 * (n - 1)"
    using le by (simp only: A_def length_take min_absorb2)
  show "length lb \<le> 16"
    using le2 by (simp only: lb_def length_drop)
qed

lemma cmac_path_inj: "cmac_path m = cmac_path m' \<Longrightarrow> m = m'"
proof -
  assume eq: "cmac_path m = cmac_path m'"
  define n where "n = max 1 ((length m + 15) div 16)"
  define n' where "n' = max 1 ((length m' + 15) div 16)"
  note P = cmac_path_parts[of m, folded n_def] and P' = cmac_path_parts[of m', folded n'_def]
  let ?A = "take (16 * (n - 1)) m" and ?lb = "drop (16 * (n - 1)) m"
  let ?A' = "take (16 * (n' - 1)) m'" and ?lb' = "drop (16 * (n' - 1)) m'"
  have "map (\<lambda>x. (x, Inner)) (blocks_of ?A) = map (\<lambda>x. (x, Inner)) (blocks_of ?A')"
    and lab:
        "(if length ?lb = 16 then
            (of_bytes ?lb :: block, Full)
          else (of_bytes (cmac_pad ?lb), Padded)) =
      (if length ?lb' = 16 then (of_bytes ?lb', Full) else (of_bytes (cmac_pad ?lb'), Padded))"
    using eq unfolding P(1) P'(1) by simp_all
  then have "blocks_of ?A = blocks_of ?A'"
    by (simp add: inj_on_def)
  then have A: "?A = ?A'"
    using P(3) P'(3) by (intro blocks_of_inj) simp_all
  have "?lb = ?lb'"
    using P(4) P'(4) lab by (rule cmac_label_inj)
  then show "m = m'"
    using A P(2) P'(2) by simp
qed

lemma cmac_path_ne [simp]: "cmac_path m \<noteq> []"
  by (simp add: cmac_path_def Let_def)

lemma last_cmac_path: "snd (last (cmac_path m)) \<noteq> Inner"
  by (simp add: cmac_path_def Let_def)

lemma butlast_cmac_path: "y \<in> set (butlast (cmac_path m)) \<Longrightarrow> snd y = Inner"
  by (auto simp: cmac_path_def Let_def)

text \<open>The last lemmas of this part give the length of a path. For @{text "0 < len"}, the path
  of a message of at most @{text "16 \<cdot> len"} bytes has at most @{text len} labels.\<close>

lemma length_cmac_path: "length (cmac_path m) = max 1 ((length m + 15) div 16)"
proof -
  define n where "n = max 1 ((length m + 15) div 16)"
  note P = cmac_path_parts[of m, folded n_def]
  let ?A = "take (16 * (n - 1)) m"
  have "16 * length (blocks_of ?A) = 16 * (n - 1)"
    using P(3) length_blocks_of[of ?A] by simp
  then have "length (blocks_of ?A) = n - 1"
    by simp
  moreover have "1 \<le> n"
    by (simp add: n_def)
  ultimately show ?thesis
    unfolding P(1) n_def[symmetric] by simp
qed

lemma length_cmac_path_le: "0 < len \<Longrightarrow> length m \<le> 16 * len \<Longrightarrow> length (cmac_path m) \<le> len"
  unfolding length_cmac_path by linarith

subsubsection \<open>Tree is a Random Function on Messages\<close>

lemma cmac_path_neq_inner: "snd (last Q) = Inner \<Longrightarrow> cmac_path z \<noteq> Q"
  using last_cmac_path by auto

text \<open>No path of a message is a proper prefix of another: its last label is not
  @{const Inner}.\<close>

lemma cmac_path_prefix:
  assumes "prefix (cmac_path x) (cmac_path y)"
  shows "x = y"
proof (cases "cmac_path x = cmac_path y")
  case True
  then show ?thesis
    by (rule cmac_path_inj)
next
  case False
  then obtain r where r: "cmac_path y = cmac_path x @ r" "r \<noteq> []"
    using assms by (auto simp: prefix_def)
  then have "last (cmac_path x) \<in> set (butlast (cmac_path y))"
    by (simp add: butlast_append)
  then have "snd (last (cmac_path x)) = Inner"
    by (rule butlast_cmac_path)
  then show ?thesis
    using last_cmac_path[of x] by simp
qed

text \<open>The walk to @{const cz} does not change the values of the paths of messages. Therefore
  the tree world is a random function on the messages (lemma @{text ctree_rf}).\<close>

lemma cwalk_cz_agree:
  assumes m: "(Y1, b1) \<in> set_spmf (cwalk [] cz Y b)" and closed: "cclosed Y"
    and agree: "\<forall>z. V z \<longrightarrow> T z = Y (cmac_path z)"
  shows "\<forall>z. V z \<longrightarrow> T z = Y1 (cmac_path z)"
proof (cases "Y1 = Y")
  case False
  then have e: "Y = Map.empty" "dom Y1 = {cz}"
    using cwalk_cz[OF m closed] by simp_all
  have "cmac_path z \<notin> dom Y1" for z
    using e(2) cmac_path_neq_inner[of cz z] by (simp add: cz_def)
  then show ?thesis
    using agree e(1) by (simp add: domIff)
qed (use agree in simp)

lemma ctree_rf:
  "run_gpv (ctree_oracle V) \<A> (Map.empty, 0, False) = run_gpv (rf_oracle V) \<A> Map.empty"
proof -
  let ?agree = "\<lambda>T (Y :: cnode \<rightharpoonup> block). \<forall>z. V z \<longrightarrow> T z = Y (cmac_path z)"
  let ?X = "\<lambda>(s :: (cnode \<rightharpoonup> block) \<times> nat \<times> bool) (T :: byte list \<rightharpoonup> block).
    cclosed (fst s) \<and> ?agree T (fst s)"
  have czp: "cmac_path z \<noteq> cz" for z
    by (rule cmac_path_neq_inner) (simp add: cz_def)
  have step:
      "rel_spmf (\<lambda>(a, s') (a', T'). a = a' \<and> ?X s' T') (ctree_oracle V s x) (rf_oracle V T x)"
    if X: "?X s T" for s T x
  proof -
    obtain Y k b where s: "s = (Y, k, b)"
      by (cases s)
    have closed: "cclosed Y" and agree: "?agree T Y"
      using X by (simp_all add: s)
    have tc: "tree_closed Y"
      using closed by (simp add: cclosed_def)
    show ?thesis
    proof (cases "V x")
      case V: True
      show ?thesis
      proof (cases "cmac_path x \<in> dom Y")
        case True
        then obtain w where w: "Y (cmac_path x) = Some w"
          by auto
        have "cz \<in> dom Y"
          using closed True unfolding cclosed_def by auto
        then have z: "cwalk [] cz Y b = return_spmf (Y, b)"
          using node_walk_known[OF tc, of "[]" cz] by simp
        have p: "cwalk [] (cmac_path x) Y b = return_spmf (Y, b)"
          using node_walk_known[OF tc, of "[]" "cmac_path x"] True by simp
        have "chain_val Y (cmac_path x) = w"
          using w by (simp add: chain_val_def)
        then show ?thesis
          using V w agree closed
          by (simp add: s ctree_oracle_def z p rf_oracle_def random_function.random_oracle_def)
      next
        case False
        have cont: "rel_spmf (\<lambda>(a, s') (a', T'). a = a' \<and> ?X s' T')
            (cwalk [] (cmac_path x) Y1 b1 \<bind>
                (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k, b')))
            (rf_oracle V T x)"
          if m: "(Y1, b1) \<in> set_spmf (cwalk [] cz Y b)" for Y1 b1
        proof -
          have Y1: "cclosed Y1" "cz \<in> dom Y1" "Y1 = Y \<or> (Y = Map.empty \<and> dom Y1 = {cz})"
            using cwalk_cz[OF m closed] by simp_all
          have c1: "tree_closed Y1"
            using Y1(1) by (simp add: cclosed_def)
          have c5: "cmac_path x \<notin> dom Y1"
            using Y1(3) False czp[of x] by auto
          have cc: "cclosed Y'" if "tree_closed Y'" "dom Y1 \<subseteq> dom Y'" for Y'
            unfolding cclosed_def using that Y1(2) by blast
          have c7: "?agree T Y1"
            by (rule cwalk_cz_agree[OF m closed agree])
          have "rel_spmf (\<lambda>(Y', b') (r, T'). r = Some (chain_val Y' (cmac_path x)) \<and>
              tree_closed Y' \<and> dom Y1 \<subseteq> dom Y' \<and> ?agree T' Y')
              (cwalk [] (cmac_path x) Y1 b1) (rf_oracle V T x)"
            by (rule node_walk_new[OF c1 _ V _ c5 _ cmac_path_prefix c7]) simp_all
          then have "rel_spmf (\<lambda>(a, s') (a', T'). a = a' \<and> ?X s' T')
              (cwalk [] (cmac_path x) Y1 b1 \<bind>
                  (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k, b')))
              (rf_oracle V T x \<bind> return_spmf)"
            by (rule rel_spmf_bindI) (auto intro: cc)
          then show ?thesis
            by (simp only: bind_return_spmf)
        qed
        have "rel_spmf (\<lambda>(a, s') (a', T'). a = a' \<and> ?X s' T')
            (cwalk [] cz Y b \<bind> (\<lambda>(Y1, b1). cwalk [] (cmac_path x) Y1 b1 \<bind>
              (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k, b'))))
            (rf_oracle V T x)"
          by (rule rel_spmf_bindI1) (auto intro: cont)
        then show ?thesis
          using V by (simp add: s ctree_oracle_def)
      qed
    next
      case False
      then show ?thesis
        using X by (simp add: s ctree_oracle_def rf_oracle_def)
    qed
  qed
  show ?thesis
  proof (rule run_gpv_oracle_bisim[where X = ?X])
    show "?X (Map.empty, 0, False) Map.empty"
      by (simp add: cclosed_def tree_closed_def)
  qed (rule step)
qed

subsubsection \<open>Coefficient Maps are Injective Linear Maps\<close>

text \<open>Doubling is multiplication by 2 in @{text "GF(2\<^sup>1\<^sup>2\<^sup>8)"}. Let @{text x} be the element 2,
  so that @{text "3 = 1 + x"}, @{text "5 = 1 + x\<^sup>2"} and @{text "7 = 1 + x + x\<^sup>2"}. The maps that
  occur in a collision of two inputs multiply by @{text "1, \<dots>, 7"}. Multiplication by 1 is the
  identity. All of these maps are linear, so each is injective if it maps no nonzero block to 0.
  The proofs below work on the bits of @{const dbl} and need no evaluation.
    \<^item> Doubling maps no nonzero block to 0 or to itself, and its threefold iteration has no nonzero
      fixed point. Therefore multiplication by 2, by 3 and by @{text "1 + x\<^sup>3"} is injective.
    \<^item> Multiplication by 4, 5 and 6 is a composition of these maps. First, @{text "4 = 2 \<cdot> 2"}.
      Second, @{text "5 = 3 \<cdot> 3"}, because @{text "(1 + x)\<^sup>2 = 1 + x\<^sup>2"} in characteristic 2.
      Third, @{text "6 = 2 \<cdot> 3"}.
    \<^item> Because @{text "(1 + x)(1 + x + x\<^sup>2) = 1 + x\<^sup>3"}, multiplication by 7 followed by
      multiplication by 3 is injective. Therefore multiplication by 7 is also injective.\<close>

lemma dbl_xor: "dbl (x XOR y) = dbl x XOR dbl y"
  by (simp add: dbl_def bit_xor_iff ac_simps)

lemma dbl_0 [simp]: "dbl 0 = 0"
  by (simp add: dbl_def)

lemma bit_0x87_block: "bit (0x87 :: block) n \<longleftrightarrow> n \<in> {0, 1, 2, 7}"
proof -
  have "(0x87 :: block) = 2 ^ 0 OR 2 ^ 1 OR 2 ^ 2 OR 2 ^ 7"
    by simp
  then have "bit (0x87 :: block) n \<longleftrightarrow> bit ((2 :: block) ^ 0 OR 2 ^ 1 OR 2 ^ 2 OR 2 ^ 7) n"
    by (simp only:)
  also have "\<dots> \<longleftrightarrow> n \<in> {0, 1, 2, 7}"
    by (simp only: bit_or_iff bit_exp_iff) auto
  finally show ?thesis .
qed

lemma bit_push_bit_1_block:
  "bit (push_bit 1 x) n \<longleftrightarrow> 0 < n \<and> n < 128 \<and> bit (x :: block) (n - 1)"
  by (simp only: bit_push_bit_iff) (auto dest: bit_imp_le_length)

lemma bit_dbl:
  "bit (dbl x) n \<longleftrightarrow> (0 < n \<and> n < 128 \<and> bit x (n - 1)) \<noteq> (bit x 127 \<and> n \<in> {0, 1, 2, 7})"
proof -
  have "bit (dbl x) n \<longleftrightarrow> bit (push_bit 1 x) n \<noteq> (bit x 127 \<and> bit (0x87 :: block) n)"
    by (simp only: dbl_def bit_xor_iff) simp
  then show ?thesis
    by (simp only: bit_0x87_block bit_push_bit_1_block)
qed

lemma bit_dbl_Suc: "\<not> bit x 127 \<Longrightarrow> n < 127 \<Longrightarrow> bit (dbl x) (Suc n) \<longleftrightarrow> bit x n"
  by (simp add: bit_dbl)

lemma bit_dbl_high: "8 \<le> n \<Longrightarrow> n < 128 \<Longrightarrow> bit (dbl x) n \<longleftrightarrow> bit x (n - 1)"
  by (simp add: bit_dbl)

lemma bit_periodic:
  fixes x :: block
  assumes step: "\<And>n. m \<le> n \<Longrightarrow> n + p < 128 \<Longrightarrow> bit x (n + p) \<longleftrightarrow> bit x n"
    and "m \<le> n" "n + p * k < 128"
  shows "bit x (n + p * k) \<longleftrightarrow> bit x n"
  using assms(3)
proof (induct k)
  case (Suc k)
  then show ?case
    using step[of "n + p * k"] \<open>m \<le> n\<close> by (simp add: ac_simps)
qed simp

lemma xor_eq_0_block: "(x :: block) XOR y = 0 \<longleftrightarrow> x = y"
  by (auto simp: bit_eq_iff bit_xor_iff)

lemma inj_linear_kernel:
  fixes f :: "block \<Rightarrow> block"
  assumes lin: "\<And>x y. f (x XOR y) = f x XOR f y" and ker: "\<And>x. f x = 0 \<Longrightarrow> x = 0"
  shows "inj f"
proof (rule injI)
  fix x y
  assume "f x = f y"
  then have "x XOR y = 0"
    using ker[of "x XOR y"] by (simp add: lin)
  then show "x = y"
    by (simp add: xor_eq_0_block)
qed

lemma dbl_eq_0: "dbl x = 0 \<Longrightarrow> x = 0"
proof (rule bit_word_eqI)
  fix n
  assume d: "dbl x = 0" and n: "n < LENGTH(128)"
  have a: "\<not> bit x 127"
    using bit_dbl[of x 0] d by simp
  show "bit x n \<longleftrightarrow> bit 0 n"
  proof (cases "n = 127")
    case False
    then show ?thesis
      using bit_dbl_Suc[OF a, of n] d n by simp
  qed (simp add: a)
qed

text \<open>Let @{text "a, b, c"} be the bits 127, 126, 125 of a fixed point of the threefold
  iteration. By periodicity, bits 7 to 9 equal @{text "a, c, b"}. Therefore the low bits give
  @{text "b = 0"}, @{text "a = 0"} and @{text "c = 0"}, in this order.\<close>

lemma dbl3_fixed_point:
  assumes d: "dbl (dbl (dbl x)) = x"
  shows "x = 0"
proof -
  have hi: "bit x (n + 3) \<longleftrightarrow> bit x n" if "7 \<le> n" "n + 3 < 128" for n
  proof -
    have "bit x (n + 3) \<longleftrightarrow> bit (dbl (dbl (dbl x))) (n + 3)"
      by (simp add: d)
    also have "\<dots> \<longleftrightarrow> bit x n"
      using that by (simp add: bit_dbl_high)
    finally show ?thesis .
  qed
  have p: "bit x 127 \<longleftrightarrow> bit x 7" "bit x 126 \<longleftrightarrow> bit x 9" "bit x 125 \<longleftrightarrow> bit x 8"
    using bit_periodic[where m = 7 and p = 3 and n = 7 and k = 40, OF hi]
      bit_periodic[where m = 7 and p = 3 and n = 9 and k = 39, OF hi]
      bit_periodic[where m = 7 and p = 3 and n = 8 and k = 39, OF hi]
    by simp_all
  have t: "bit (dbl x) 127 \<longleftrightarrow> bit x 126" "bit (dbl x) 126 \<longleftrightarrow> bit x 125"
    "bit (dbl (dbl x)) 127 \<longleftrightarrow> bit x 125"
    by (simp_all add: bit_dbl_high)
  have l0: "bit x 0 \<longleftrightarrow> bit x 125"
    using d bit_dbl[of "dbl (dbl x)" 0] t by simp
  have l1: "bit x 1 \<longleftrightarrow> bit x 126 \<noteq> bit x 125"
    using d bit_dbl[of "dbl (dbl x)" 1] bit_dbl[of "dbl x" 0] t by simp
  have l2: "bit x 2 \<longleftrightarrow> (bit x 127 \<noteq> bit x 126) \<noteq> bit x 125"
    using d bit_dbl[of "dbl (dbl x)" 2] bit_dbl[of "dbl x" 1] bit_dbl[of x 0] t by simp
  have l3: "bit x 3 \<longleftrightarrow> (bit x 0 \<noteq> bit x 127) \<noteq> bit x 126"
    using d bit_dbl[of "dbl (dbl x)" 3] bit_dbl[of "dbl x" 2] bit_dbl[of x 1] t by simp
  have l4: "bit x 4 \<longleftrightarrow> bit x 1 \<noteq> bit x 127"
    using d bit_dbl[of "dbl (dbl x)" 4] bit_dbl[of "dbl x" 3] bit_dbl[of x 2] t by simp
  have l5: "bit x 5 \<longleftrightarrow> bit x 2"
    using d bit_dbl[of "dbl (dbl x)" 5] bit_dbl[of "dbl x" 4] bit_dbl[of x 3] t by simp
  have l6: "bit x 6 \<longleftrightarrow> bit x 3"
    using d bit_dbl[of "dbl (dbl x)" 6] bit_dbl[of "dbl x" 5] bit_dbl[of x 4] t by simp
  have l7: "bit x 7 \<longleftrightarrow> bit x 4 \<noteq> bit x 125"
    using d bit_dbl[of "dbl (dbl x)" 7] bit_dbl[of "dbl x" 6] bit_dbl[of x 5] t by simp
  have l8: "bit x 8 \<longleftrightarrow> bit x 5 \<noteq> bit x 126"
    using d bit_dbl[of "dbl (dbl x)" 8] bit_dbl[of "dbl x" 7] bit_dbl[of x 6] t by simp
  have l9: "bit x 9 \<longleftrightarrow> bit x 6 \<noteq> bit x 127"
    using d bit_dbl[of "dbl (dbl x)" 9] bit_dbl[of "dbl x" 8] bit_dbl[of x 7] t by simp
  have b: "\<not> bit x 126"
    using p(1) l7 l4 l1 by blast
  have a: "\<not> bit x 127"
    using p(3) l8 l5 l2 b by blast
  have c: "\<not> bit x 125"
    using p(2) l9 l6 l3 l0 a b by blast
  have "\<not> bit x n" for n
  proof (induct n rule: less_induct)
    case (less n)
    show ?case
    proof (cases "n < 3")
      case True
      then show ?thesis
        using l0 l1 l2 a b c by (auto simp: less_Suc_eq numeral_eq_Suc)
    next
      case False
      then have "bit x n \<longleftrightarrow> bit (dbl (dbl (dbl x))) n"
        by (simp add: d)
      also have "\<dots> \<longleftrightarrow> n < 128 \<and> bit x (n - 3)"
        using False t a b c by (auto simp: bit_dbl numeral_3_eq_3)
      finally show ?thesis
        using less[of "n - 3"] False by simp
    qed
  qed
  then show ?thesis
    by (simp add: bit_eq_iff)
qed

text \<open>A fixed point of doubling is also a fixed point of the threefold iteration.\<close>

lemma dbl_fixed_point:
  assumes d: "dbl x = x"
  shows "x = 0"
  using dbl3_fixed_point[of x] by (simp add: d)

lemma inj_dbl: "inj dbl"
  using dbl_xor dbl_eq_0 by (rule inj_linear_kernel)

lemma inj_dbl2: "inj (\<lambda>x. dbl (dbl x))"
  using inj_compose[OF inj_dbl inj_dbl] by (simp add: comp_def)

lemma inj_xor_dbl: "inj (\<lambda>x. x XOR dbl x)"
proof (rule inj_linear_kernel)
  show "(x XOR y) XOR dbl (x XOR y) = (x XOR dbl x) XOR (y XOR dbl y)" for x y
    by (simp add: dbl_xor ac_simps)
  show "x = 0" if "x XOR dbl x = 0" for x
    using that by (simp add: xor_eq_0_block dbl_fixed_point)
qed

lemma inj_xor_dbl2: "inj (\<lambda>x. x XOR dbl (dbl x))"
proof -
  have "(\<lambda>x. x XOR dbl x) \<circ> (\<lambda>x. x XOR dbl x) = (\<lambda>x. x XOR dbl (dbl x))"
    by (simp add: fun_eq_iff dbl_xor ac_simps)
  then show ?thesis
    using inj_compose[OF inj_xor_dbl inj_xor_dbl] by simp
qed

lemma inj_dbl_xor_dbl2: "inj (\<lambda>x. dbl x XOR dbl (dbl x))"
proof -
  have "dbl \<circ> (\<lambda>x. x XOR dbl x) = (\<lambda>x. dbl x XOR dbl (dbl x))"
    by (simp add: fun_eq_iff dbl_xor)
  then show ?thesis
    using inj_compose[OF inj_dbl inj_xor_dbl] by simp
qed

lemma inj_xor_dbl_xor_dbl2: "inj (\<lambda>x. x XOR dbl x XOR dbl (dbl x))"
proof (rule inj_on_imageI2)
  have "inj (\<lambda>x. x XOR dbl (dbl (dbl x)))"
  proof (rule inj_linear_kernel)
    show "(x XOR y) XOR dbl (dbl (dbl (x XOR y))) =
        (x XOR dbl (dbl (dbl x))) XOR (y XOR dbl (dbl (dbl y)))" for x y
      by (simp add: dbl_xor ac_simps)
    show "x = 0" if "x XOR dbl (dbl (dbl x)) = 0" for x
      using that by (simp add: xor_eq_0_block dbl3_fixed_point)
  qed
  moreover have "(\<lambda>x. x XOR dbl x) \<circ> (\<lambda>x. x XOR dbl x XOR dbl (dbl x)) =
      (\<lambda>x. x XOR dbl (dbl (dbl x)))"
    by (simp add: fun_eq_iff dbl_xor ac_simps)
  ultimately show "inj ((\<lambda>x. x XOR dbl x) \<circ> (\<lambda>x. x XOR dbl x XOR dbl (dbl x)))"
    by simp
qed

text \<open>The function @{text cmac_coeff} is the coefficient map of a collision between a node of
  kind @{text i} and a node of kind @{text i'}. The value @{text b} says that exactly one of the
  two nodes has the parent @{const cz}.\<close>

definition cmac_coeff :: "bool \<Rightarrow> cmac_kind \<Rightarrow> cmac_kind \<Rightarrow> block \<Rightarrow> block" where
  "cmac_coeff b i i' e = (if b then e else 0) XOR cmac_mask i e XOR cmac_mask i' e"

lemma inj_cmac_coeff:
  assumes "b \<or> i \<noteq> i'"
  shows "inj (cmac_coeff b i i')"
proof -
  have pf1: "inj (\<lambda>e. e XOR dbl (dbl e) XOR dbl e)"
    using inj_xor_dbl_xor_dbl2 by (simp add: ac_simps)
  have pf2: "inj (\<lambda>e. dbl (dbl e) XOR dbl e)"
    using inj_dbl_xor_dbl2 by (simp add: ac_simps)
  note injs =
      inj_dbl inj_dbl2 inj_xor_dbl inj_xor_dbl2 inj_dbl_xor_dbl2 inj_xor_dbl_xor_dbl2 pf1 pf2
  have T: "inj (cmac_coeff True j j')" for j j'
    by (cases j; cases j') (simp_all add: cmac_coeff_def[abs_def] cmac_mask_def injs)
  have F: "inj (cmac_coeff False j j')" if "j \<noteq> j'" for j j'
    using that by (cases j; cases j') (simp_all add: cmac_coeff_def[abs_def] cmac_mask_def injs)
  show ?thesis
  proof (cases b)
    case True
    then show ?thesis
      using T by simp
  next
    case False
    then show ?thesis
      using F assms by simp
  qed
qed

subsubsection \<open>Invariant of the Tree World\<close>

text \<open>A node is nonempty and has at most @{text len} labels. All labels but the last are
  @{const Inner}. Therefore every parent other than @{text "[]"} is an inner node.\<close>

definition cnode_ok :: "nat \<Rightarrow> cnode \<Rightarrow> bool" where
  "cnode_ok len Q \<longleftrightarrow> Q \<noteq> [] \<and> length Q \<le> len \<and> (\<forall>a \<in> set (butlast Q). snd a = Inner)"

definition ctree_inv :: "nat \<Rightarrow> (cnode \<rightharpoonup> block) \<times> nat \<times> bool \<Rightarrow> bool" where
  "ctree_inv len s \<longleftrightarrow> cclosed (fst s) \<and> finite (dom (fst s)) \<and> card (dom (fst s)) \<le> len * fst
      (snd s) + 1 \<and>
    (\<forall>Q \<in> dom (fst s). cnode_ok len Q) \<and> (snd (snd s) \<longrightarrow> ccoll (fst s))"

lemma cnode_ok_take:
  assumes "length (cmac_path x) \<le> len" and "Suc 0 \<le> n" and "n \<le> length (cmac_path x)"
  shows "cnode_ok len (take n (cmac_path x))"
proof -
  let ?p = "cmac_path x"
  have ne: "take n ?p \<noteq> []"
    using assms(2,3) by (cases ?p) auto
  have "butlast (take n ?p) = take (n - 1) (butlast ?p)"
    using assms(2,3) by (simp add: butlast_take take_butlast)
  then have "set (butlast (take n ?p)) \<subseteq> set (butlast ?p)"
    by (simp add: set_take_subset)
  then have "\<forall>a \<in> set (butlast (take n ?p)). snd a = Inner"
    using butlast_cmac_path by blast
  then show ?thesis
    using ne assms(1) by (simp add: cnode_ok_def)
qed

lemma ctree_inv_oracle:
  assumes len: "0 < len" and Vlen: "\<And>x. V x \<Longrightarrow> length (cmac_path x) \<le> len"
  shows "callee_invariant (ctree_oracle V) (ctree_inv len)"
proof unfold_locales
  fix s x y s'
  assume step: "(y, s') \<in> set_spmf (ctree_oracle V s x)" and inv: "ctree_inv len s"
  obtain Y k b where s: "s = (Y, k, b)"
    by (cases s)
  have closed: "cclosed Y" and fin: "finite (dom Y)" and card: "card (dom Y) \<le> len * k + 1"
    and nodes: "\<forall>Q \<in> dom Y. cnode_ok len Q" and coll: "b \<longrightarrow> ccoll Y"
    using inv by (simp_all add: s ctree_inv_def)
  show "ctree_inv len s'"
  proof (cases "V x")
    case True
    then obtain Y1 b1 Y' b' where m1: "(Y1, b1) \<in> set_spmf (cwalk [] cz Y b)"
      and m2: "(Y', b') \<in> set_spmf (cwalk [] (cmac_path x) Y1 b1)" and s': "s' = (Y', Suc k, b')"
      using step by (auto simp: s ctree_oracle_def)
    have Z: "cclosed Y1" "cz \<in> dom Y1" "b1 = b" "Y1 = Y \<or> (Y = Map.empty \<and> dom Y1 = {cz})"
      using cwalk_cz[OF m1 closed] by simp_all
    have I1: "dom Y1 \<subseteq> dom Y \<union> {cz} \<and> ((b \<longrightarrow> ccoll Y) \<longrightarrow> b1 \<longrightarrow> ccoll Y1)"
      using Z(3,4) coll by (auto simp: node_coll_def)
    let ?p = "cmac_path x"
    let ?N = "(\<lambda>n. take n ?p) ` {Suc 0..length ?p}"
    have I2: "tree_closed Y' \<and> dom Y1 \<subseteq> dom Y' \<and> dom Y' \<subseteq> dom Y1 \<union> ?N \<and>
        ((b1 \<longrightarrow> ccoll Y1) \<longrightarrow> b' \<longrightarrow> ccoll Y')"
      using node_walk_inv[OF m2 _ disjI1[OF refl] label_stable_cz[OF Z(2)]] Z(1)
      by (simp add: cclosed_def)
    have closed': "cclosed Y'"
      using I2 Z(2) by (auto simp: cclosed_def)
    have sub: "dom Y' \<subseteq> (dom Y \<union> {cz}) \<union> ?N"
      using I1 I2 by blast
    have finN: "finite ?N" and cardN: "card ?N \<le> len"
      using card_image_le[of "{Suc 0..length ?p}" "\<lambda>n. take n ?p"] Vlen[OF True] by simp_all
    have cardZ: "card (dom Y \<union> {cz}) \<le> len * k + 1"
    proof (cases "dom Y = {}")
      case True
      then show ?thesis
        by simp
    next
      case False
      then have "cz \<in> dom Y"
        using closed by (simp add: cclosed_def)
      then show ?thesis
        using card by (simp add: insert_absorb)
    qed
    have finU: "finite ((dom Y \<union> {cz}) \<union> ?N)"
      using fin finN by simp
    have fin': "finite (dom Y')"
      using sub finU by (rule finite_subset)
    have "card (dom Y') \<le> card ((dom Y \<union> {cz}) \<union> ?N)"
      using sub finU by (rule card_mono[rotated])
    also have "\<dots> \<le> card (dom Y \<union> {cz}) + card ?N"
      by (rule card_Un_le)
    also have "\<dots> \<le> len * Suc k + 1"
      using cardZ cardN by simp
    finally have card': "card (dom Y') \<le> len * Suc k + 1" .
    have nodes': "cnode_ok len Q" if "Q \<in> dom Y'" for Q
    proof -
      have "Q \<in> dom Y \<or> Q = cz \<or> Q \<in> ?N"
        using sub that by blast
      then show ?thesis
      proof (elim disjE)
        assume "Q \<in> dom Y"
        then show ?thesis
          using nodes by blast
      next
        assume "Q = cz"
        then show ?thesis
          using len by (simp add: cnode_ok_def cz_def)
      next
        assume "Q \<in> ?N"
        then obtain n where "Suc 0 \<le> n" "n \<le> length ?p" "Q = take n ?p"
          by auto
        then show ?thesis
          using cnode_ok_take[OF Vlen[OF True]] by simp
      qed
    qed
    show ?thesis
      using I1 I2 closed' fin' card' nodes' coll by (simp add: s' ctree_inv_def)
  next
    case False
    then show ?thesis
      using step inv by (simp add: s ctree_oracle_def)
  qed
qed simp

subsubsection \<open>Shifting the Values of the Inner Nodes\<close>

text \<open>The answers are the values of last nodes, which are not shifted. Therefore a collision
  has the same probability in the final tree and in the shifted final tree.\<close>

lemma ctree_oracle_shift:
  "map_spmf (\<lambda>s. ccoll (cshift d (fst (snd s)))) (exec_gpv (ctree_oracle V) \<A> (Map.empty, 0, False))
    = map_spmf (\<lambda>s. ccoll (fst (snd s))) (exec_gpv (ctree_oracle V) \<A> (Map.empty, 0, False))"
proof -
  let ?X = "\<lambda>(s1 :: (cnode \<rightharpoonup> block) \<times> nat \<times> bool) (s2 :: (cnode \<rightharpoonup> block) \<times> nat \<times> bool).
    fst s2 = cshift d (fst s1)"
  have step: "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> ?X s1' s2') (ctree_oracle V s1 x)
      (ctree_oracle V s2 x)"
    if X: "?X s1 s2" for s1 s2 x
  proof -
    obtain Y k b k2 b2 where s1: "s1 = (Y, k, b)" and s2: "s2 = (cshift d Y, k2, b2)"
      using X by (cases s1; cases s2) auto
    have cont: "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> ?X s1' s2')
        (cwalk [] (cmac_path x) Y1 b1 \<bind>
            (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k, b')))
        (cwalk [] (cmac_path x) Y2 b2' \<bind>
            (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' (cmac_path x)), Y', Suc k2, b')))"
      if "Y2 = cshift d Y1" for Y1 b1 Y2 b2'
      unfolding that by (rule rel_spmf_bindI[OF node_walk_shift])
        (auto simp: chain_val_node_shift last_cmac_path)
    show ?thesis
    proof (cases "V x")
      case True
      then show ?thesis
        by (simp add: s1 s2 ctree_oracle_def)
          (rule rel_spmf_bindI[OF node_walk_shift], auto intro: cont)
    next
      case False
      then show ?thesis
        by (simp add: s1 s2 ctree_oracle_def)
    qed
  qed
  show ?thesis
    unfolding spmf_rel_eq[symmetric] spmf_rel_map
    by (rule rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = ?X, OF _ step]]) auto
qed

subsubsection \<open>Counting the Shifts that make Two Nodes collide\<close>

lemma cin_cshift_cong:
  "d1 (butlast Q) = d2 (butlast Q) \<Longrightarrow> d1 cz = d2 cz \<Longrightarrow> cin (cshift d1 Y) Q = cin (cshift d2 Y) Q"
  using chain_val_shift_cong[of d1 "butlast Q" d2] chain_val_shift_cong[of d1 cz d2]
  by (simp add: node_in_def)

lemma cin_cshift_split:
  "cin (cshift d Y) Q = fst (last Q) XOR cmac_mask (snd (last Q)) (chain_val (cshift d Y) cz) XOR
      chain_val (cshift d Y) (butlast Q)"
  by (simp add: node_in_def mlabel_def xor.assoc)

text \<open>Let the parent of @{text Q} be an inner node other than @{const cz} that is not the
  parent of @{text Q'}. Then the collision fixes the shift of that parent.\<close>

lemma cshift_card_private:
  assumes finD: "finite D" and D: "\<And>d e. d \<in> D \<Longrightarrow> d(butlast Q := e) \<in> D"
    and P: "butlast Q \<in> dom Y" "butlast Q \<noteq> []" "snd (last (butlast Q)) = Inner" "butlast Q \<noteq> cz"
      "butlast Q \<noteq> butlast Q'"
  shows "card {d \<in> D. cin (cshift d Y) Q = cin (cshift d Y) Q'} * 2 ^ 128 \<le> card D"
proof (rule card_fix_coord[OF finD D])
  let ?P = "butlast Q"
  fix d1 d2
  assume F1: "cin (cshift d1 Y) Q = cin (cshift d1 Y) Q'" and F2:
      "cin (cshift d2 Y) Q = cin (cshift d2 Y) Q'"
    and off: "\<forall>z. z \<noteq> ?P \<longrightarrow> d1 z = d2 z"
  have z: "d1 cz = d2 cz" and p': "d1 (butlast Q') = d2 (butlast Q')"
    using off P(4,5) by auto
  have Q': "cin (cshift d1 Y) Q' = cin (cshift d2 Y) Q'"
    by (rule cin_cshift_cong[OF p' z])
  have m: "chain_val (cshift d1 Y) cz = chain_val (cshift d2 Y) cz"
    using z by (rule chain_val_shift_cong)
  let ?c = "fst (last Q) XOR cmac_mask (snd (last Q)) (chain_val (cshift d1 Y) cz) XOR
    chain_val Y ?P"
  note inner = chain_val_shift_inner[OF P(1,2), where S = "\<lambda>Q. snd (last Q) = Inner", OF P(3)]
  have e1: "cin (cshift d1 Y) Q = ?c XOR d1 ?P"
    using inner[of d1] by (simp add: cin_cshift_split xor.assoc)
  have e2: "cin (cshift d2 Y) Q = ?c XOR d2 ?P"
    using inner[of d2] m by (simp add: cin_cshift_split xor.assoc)
  have "?c XOR d1 ?P = ?c XOR d2 ?P"
    using F1 F2 Q' e1 e2 by simp
  then show "d1 ?P = d2 ?P"
    by (simp only: xor_left_cancel_block)
qed

lemma xor4_block: "((a :: block) XOR b = c XOR d) \<longleftrightarrow> (a XOR c = b XOR d)"
  by (auto simp: bit_eq_iff bit_xor_iff)

text \<open>Otherwise the two parents are equal, or both are in @{text "{[], cz}"}. In this case, the
  collision is an equation for the shifted value of @{const cz} under the coefficient map.\<close>

lemma cin_cshift_eq_coeff:
  assumes par: "butlast Q = butlast Q' \<or> (butlast Q \<in> {[], cz} \<and> butlast Q' \<in> {[], cz})"
  shows "cin (cshift d Y) Q = cin (cshift d Y) Q' \<longleftrightarrow>
    cmac_coeff (butlast Q \<noteq> butlast Q') (snd (last Q)) (snd (last Q')) (chain_val (cshift d Y) cz) =
        fst (last Q) XOR fst (last Q')"
proof -
  let ?e = "chain_val (cshift d Y) cz"
  let ?m = "cmac_mask (snd (last Q)) ?e" and ?m' = "cmac_mask (snd (last Q')) ?e"
  let ?c = "chain_val (cshift d Y) (butlast Q)" and ?c' = "chain_val (cshift d Y) (butlast Q')"
  have c: "?c XOR ?c' = (if butlast Q \<noteq> butlast Q' then ?e else 0)"
  proof (cases "butlast Q = butlast Q'")
    case False
    then have "(butlast Q = [] \<and> butlast Q' = cz) \<or> (butlast Q = cz \<and> butlast Q' = [])"
      using par by auto
    then show ?thesis
      using False by auto
  qed simp
  have "cin (cshift d Y) Q = cin (cshift d Y) Q' \<longleftrightarrow> (fst (last Q) XOR ?m) XOR ?c =
      (fst (last Q') XOR ?m') XOR ?c'"
    by (simp add: cin_cshift_split xor.assoc)
  also have "\<dots> \<longleftrightarrow> (fst (last Q) XOR ?m) XOR (fst (last Q') XOR ?m') = ?c XOR ?c'"
    by (rule xor4_block)
  also have "\<dots> \<longleftrightarrow> (?c XOR ?c') XOR ?m XOR ?m' = fst (last Q) XOR fst (last Q')"
    by (auto simp: bit_eq_iff bit_xor_iff)
  finally show ?thesis
    unfolding c cmac_coeff_def .
qed

lemma cshift_card_cz:
  assumes finD: "finite D" and D: "\<And>d e. d \<in> D \<Longrightarrow> d(cz := e) \<in> D" and z: "cz \<in> dom Y"
    and par: "butlast Q = butlast Q' \<or> (butlast Q \<in> {[], cz} \<and> butlast Q' \<in> {[], cz})"
    and Q: "Q \<noteq> []" "Q' \<noteq> []" "Q \<noteq> Q'"
  shows "card {d \<in> D. cin (cshift d Y) Q = cin (cshift d Y) Q'} * 2 ^ 128 \<le> card D"
proof -
  let ?e = "\<lambda>d. chain_val (cshift d Y) cz"
  let ?b = "butlast Q \<noteq> butlast Q'"
  let ?i = "snd (last Q)" and ?i' = "snd (last Q')"
  note key = cin_cshift_eq_coeff[OF par]
  show ?thesis
  proof (cases "?b \<or> ?i \<noteq> ?i'")
    case True
    have inj: "inj (cmac_coeff ?b ?i ?i')"
      using True by (rule inj_cmac_coeff)
    show ?thesis
    proof (rule card_fix_coord[OF finD D])
      fix d1 d2
      assume F1: "cin (cshift d1 Y) Q = cin (cshift d1 Y) Q'" and F2:
          "cin (cshift d2 Y) Q = cin (cshift d2 Y) Q'"
      have "cmac_coeff ?b ?i ?i' (?e d1) = cmac_coeff ?b ?i ?i' (?e d2)"
        using F1 F2 key by simp
      then have "?e d1 = ?e d2"
        by (rule injD[OF inj])
      moreover have "?e d = chain_val Y cz XOR d cz" for d
        using z by (rule chain_val_shift_inner) (simp_all add: cz_def)
      ultimately show "d1 cz = d2 cz"
        by (simp add: xor_left_cancel_block)
    qed
  next
    case False
    then have same: "butlast Q = butlast Q'" and ii: "?i = ?i'"
      by auto
    have "\<not> cin (cshift d Y) Q = cin (cshift d Y) Q'" for d
    proof
      assume "cin (cshift d Y) Q = cin (cshift d Y) Q'"
      then have "fst (last Q) = fst (last Q')"
        using same ii by (simp add: cin_cshift_split xor.assoc xor_right_cancel_block)
      then have "last Q = last Q'"
        using ii by (simp add: prod_eq_iff)
      then have "Q = Q'"
        by (rule butlast_last_eqI[OF Q(1,2) same])
      then show False
        using Q(3) by simp
    qed
    then show ?thesis
      by simp
  qed
qed

lemma cshift_pair_card:
  assumes finD: "finite D" and D: "\<And>d P e. d \<in> D \<Longrightarrow> length P \<le> len \<Longrightarrow> d(P := e) \<in> D"
    and closed: "cclosed Y" and nodes: "\<forall>Q \<in> dom Y. cnode_ok len Q"
    and Q: "Q \<in> dom Y" "Q' \<in> dom Y" "Q \<noteq> Q'"
  shows "card {d \<in> D. cin (cshift d Y) Q = cin (cshift d Y) Q'} * 2 ^ 128 \<le> card D"
proof -
  have parent: "butlast R \<in> dom Y \<and> snd (last (butlast R)) = Inner \<and> length (butlast R) \<le> len"
    if R: "R \<in> dom Y" "butlast R \<noteq> []" for R
  proof -
    have ok: "R \<noteq> []" "length R \<le> len" "\<forall>a \<in> set (butlast R). snd a = Inner"
      using nodes R(1) by (simp_all add: cnode_ok_def)
    have "R = butlast R @ [last R]"
      using ok(1) by simp
    then have "butlast R \<in> dom Y"
      using tree_closed_prefix[of Y "butlast R" "[last R]"] closed R by (simp add: cclosed_def)
    moreover have "last (butlast R) \<in> set (butlast R)"
      using R(2) by simp
    ultimately show ?thesis
      using ok by simp
  qed
  have ne: "Q \<noteq> []" "Q' \<noteq> []" and lenQ: "length Q \<le> len"
    using nodes Q by (simp_all add: cnode_ok_def)
  have z: "cz \<in> dom Y"
    using closed Q(1) unfolding cclosed_def by auto
  have Dz: "d(cz := e) \<in> D" if "d \<in> D" for d e
    using D[OF that, of cz] lenQ ne(1) by (cases Q) (simp_all add: cz_def)
  consider (A) "butlast Q \<noteq> []" "butlast Q \<noteq> cz" "butlast Q \<noteq> butlast Q'"
    | (B) "butlast Q' \<noteq> []" "butlast Q' \<noteq> cz" "butlast Q' \<noteq> butlast Q"
    | (C) "butlast Q = butlast Q' \<or> (butlast Q \<in> {[], cz} \<and> butlast Q' \<in> {[], cz})"
    by (cases "butlast Q = butlast Q'") auto
  then show ?thesis
  proof cases
    case A
    note p = parent[OF Q(1) A(1)]
    show ?thesis
      by (rule cshift_card_private[OF finD]) (use D p A in auto)
  next
    case B
    note p = parent[OF Q(2) B(1)]
    have "card {d \<in> D. cin (cshift d Y) Q' = cin (cshift d Y) Q} * 2 ^ 128 \<le> card D"
      by (rule cshift_card_private[OF finD]) (use D p B in auto)
    then show ?thesis
      by (simp only: eq_commute)
  next
    case C
    show ?thesis
      by (rule cshift_card_cz[OF finD Dz z C ne Q(3)])
  qed
qed

text \<open>The proof averages over the shifts with @{text shift_average_bound}. The shifts are
  those of \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close> that vanish on nodes longer than @{text len}. For each
  outcome, @{text node_coll_card} bounds the probability of a collision.\<close>

lemma ctree_coll_bound:
  assumes len: "0 < len" and Vlen: "\<And>x. V x \<Longrightarrow> length (cmac_path x) \<le> len"
    and bound: "interaction_any_bounded_by \<A> q"
  shows "spmf
      (map_spmf (\<lambda>s. ccoll (fst (snd s))) (exec_gpv (ctree_oracle V) \<A> (Map.empty, 0, False)))
      True
    \<le> (real q * real len + 1) ^ 2 / 2 ^ 129"
proof -
  let ?G = "exec_gpv (ctree_oracle V) \<A> (Map.empty, 0, False)"
  let ?D = "shifts (Suc len) :: (cnode \<Rightarrow> block) set"
  have inv: "callee_invariant (ctree_oracle V) (ctree_inv len)"
    using len Vlen by (rule ctree_inv_oracle)
  have cnt: "fst (snd s') \<le> Suc (fst (snd s))" if "(y, s') \<in> set_spmf (ctree_oracle V s x)" for s
      x y s'
    using that by (cases s) (auto simp: ctree_oracle_def split: if_splits)
  have D: "d(P := e) \<in> ?D" if "d \<in> ?D" "length P \<le> len" for d P e
    using that by (simp add: shifts_upd)
  have "spmf (map_spmf (\<lambda>s. ccoll (fst (snd s))) ?G) True \<le> real (q * len + 1) ^ 2 / 2 ^ 129"
  proof (rule shift_average_bound[OF finite_shifts shifts_nonempty ctree_oracle_shift])
    fix x
    assume x: "x \<in> set_spmf ?G"
    obtain a s where xs: "x = (a, s)"
      by (cases x)
    have I: "ctree_inv len s"
      using callee_invariant_on.exec_gpv_invariant[OF inv x[unfolded xs]]
      by (simp add: ctree_inv_def cclosed_def tree_closed_def)
    have "fst (snd s) \<le> q + fst (snd (Map.empty :: cnode \<rightharpoonup> block, 0 :: nat, False))"
      by (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF bound x[unfolded xs]])
        (auto intro: cnt)
    then have k: "fst (snd s) \<le> q"
      by simp
    have "card (dom (fst s)) \<le> len * fst (snd s) + 1"
      using I by (simp add: ctree_inv_def)
    also have "\<dots> \<le> q * len + 1"
      using k by simp
    finally have c: "card (dom (fst s)) \<le> q * len + 1" .
    have inv': "cclosed (fst s)" "finite (dom (fst s))" "\<forall>Q \<in> dom (fst s). cnode_ok len Q"
      using I by (simp_all add: ctree_inv_def)
    have "card {d \<in> ?D. ccoll (cshift d (fst s))} * 2 ^ 129 \<le> card (dom (fst s)) ^ 2 * card ?D"
      by (rule node_coll_card[OF finite_shifts inv'(2)])
        (rule cshift_pair_card[OF finite_shifts D inv'(1,3)])
    also have "\<dots> \<le> (q * len + 1) ^ 2 * card ?D"
      using c by (simp add: power_mono)
    finally show
        "card {d \<in> ?D. ccoll (cshift d (fst (snd x)))} * 2 ^ 129 \<le> (q * len + 1) ^ 2 * card ?D"
      by (simp add: xs)
  qed
  then show ?thesis
    by (simp only: of_nat_add of_nat_mult of_nat_1)
qed

subsubsection \<open>CMAC is a PRF\<close>

text \<open>The reduction @{text cmac_reduction} of the theorem has a state. The state is empty until
  the first admissible message. For that message, the reduction queries the cipher at the block 0
  and stores the answer. The answer gives the subkeys for all messages.

  For every admissible message, the reduction queries the cipher once for each block. A message
  of at most @{text len} blocks, with @{text "0 < len"}, takes at most @{text len} such queries.
  Therefore the reduction makes at most @{text "q \<cdot> len + 1"} queries (lemma
  @{text cmac_reduction_bounded}).\<close>

lemma cmac_blocks_bounded:
  assumes "length m \<le> 16 * len" and "0 < len" and "length zs \<le> 1"
  shows "interaction_any_bounded_by
    (cbc_mac_gpv (blocks_of (take (16 * (max 1 ((length m + 15) div 16) - 1)) m) @ zs))
    (enat len)"
proof -
  let ?n = "max 1 ((length m + 15) div 16)"
  have key: "length (blocks_of (take (16 * (?n - 1)) m)) = ?n - 1"
  proof -
    have "length (take (16 * (?n - 1)) m) = 16 * (?n - 1)"
      by simp
    then show ?thesis
      using length_blocks_of[of "take (16 * (?n - 1)) m"] by simp
  qed
  have n: "?n \<le> len"
    using assms by linarith
  have ar: "B + z \<le> len" if "B = N - 1" and "N \<le> len" and "1 \<le> N" and "z \<le> 1"
    for B N z :: nat
    using that by arith
  show ?thesis
    by (rule any_bounded_mono[OF cbc_mac_gpv_bounded])
      (simp only: length_append; rule ar[OF key n _ assms(3)]; simp)
qed

lemma cmac_keyed_gpv_bounded:
  assumes "length m \<le> 16 * len" and "0 < len"
  shows "interaction_any_bounded_by (cmac_keyed_gpv l m) (enat len)"
  unfolding cmac_keyed_gpv_def Let_def by (rule cmac_blocks_bounded[OF assms]) simp

lemma cmac_keyed_gpv_lossless: "lossless_gpv \<I>_full (cmac_keyed_gpv l m)"
  unfolding cmac_keyed_gpv_def Let_def by (rule cbc_mac_gpv_lossless)

text \<open>An induction on the number of queries of the adversary proves the bound on the queries.
  The next two lemmas give the step of the induction. The first lemma states that a gpv is its
  first step followed by the rest. By the second lemma, a bound for @{const inline} follows from
  the bounds after the first query of the adversary. The third lemma is the induction. Its bound
  has the query for the subkeys only if the state is empty.\<close>

lemma gpv_first_step:
  "g = lift_spmf (the_gpv g) \<bind> (\<lambda>r. case r of Pure x \<Rightarrow> Done x | IO m c \<Rightarrow> Pause m c)"
proof (rule gpv.expand)
  have "the_gpv (case r of Pure x \<Rightarrow> Done x | IO m c \<Rightarrow> Pause m c) = return_spmf r"
    for r :: "('a, 'b, 'c \<Rightarrow> ('a, 'b, 'c) gpv) generat"
    by (cases r) simp_all
  then show "the_gpv g = the_gpv (lift_spmf (the_gpv g) \<bind>
      (\<lambda>r. case r of Pure x \<Rightarrow> Done x | IO m c \<Rightarrow> Pause m c))"
    by (simp add: bind_gpv_sel bind_map_spmf o_def del: bind_gpv_sel')
qed

lemma any_bounded_inline_step:
  assumes "\<And>m c. IO m c \<in> set_spmf (the_gpv \<A>) \<Longrightarrow>
      interaction_any_bounded_by (callee s m \<bind> (\<lambda>(y, s'). inline callee (c y) s')) n"
  shows "interaction_any_bounded_by (inline callee \<A> s) n"
proof -
  have "interaction_any_bounded_by
      (inline callee (case r of Pure x \<Rightarrow> Done x | IO m c \<Rightarrow> Pause m c) s) n"
    if "r \<in> set_spmf (the_gpv \<A>)" for r
    using that assms by (cases r) simp_all
  then show ?thesis
    by (subst gpv_first_step[of \<A>]) (simp add: map_lift_spmf[symmetric])
qed

lemma cmac_inline_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)" and "0 < len"
  shows "interaction_any_bounded_by (inline (cmac_callee (\<lambda>m. length m \<le> 16 * len)) \<A> s)
    (enat (q * len + (if s = None then 1 else 0)))"
  using assms(1)
proof (induction q arbitrary: \<A> s)
  case 0
  show ?case
    by (rule any_bounded_inline_step)
      (use interaction_bounded_by_contD[OF 0] in \<open>auto simp: zero_enat_def[symmetric]\<close>)
next
  case (Suc q)
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  let ?C = "cmac_callee ?V"
  show ?case
  proof (rule any_bounded_inline_step)
    fix m c
    assume io: "IO m c \<in> set_spmf (the_gpv \<A>)"
    have c: "interaction_any_bounded_by (c y) (enat q)" for y
      using interaction_bounded_by_contD[OF Suc.prems io, of y] by (simp add: one_enat_def)
    have keyed: "interaction_any_bounded_by
        (cmac_keyed_gpv l m \<bind> (\<lambda>t. inline ?C (c (Some t)) (Some l))) (enat (len + q * len))"
      if "?V m" for l
      by (rule any_bounded_bind[OF cmac_keyed_gpv_bounded[OF that assms(2)]])
        (use Suc.IH[OF c, of _ "Some l"] in simp)
    consider (refused) "\<not> ?V m" | (first) "?V m" "s = None" | (later) l where "?V m" "s = Some l"
      by (cases s) auto
    then show "interaction_any_bounded_by (?C s m \<bind> (\<lambda>(y, s'). inline ?C (c y) s'))
        (enat (Suc q * len + (if s = None then 1 else 0)))"
    proof cases
      case refused
      have "interaction_any_bounded_by (inline ?C (c None) s)
          (enat (Suc q * len + (if s = None then 1 else 0)))"
        by (rule any_bounded_mono[OF Suc.IH[OF c]]) simp
      with refused show ?thesis
        by (simp add: cmac_callee_def)
    next
      case first
      have "interaction_any_bounded_by (Pause 0 Done \<bind>
          (\<lambda>l. cmac_keyed_gpv l m \<bind> (\<lambda>t. inline ?C (c (Some t)) (Some l))))
          (enat (Suc (len + q * len)))"
        by (rule any_bounded_Pause_bind) (rule keyed[OF first(1)])
      then show ?thesis
        using first by (simp add: cmac_callee_def bind_gpv_assoc)
    next
      case later
      then show ?thesis
        using keyed[OF later(1), of l] by (simp add: cmac_callee_def bind_gpv_assoc)
    qed
  qed
qed

lemma cmac_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)" and "0 < len"
  shows "interaction_any_bounded_by (cmac_reduction (\<lambda>m. length m \<le> 16 * len) \<A>)
    (enat (q * len + 1))"
  unfolding cmac_reduction_def
  by (rule any_bounded_bind_Done) (use cmac_inline_bounded[OF assms, of None] in auto)

lemma cmac_reduction_lossless:
  "lossless_gpv \<I>_full \<A> \<Longrightarrow> lossless_gpv \<I>_full (cmac_reduction V \<A>)"
  unfolding cmac_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all)
    (auto simp: cmac_callee_def split: option.split
      intro!: lossless_bind_gpvI cmac_keyed_gpv_lossless)

text \<open>The oracle @{text cmac_red_oracle} answers one message as the reduction does. It runs
  the callee of the reduction with an oracle for the cipher. A run of the reduction is a run of
  the adversary with this oracle (lemma @{text run_cmac_reduction}).\<close>

definition cmac_red_oracle :: "('s \<Rightarrow> block \<Rightarrow> (block \<times> 's) spmf) \<Rightarrow> (byte list \<Rightarrow> bool) \<Rightarrow>
    block option \<times> 's \<Rightarrow> byte list \<Rightarrow> (block option \<times> block option \<times> 's) spmf" where
  "cmac_red_oracle orac V = (\<lambda>(s, \<sigma>) m.
     map_spmf (\<lambda>((x, s'), \<sigma>'). (x, s', \<sigma>')) (exec_gpv orac (cmac_callee V s m) \<sigma>))"

lemma run_cmac_reduction:
  "run_gpv orac (cmac_reduction V \<A>) \<sigma> = run_gpv (cmac_red_oracle orac V) \<A> (None, \<sigma>)"
  unfolding cmac_reduction_def exec_gpv_bind exec_gpv_inline cmac_red_oracle_def
  by (simp add: split_def o_def map_spmf_conv_bind_spmf)

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The next two lemmas are step (R). Let the cipher be the oracle. Then the state of the
  reduction is empty or holds the value of the cipher at the block 0. Therefore the reduction
  answers every admissible message with its tag, and it plays the real game of
  @{text mac_prf_advantage}.\<close>

lemma exec_prf_cmac_keyed_gpv:
  "exec_gpv (cipher_prf.prf_oracle k) (cmac_keyed_gpv (cipher k 0) x) () =
      return_spmf (mac_tag \<C>\<M>\<A>\<C> (cipher k) x, ())"
  by (simp add: cmac_keyed_gpv_def exec_prf_cbc_mac_gpv cbc_mac_mode_def
      cmac_mode_def cmac_def cmac_subkeys_def Let_def)

lemma cmac_reduction_game_0:
  "cipher_prf.game_0 (cmac_reduction V \<A>) =
      key_gen \<bind> (\<lambda>k. run_gpv (mac_oracle \<C>\<M>\<A>\<C> V k) \<A> ())"
proof -
  have "run_gpv (cmac_red_oracle (cipher_prf.prf_oracle k) V) \<A> (None, ()) =
      run_gpv (mac_oracle \<C>\<M>\<A>\<C> V k) \<A> ()" for k
  proof (rule run_gpv_oracle_bisim[where X = "\<lambda>s1 _. fst s1 \<in> {None, Some (cipher k 0)}"])
    fix s1 :: "block option \<times> unit" and s2 :: unit and x
    assume "fst s1 \<in> {None, Some (cipher k 0)}"
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> fst s1' \<in> {None, Some (cipher k 0)})
        (cmac_red_oracle (cipher_prf.prf_oracle k) V s1 x) (mac_oracle \<C>\<M>\<A>\<C> V k s2 x)"
      by (cases s1) (auto simp: cmac_red_oracle_def cmac_callee_def mac_oracle_def exec_gpv_bind
          prf_oracle_eq exec_prf_cmac_keyed_gpv)
  qed simp
  moreover have "cipher_prf.game_0 (cmac_reduction V \<A>) =
      key_gen \<bind> (\<lambda>k. run_gpv (cipher_prf.prf_oracle k) (cmac_reduction V \<A>) ())"
    by (simp add: cipher_prf.game_0_def map_spmf_conv_bind_spmf split_def)
  ultimately show ?thesis
    by (simp only: run_cmac_reduction)
qed

text \<open>The next two lemmas are step (I). Let a random function be the oracle. A random function
  does not change an entry of its table. Therefore the block in the state of the reduction stays
  the entry of the table at the block 0. The reduction then answers a message as the oracle
  version @{text cmac_gpv} does with the same table. Thus the reduction plays the game of
  @{text mac_rf_oracle} for @{text cmac_gpv}.\<close>

lemma random_oracle_keeps:
  assumes "(y, \<sigma>') \<in> set_spmf (exec_gpv cipher_prf.random_oracle g \<sigma>)" and "\<sigma> x = Some l"
  shows "\<sigma>' x = Some l"
proof -
  have inv: "callee_invariant cipher_prf.random_oracle (\<lambda>\<sigma>. \<sigma> x = Some l)"
    by unfold_locales (auto simp: random_oracle_eq split: option.splits if_splits)
  show ?thesis
    by (rule callee_invariant_on.exec_gpv_invariant[OF inv assms(1)]) (simp_all add: assms(2))
qed

lemma cmac_reduction_game_1:
  "cipher_prf.game_1 (cmac_reduction V \<A>) = run_gpv (mac_rf_oracle cmac_gpv V) \<A> Map.empty"
proof -
  let ?RO = "cipher_prf.random_oracle"
  let ?X = "\<lambda>(s, \<sigma>) \<tau>. \<sigma> = \<tau> \<and> (\<forall>l. s = Some l \<longrightarrow> \<sigma> 0 = Some l)"
  let ?R = "\<lambda>(a, s1) (b, s2). a = b \<and> ?X s1 s2"
  have keyed: "rel_spmf ?R
      (exec_gpv ?RO (cmac_keyed_gpv l x) \<sigma> \<bind> (\<lambda>(t, \<sigma>'). return_spmf (Some t, Some l, \<sigma>')))
      (exec_gpv ?RO (cmac_keyed_gpv l x) \<sigma> \<bind> (\<lambda>(t, \<sigma>'). return_spmf (Some t, \<sigma>')))"
    if "\<sigma> 0 = Some l" for l x \<sigma>
    by (rule rel_spmf_bind_reflI) (auto dest: random_oracle_keeps[where \<sigma> = \<sigma>, OF _ that])
  have "run_gpv (cmac_red_oracle ?RO V) \<A> (None, Map.empty) =
      run_gpv (mac_rf_oracle cmac_gpv V) \<A> Map.empty"
  proof (rule run_gpv_oracle_bisim[where X = ?X])
    fix s1 :: "block option \<times> (block \<rightharpoonup> block)" and \<tau> x
    assume X: "?X s1 \<tau>"
    obtain s where s1: "s1 = (s, \<tau>)"
      using X by (cases s1) auto
    have rf: "mac_rf_oracle cmac_gpv V \<tau> x = ?RO \<tau> 0 \<bind> (\<lambda>(l, \<sigma>).
        exec_gpv ?RO (cmac_keyed_gpv l x) \<sigma> \<bind> (\<lambda>(t, \<sigma>'). return_spmf (Some t, \<sigma>')))" if "V x"
      using that by (simp add: mac_rf_oracle_def cmac_gpv_def exec_gpv_bind split_def)
    consider (refused) "\<not> V x" | (first) "V x" "s = None" | (later) l where "V x" "s = Some l"
      by (cases s) auto
    then show "rel_spmf ?R (cmac_red_oracle ?RO V s1 x) (mac_rf_oracle cmac_gpv V \<tau> x)"
    proof cases
      case refused
      then show ?thesis
        using X by (simp add: s1 cmac_red_oracle_def cmac_callee_def mac_rf_oracle_def)
    next
      case first
      have red: "cmac_red_oracle ?RO V s1 x = ?RO \<tau> 0 \<bind> (\<lambda>(l, \<sigma>).
          exec_gpv ?RO (cmac_keyed_gpv l x) \<sigma> \<bind> (\<lambda>(t, \<sigma>'). return_spmf (Some t, Some l, \<sigma>')))"
        using first by (simp add: s1 cmac_red_oracle_def cmac_callee_def exec_gpv_bind
            map_spmf_conv_bind_spmf split_def)
      have "\<sigma> 0 = Some l" if "(l, \<sigma>) \<in> set_spmf (?RO \<tau> 0)" for l \<sigma>
        using that by (auto simp: random_oracle_eq split: option.splits)
      then show ?thesis
        unfolding red rf[OF first(1)] by (intro rel_spmf_bind_reflI) (auto intro!: keyed)
    next
      case later
      have z: "\<tau> 0 = Some l"
        using X later(2) by (simp add: s1)
      have red: "cmac_red_oracle ?RO V s1 x =
          exec_gpv ?RO (cmac_keyed_gpv l x) \<tau> \<bind> (\<lambda>(t, \<sigma>'). return_spmf (Some t, Some l, \<sigma>'))"
        using later by (simp add: s1 cmac_red_oracle_def cmac_callee_def exec_gpv_bind
            map_spmf_conv_bind_spmf split_def)
      have ro: "?RO \<tau> 0 = return_spmf (l, \<tau>)"
        by (simp add: random_oracle_eq z)
      show ?thesis
        unfolding red rf[OF later(1)] ro return_bind_spmf prod.case by (rule keyed) (rule z)
    qed
  qed simp
  moreover have "cipher_prf.game_1 (cmac_reduction V \<A>) =
      run_gpv ?RO (cmac_reduction V \<A>) Map.empty"
    by (simp add: cipher_prf.game_1_def map_spmf_conv_bind_spmf split_def)
  ultimately show ?thesis
    by (simp only: run_cmac_reduction)
qed

text \<open>The theorem holds for at most @{text q} messages of at most @{text "16 \<cdot> len"} bytes each.
  The first term of the bound is the \<^latex>\<open>\texttt{PRF}\<close> advantage of the
  reduction @{text cmac_reduction} against the cipher. The second term bounds the
  probability that two cipher inputs collide (lemma @{text ctree_coll_bound}). A message of up
  to @{text len} blocks adds at most @{text len} nodes to the tree. The node @{const cz} adds one
  node. These nodes give the second term.\<close>

theorem cmac_prf:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> cipher_prf.advantage (cmac_reduction (\<lambda>m. length m \<le> 16 * len) \<A>)
      + (q * len + 1)\<^sup>2 / 2 ^ 129"
proof -
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  have Vlen: "length (cmac_path x) \<le> len" if "?V x" for x
    using assms(1) that by (rule length_cmac_path_le)
  have init: "ctree_inv len (Map.empty, 0, False)"
    by (simp add: ctree_inv_def cclosed_def tree_closed_def)
  have "\<bar>spmf (run_gpv (mac_rf_oracle cmac_gpv ?V) \<A> Map.empty) True - spmf
      (run_gpv (rf_oracle ?V) \<A> Map.empty) True\<bar>
      \<le> (real q * real len + 1)\<^sup>2 / 2 ^ 129"
    unfolding mac_rf_cro ctree_rf[symmetric]
    by (rule flag_coll_distance[where coll = "\<lambda>s. ccoll (fst s)",
          OF cro_tree_coupling[OF assms(3)] ctree_inv_oracle[OF assms(1) Vlen] init _
            ctree_coll_bound[OF assms(1) Vlen assms(2)]])
      (auto simp: ctree_inv_def)
  moreover have "cipher_prf.advantage (cmac_reduction ?V \<A>)
      = \<bar>spmf (key_gen \<bind> (\<lambda>k. run_gpv (mac_oracle \<C>\<M>\<A>\<C> ?V k) \<A> ())) True
        - spmf (run_gpv (mac_rf_oracle cmac_gpv ?V) \<A> Map.empty) True\<bar>"
    by (simp add: cipher_prf.advantage_def cmac_reduction_game_0 cmac_reduction_game_1)
  ultimately show ?thesis
    unfolding mac_prf_advantage_def by linarith
qed

text \<open>A MAC that is a pseudo-random function is unforgeable (theorem @{text prf_imp_upf} in
  \<^latex>\<open>Section~\ref{sec:mac-notions}\<close>). Therefore \<^latex>\<open>\texttt{CMAC}\<close> is unforgeable on messages of
  at most @{text len} blocks. The reduction of the forger asks one query more than the forger. The
  last term is the probability to guess a tag of 128 bits.\<close>

theorem cmac_upf:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) \<A>))
      + ((q + 1) * len + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
proof -
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * len"
  have "upf_advantage \<C>\<M>\<A>\<C> ?V \<A>
    \<le> mac_prf_advantage \<C>\<M>\<A>\<C> ?V (upf_reduction ?V \<A>) + 1 / card (UNIV :: block set)"
    by (rule prf_imp_upf)
  moreover have "mac_prf_advantage \<C>\<M>\<A>\<C> ?V (upf_reduction ?V \<A>)
    \<le> cipher_prf.advantage (cmac_reduction ?V (upf_reduction ?V \<A>))
      + ((real q + 1) * len + 1)\<^sup>2 / 2 ^ 129"
    using cmac_prf[OF assms(1) upf_reduction_bounded[OF assms(2)]
        upf_reduction_lossless[OF assms(3)]] by (simp add: add.commute)
  moreover have "card (UNIV :: block set) = 2 ^ 128"
    by (simp add: card_word)
  ultimately show ?thesis by simp
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CMAC_PRF\<close>\<close>

