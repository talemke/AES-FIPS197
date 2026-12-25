subsection \<open>CBC-MAC is a PRF on Prefix-Free Messages\<close>

text \<open>\<^latex>\<open>\label{sec:cbc-mac}\<close>This subsection proves that \<^latex>\<open>\texttt{CBC-MAC}\<close> is a
  pseudo-random function on every prefix-free set of nonempty messages of at most @{text len}
  blocks (theorem @{text cbc_mac_prf}). It also derives its unforgeability on every such set
  (theorem @{text cbc_mac_upf}). The corollaries @{text cbc_mac_prf_fixed} and
  @{text cbc_mac_upf_fixed} state both results for the messages of exactly @{text len} blocks.

  The result for a fixed length is due to \<^citet>\<open>BKR00\<close>. The idea of its extension to prefix-free
  sets is due to \<^citet>\<open>PR00\<close>, and \<^citet>\<open>BPR05\<close> give a concrete bound. The proof here is a
  game-playing proof with a table that is indexed by message prefixes, as in the proof of
  \<^citet>\<open>\<open>Theorem 9\<close> in BR04\<close>. It bounds the probability of a collision by an average over
  shifts of the hidden chaining values.

  Earlier proofs also use one core observation. The chaining values of prefixes that are not
  messages are never revealed. As long as no two cipher inputs collide, they are independent and
  uniform. A weaker form of this observation, with an almost uniform distribution, appears in
  \<^citet>\<open>\<open>Lemma 3.6 and Lemma 3.7\<close> in BKR00\<close>. The observation also appears in the proof of
  \<^citet>\<open>BR04\<close> and in \<^citet>\<open>\<open>Sections 3 and 4\<close> in Nan06\<close>, where the proof counts the tables
  for which two cipher inputs collide. That proof also treats the block @{text "E(0)"} of
  \<^latex>\<open>\texttt{OMAC}\<close> as an additional hidden node \<^citep>\<open>\<open>Appendix B\<close> in Nan06\<close>.

  These proofs handle the adaptivity of the adversary in one of three ways. They condition on its
  view, they fix its coins, or they bound the probability of each view. They also count the
  collisions. Here the observation is stated as the invariance of the game under shifts of the
  hidden values. The collision probability is averaged over the shifts.

  The adversary asks at most @{text q} queries. The admissible messages are the messages that
  satisfy the predicate @{text V} of the theorem. They are nonempty, and they have at most
  @{text len} blocks. No admissible message is a proper prefix of another admissible message.

  The admissible messages that the adversary asks are the paths of a tree. The nodes of the tree are
  their nonempty prefixes, and the empty prefix is the root. A node is an inner node if it is not
  an admissible message. The table @{text Y} gives the chaining value after each node. The cipher
  input of a node is its last block XOR the chaining value of its parent. The proof has three
  parts.
    \<^item> With a random function under \<^latex>\<open>\texttt{CBC-MAC}\<close>, the chaining values are the answers of the
      random function. As long as no two nodes have the same cipher input, they are independent
      and uniform. This is the tree world, which samples a fresh value for every new node.
    \<^item> In the tree world, the answers are the values of the admissible messages. No admissible
      message is a proper prefix of another. Therefore the value of an admissible message is never a
      chaining value, and the tree world is a random function on the admissible messages.
    \<^item> The adversary never sees the values of the inner nodes. A shift @{text d} maps every node to
      a block. It replaces the value of each inner node @{text u} by its XOR with the block
      @{text "d(u)"}.
      Therefore the tree world is unchanged under every shift. The probability that two cipher
      inputs collide is an average over the shifts of a finite set. For a fixed table, two
      different nodes collide for at most a fraction @{text "1/2\<^sup>1\<^sup>2\<^sup>8"} of these shifts.

  The game with the random function also records the tree. This additional state is called
  ghost state. It does not change the answers of the oracle (lemma @{text mac_rf_ro_tree}).\<close>

theory AES_CBC_MAC_PRF
  imports AES_MAC_Reduction
begin \<comment> \<open>begin-theory \<open>AES_CBC_MAC_PRF\<close>\<close>

unbundle bit_operations_syntax

text \<open>In formulas, let the final tree be the table at the end of the game, and let it have
  @{text n} nodes. Then @{text "n \<le> q \<cdot> len"}. Let @{text "x\<^sub>u = Y(p(u)) \<oplus> b\<^sub>u"} be the cipher input
  of a node @{text u} with parent @{text "p(u)"} and last block @{text "b\<^sub>u"}. The chaining value
  of the root is 0.

  The admissible messages are prefix-free. Therefore each parent is an inner node or the root. Let
  @{text "u \<noteq> v"} be two nodes. There are two cases. In the first case,
  @{text "p(u) = p(v)"}. Then @{text "b\<^sub>u \<noteq> b\<^sub>v"}, and therefore @{text "x\<^sub>u \<noteq> x\<^sub>v"}.

  In the second case, at least one parent is an inner node that is not the parent of the other
  node. Then the shift by @{text d} changes @{text "x\<^sub>u \<oplus> x\<^sub>v"} by @{text "d(p(u)) \<oplus> d(p(v))"}.
  A parent that is the root contributes 0 to this change, because a shift does not change the
  chaining value of the root. Let @{text d} range over the finite set of shifts that the proof
  uses (@{text shifts}). Then the change takes every value equally often. Therefore
  @{text "x\<^sub>u = x\<^sub>v"} holds for exactly a fraction @{text "1/2\<^sup>1\<^sup>2\<^sup>8"} of these shifts.

  The distribution of the tree world is invariant under every shift. Therefore the probability of
  a collision equals its average over the shifts. There are at most @{text "n\<^sup>2/2"} unordered
  pairs of nodes. A union bound over these pairs gives
  \<^latex>\<open>\mbox{\<close>@{text "(q \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"}\<^latex>\<open>}\<close> (lemma @{text node_coll_card}).

  The tree, its walks, the coupling with the random function and the shifts are defined for nodes
  whose labels have any type. A function @{text lv} gives the block that a label contributes to
  the cipher input. It may read the table. For \<^latex>\<open>\texttt{CBC-MAC}\<close> a label is a block and
  contributes itself. The proof for \<^latex>\<open>\texttt{CMAC}\<close> in \<^latex>\<open>Section~\ref{sec:cmac}\<close> uses the same
  development with masked labels.\<close>

subsubsection \<open>Tree World\<close>

text \<open>The function @{text chain_val} gives the chaining value after a node. It is 0 for the root.
  The function @{text node_in} gives the cipher input of a node. A table is closed if the parent
  of each of its nodes is a node or the root (@{text tree_closed}). Two nodes collide if they are
  different and have the same cipher input (@{text node_coll}).\<close>

definition chain_val :: "('l list \<rightharpoonup> block) \<Rightarrow> 'l list \<Rightarrow> block" where
  "chain_val Y P = (if P = [] then 0 else case Y P of None \<Rightarrow> 0 | Some v \<Rightarrow> v)"

definition node_in :: "(('l list \<rightharpoonup> block) \<Rightarrow> 'l \<Rightarrow> block) \<Rightarrow> ('l list \<rightharpoonup> block) \<Rightarrow> 'l list \<Rightarrow>
    block" where
  "node_in lv Y Q = lv Y (last Q) XOR chain_val Y (butlast Q)"

definition tree_closed :: "('l list \<rightharpoonup> block) \<Rightarrow> bool" where
  "tree_closed Y \<longleftrightarrow> (\<forall>Q a. Q @ [a] \<in> dom Y \<longrightarrow> Q = [] \<or> Q \<in> dom Y)"

definition node_coll :: "(('l list \<rightharpoonup> block) \<Rightarrow> 'l \<Rightarrow> block) \<Rightarrow> ('l list \<rightharpoonup> block) \<Rightarrow> bool"
    where
  "node_coll lv Y \<longleftrightarrow> (\<exists>Q \<in> dom Y. \<exists>Q' \<in> dom Y. Q \<noteq> Q' \<and> node_in lv Y Q = node_in lv Y Q')"

text \<open>The predicate @{text label_stable} is a condition on the values of the labels. They do not
  change when a node is added to the table or to any larger table.\<close>

definition label_stable :: "(('l list \<rightharpoonup> block) \<Rightarrow> 'l \<Rightarrow> block) \<Rightarrow> ('l list \<rightharpoonup> block) \<Rightarrow>
    bool" where
  "label_stable lv Y \<longleftrightarrow> (\<forall>Y' Q v. Y \<subseteq>\<^sub>m Y' \<longrightarrow> Q \<notin> dom Y' \<longrightarrow> lv (Y'(Q \<mapsto> v)) = lv Y')"

text \<open>The function @{text node_walk} walks down the path @{text as} from the node @{text P}. A
  new node gets a fresh value. The flag is set if the cipher input of a new node is the cipher
  input of a known node.\<close>

primrec node_walk :: "(('l list \<rightharpoonup> block) \<Rightarrow> 'l \<Rightarrow> block) \<Rightarrow> 'l list \<Rightarrow> 'l list \<Rightarrow>
    ('l list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow> (('l list \<rightharpoonup> block) \<times> bool) spmf" where
  "node_walk lv P [] Y b = return_spmf (Y, b)"
| "node_walk lv P (a # as) Y b = (if P @ [a] \<in> dom Y then node_walk lv (P @ [a]) as Y b
     else bind_spmf (spmf_of_set UNIV) (\<lambda>v. node_walk lv (P @ [a]) as (Y(P @ [a] \<mapsto> v))
       (b \<or> lv Y a XOR chain_val Y P \<in> node_in lv Y ` dom Y)))"

text \<open>The function @{text node_shift} shifts the values of the nodes that satisfy @{text S} by
  @{text d}.\<close>

definition node_shift :: "('l list \<Rightarrow> bool) \<Rightarrow> ('l list \<Rightarrow> block) \<Rightarrow> ('l list \<rightharpoonup> block) \<Rightarrow>
    ('l list \<rightharpoonup> block)" where
  "node_shift S d Y = (\<lambda>Q. map_option (\<lambda>v. if S Q then v XOR d Q else v) (Y Q))"

text \<open>In the tree of \<^latex>\<open>\texttt{CBC-MAC}\<close>, the labels are blocks. The shift changes the nodes
  that are not admissible messages. The oracle @{text tree_oracle} of the tree world answers an
  admissible message with the value of its last node. It also counts the admissible queries.\<close>

abbreviation chain_in :: "(block list \<rightharpoonup> block) \<Rightarrow> block list \<Rightarrow> block" where
  "chain_in \<equiv> node_in (\<lambda>_ a. a)"

abbreviation tree_coll :: "(block list \<rightharpoonup> block) \<Rightarrow> bool" where
  "tree_coll \<equiv> node_coll (\<lambda>_ a. a)"

abbreviation tree_walk :: "block list \<Rightarrow> block list \<Rightarrow> (block list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow>
    ((block list \<rightharpoonup> block) \<times> bool) spmf" where
  "tree_walk \<equiv> node_walk (\<lambda>_ a. a)"

abbreviation tree_shift :: "(block list \<Rightarrow> bool) \<Rightarrow> (block list \<Rightarrow> block) \<Rightarrow>
    (block list \<rightharpoonup> block) \<Rightarrow> (block list \<rightharpoonup> block)" where
  "tree_shift V \<equiv> node_shift (\<lambda>Q. \<not> V Q)"

definition tree_oracle :: "(block list \<Rightarrow> bool) \<Rightarrow>
    (block list, block option, (block list \<rightharpoonup> block) \<times> nat \<times> bool) callee" where
  "tree_oracle V = (\<lambda>(Y, k, b) x. if V x then
     bind_spmf (tree_walk [] x Y b) (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' x), Y', Suc k, b'))
     else return_spmf (None, Y, k, b))"

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The function @{text node_ro_walk} evaluates the random function along the walk. It has the
  tree as ghost state, and it sets the same flag. The label @{text a} contributes @{text "f a"}
  to the cipher input.\<close>

primrec node_ro_walk :: "(('l list \<rightharpoonup> block) \<Rightarrow> 'l \<Rightarrow> block) \<Rightarrow> ('l \<Rightarrow> block) \<Rightarrow> 'l list \<Rightarrow>
    'l list \<Rightarrow> (block \<rightharpoonup> block) \<Rightarrow> ('l list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow>
    ((block \<rightharpoonup> block) \<times> ('l list \<rightharpoonup> block) \<times> bool) spmf" where
  "node_ro_walk lv f P [] \<sigma> Y b = return_spmf (\<sigma>, Y, b)"
| "node_ro_walk lv f P (a # as) \<sigma> Y b =
     bind_spmf (cipher_prf.random_oracle \<sigma> (f a XOR chain_val Y P))
     (\<lambda>(v, \<sigma>'). node_ro_walk lv f (P @ [a]) as \<sigma>' (Y(P @ [a] \<mapsto> v))
       (b \<or> (P @ [a] \<notin> dom Y \<and> f a XOR chain_val Y P \<in> node_in lv Y ` dom Y)))"

text \<open>The function @{text ro_walk} is the instance for \<^latex>\<open>\texttt{CBC-MAC}\<close>. The oracle
  @{text ro_tree_oracle} is the random function under \<^latex>\<open>\texttt{CBC-MAC}\<close> with this ghost
  state.\<close>

abbreviation ro_walk :: "block list \<Rightarrow> block list \<Rightarrow> (block \<rightharpoonup> block) \<Rightarrow>
    (block list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow> ((block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool) spmf"
    where
  "ro_walk \<equiv> node_ro_walk (\<lambda>_ a. a) (\<lambda>a. a)"

definition ro_tree_oracle :: "(block list \<Rightarrow> bool) \<Rightarrow>
    (block list, block option, (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool) callee" where
  "ro_tree_oracle V = (\<lambda>(\<sigma>, Y, b) x. if V x then
     bind_spmf (ro_walk [] x \<sigma> Y b) (\<lambda>(\<sigma>', Y', b'). return_spmf (Some (chain_val Y' x), \<sigma>', Y', b'))
     else return_spmf (None, \<sigma>, Y, b))"

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

subsubsection \<open>Chaining Values and the Shape of the Tree\<close>

text \<open>The next lemmas give the chaining values of a table that grows by one node, and the cipher
  input of a node.\<close>

lemma chain_val_Nil [simp]: "chain_val Y [] = 0"
  by (simp add: chain_val_def)

lemma chain_val_upd_same [simp]: "Q \<noteq> [] \<Longrightarrow> chain_val (Y(Q \<mapsto> v)) Q = v"
  by (simp add: chain_val_def)

lemma chain_val_upd_other: "P \<noteq> Q \<Longrightarrow> chain_val (Y(Q \<mapsto> v)) P = chain_val Y P"
  by (simp add: chain_val_def)

lemma node_in_snoc [simp]: "node_in lv Y (P @ [a]) = lv Y a XOR chain_val Y P"
  by (simp add: node_in_def)

lemma butlast_neq: "Q \<noteq> [] \<Longrightarrow> butlast Q \<noteq> Q"
  by (cases Q rule: rev_cases) auto

text \<open>A nonempty list is determined by its parent and its last label.\<close>

lemma butlast_last_eqI:
  assumes "Q \<noteq> []" "Q' \<noteq> []" "butlast Q = butlast Q'" "last Q = last Q'"
  shows "Q = Q'"
proof -
  have "Q = butlast Q @ [last Q]"
    using assms(1) by simp
  also have "\<dots> = butlast Q' @ [last Q']"
    using assms(3,4) by simp
  also have "\<dots> = Q'"
    using assms(2) by simp
  finally show ?thesis .
qed

lemma tree_closed_prefix:
  assumes "tree_closed Y" and "Q @ R \<in> dom Y" and "Q \<noteq> []"
  shows "Q \<in> dom Y"
  using assms(2)
proof (induct R rule: rev_induct)
  case Nil
  then show ?case
    by simp
next
  case (snoc c R)
  from snoc.prems have "(Q @ R) @ [c] \<in> dom Y"
    by simp
  with assms(1,3) have "Q @ R \<in> dom Y"
    unfolding tree_closed_def by blast
  then show ?case
    by (rule snoc.hyps)
qed

lemma tree_closed_upd:
  "tree_closed Y \<Longrightarrow> P = [] \<or> P \<in> dom Y \<Longrightarrow> tree_closed (Y(P @ [a] \<mapsto> v))"
  by (auto simp: tree_closed_def)

lemma label_stable_const [simp]: "label_stable (\<lambda>_. g) Y"
  by (simp add: label_stable_def)

lemma label_stable_upd: "label_stable lv Y \<Longrightarrow> Q \<notin> dom Y \<Longrightarrow> lv (Y(Q \<mapsto> v)) = lv Y"
  unfolding label_stable_def using map_le_refl by blast

lemma label_stable_mono: "label_stable lv Y \<Longrightarrow> Y \<subseteq>\<^sub>m Y' \<Longrightarrow> label_stable lv Y'"
  unfolding label_stable_def using map_le_trans by blast

lemma label_stable_upd_new: "label_stable lv Y \<Longrightarrow> Q \<notin> dom Y \<Longrightarrow> label_stable lv (Y(Q \<mapsto> v))"
  by (erule label_stable_mono) (auto simp: map_le_def)

text \<open>A new node is not the parent of a known one, so it does not change their inputs.\<close>

lemma node_in_upd:
  assumes "tree_closed Y" and "Q \<notin> dom Y" and "Q \<noteq> []" and "Q' \<in> dom Y"
    and "label_stable lv Y"
  shows "node_in lv (Y(Q \<mapsto> v)) Q' = node_in lv Y Q'"
proof -
  have "butlast Q' \<noteq> Q"
  proof
    assume "butlast Q' = Q"
    then have "Q' = Q @ [last Q']"
      using assms(3) by (cases Q' rule: rev_cases) simp_all
    then show False
      using assms tree_closed_prefix[of Y Q "[last Q']"] by simp
  qed
  then show ?thesis
    using label_stable_upd[OF assms(5,2)] by (simp add: node_in_def chain_val_upd_other)
qed

lemma node_in_upd_new:
  "Q \<notin> dom Y \<Longrightarrow> Q \<noteq> [] \<Longrightarrow> label_stable lv Y \<Longrightarrow> node_in lv (Y(Q \<mapsto> v)) Q = node_in lv Y Q"
  by (simp add: node_in_def label_stable_upd chain_val_upd_other butlast_neq)

subsubsection \<open>Cipher and the Random Function under CBC-MAC\<close>

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

lemma exec_prf_cbc_chain_gpv:
  "exec_gpv (cipher_prf.prf_oracle k) (cbc_chain_gpv y ms) () =
      return_spmf (fold (\<lambda>m y. cipher k (m XOR y)) ms y, ())"
  by (induct ms arbitrary: y) (simp_all add: exec_gpv_bind cipher_prf.prf_oracle_def)

lemma exec_prf_cbc_mac_gpv:
  "exec_gpv (cipher_prf.prf_oracle k) (cbc_mac_gpv x) () =
      return_spmf (mac_tag \<C>\<B>\<C>\<M>\<A>\<C> (cipher k) x, ())"
  by (simp add: cbc_mac_gpv_def exec_prf_cbc_chain_gpv cbc_mac_mode_def cbc_mac_def)

text \<open>The tree as ghost state does not change the random function on the blocks
  @{text "map f as"}.\<close>

lemma exec_ro_node_chain:
  "exec_gpv cipher_prf.random_oracle (cbc_chain_gpv (chain_val Y P) (map f as)) \<sigma> =
    map_spmf (\<lambda>(\<sigma>', Y', b'). (chain_val Y' (P @ as), \<sigma>')) (node_ro_walk lv f P as \<sigma> Y b)"
proof (induct as arbitrary: P \<sigma> Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  have v: "chain_val (Y(P @ [a] \<mapsto> v)) (P @ [a]) = v" for v
    by simp
  have IH: "exec_gpv cipher_prf.random_oracle (cbc_chain_gpv v (map f as)) \<sigma>' =
      map_spmf (\<lambda>(\<sigma>'', Y', b''). (chain_val Y' (P @ a # as), \<sigma>''))
          (node_ro_walk lv f (P @ [a]) as \<sigma>' (Y(P @ [a] \<mapsto> v)) b')"
    for v \<sigma>' b'
    using Cons.hyps[of "Y(P @ [a] \<mapsto> v)" "P @ [a]" \<sigma>' b'] unfolding v by (simp add: fun_upd_def)
  show ?case
    by (simp add: exec_gpv_bind map_bind_spmf split_def o_def)
      (rule bind_spmf_cong[OF refl], rule IH[unfolded split_def])
qed

lemma exec_ro_cbc_chain_gpv:
  "exec_gpv cipher_prf.random_oracle (cbc_chain_gpv (chain_val Y P) as) \<sigma> =
    map_spmf (\<lambda>(\<sigma>', Y', b'). (chain_val Y' (P @ as), \<sigma>')) (ro_walk P as \<sigma> Y b)"
  using exec_ro_node_chain[where f = "\<lambda>a. a" and lv = "\<lambda>_ a. a"] by simp

lemma mac_rf_ro_tree:
  "run_gpv (mac_rf_oracle cbc_mac_gpv V) \<A> Map.empty =
      run_gpv (ro_tree_oracle V) \<A> (Map.empty, Map.empty, False)"
proof -
  have step: "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> s1' = fst s2')
      (mac_rf_oracle cbc_mac_gpv V \<sigma> x) (ro_tree_oracle V s x)" if sig: "\<sigma> = fst s" for \<sigma> s x
  proof -
    obtain Y b where s: "s = (\<sigma>, Y, b)"
      using sig by (cases s) auto
    have e: "exec_gpv cipher_prf.random_oracle (cbc_mac_gpv x) \<sigma> =
        map_spmf (\<lambda>(\<sigma>', Y', b'). (chain_val Y' x, \<sigma>')) (ro_walk [] x \<sigma> Y b)"
      using exec_ro_cbc_chain_gpv[of Y "[]" x \<sigma> b] by (simp add: cbc_mac_gpv_def)
    show ?thesis
      by (simp add: s mac_rf_oracle_def ro_tree_oracle_def e map_spmf_conv_bind_spmf split_def)
        (intro impI rel_spmf_bind_reflI, simp)
  qed
  show ?thesis
    by (rule run_gpv_oracle_bisim[where X = "\<lambda>\<sigma> s. \<sigma> = fst s"]) (auto intro: step)
qed

lemma lossless_node_ro_walk [simp]: "lossless_spmf (node_ro_walk lv f P as \<sigma> Y b)"
  by (induct as arbitrary: P \<sigma> Y b) (auto simp: cipher_prf.random_oracle_def split: option.split)

lemma node_ro_walk_flag: "(\<sigma>', Y', b') \<in> set_spmf (node_ro_walk lv f P as \<sigma> Y b) \<Longrightarrow> b \<Longrightarrow> b'"
  by (induct as arbitrary: P \<sigma> Y b) auto

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

lemma lossless_node_walk [simp]: "lossless_spmf (node_walk lv P as Y b)"
  by (induct as arbitrary: P Y b) auto

lemma node_walk_flag: "(Y', b') \<in> set_spmf (node_walk lv P as Y b) \<Longrightarrow> b \<Longrightarrow> b'"
  by (induct as arbitrary: P Y b) (auto split: if_splits)

subsubsection \<open>Until Two Cipher Inputs collide, the Random Function is the Tree World\<close>

text \<open>The table of the random function is the tree, read at the cipher inputs.\<close>

definition node_rel :: "(('l list \<rightharpoonup> block) \<Rightarrow> 'l \<Rightarrow> block) \<Rightarrow> (block \<rightharpoonup> block) \<Rightarrow>
    ('l list \<rightharpoonup> block) \<Rightarrow> bool" where
  "node_rel lv \<sigma> Y \<longleftrightarrow> tree_closed Y \<and> dom \<sigma> \<subseteq> node_in lv Y ` dom Y \<and>
    (\<forall>Q \<in> dom Y. \<sigma> (node_in lv Y Q) = Y Q)"

abbreviation tree_rel :: "(block \<rightharpoonup> block) \<Rightarrow> (block list \<rightharpoonup> block) \<Rightarrow> bool" where
  "tree_rel \<equiv> node_rel (\<lambda>_ a. a)"

lemma node_rel_upd:
  assumes rel: "node_rel lv \<sigma> Y" and P: "P = [] \<or> P \<in> dom Y" and new: "P @ [a] \<notin> dom Y"
    and st: "label_stable lv Y" and fresh: "lv Y a XOR chain_val Y P \<notin> node_in lv Y ` dom Y"
  shows "node_rel lv (\<sigma>(lv Y a XOR chain_val Y P \<mapsto> v)) (Y(P @ [a] \<mapsto> v))"
proof -
  let ?Q = "P @ [a]"
  let ?i = "lv Y a XOR chain_val Y P"
  let ?Y = "Y(?Q \<mapsto> v)"
  have closed: "tree_closed Y" and sub: "dom \<sigma> \<subseteq> node_in lv Y ` dom Y"
    and val: "\<forall>Q \<in> dom Y. \<sigma> (node_in lv Y Q) = Y Q"
    using rel by (simp_all add: node_rel_def)
  have old: "node_in lv ?Y Q = node_in lv Y Q" if "Q \<in> dom Y" for Q
    using node_in_upd[OF closed new _ that st] by simp
  have newin: "node_in lv ?Y ?Q = ?i"
    using node_in_upd_new[OF new _ st] by simp
  have "node_in lv ?Y ` dom Y = node_in lv Y ` dom Y"
    using old by (rule image_cong[OF refl])
  then have img: "node_in lv ?Y ` dom ?Y = insert ?i (node_in lv Y ` dom Y)"
    using newin by (simp only: dom_fun_upd option.simps image_insert if_False)
  have "tree_closed ?Y"
    using closed P by (rule tree_closed_upd)
  moreover have "dom (\<sigma>(?i \<mapsto> v)) \<subseteq> node_in lv ?Y ` dom ?Y"
    using sub unfolding img by auto
  moreover have "(\<sigma>(?i \<mapsto> v)) (node_in lv ?Y Q) = ?Y Q" if "Q \<in> dom ?Y" for Q
  proof (cases "Q = ?Q")
    case True
    then show ?thesis
      by (simp only: newin fun_upd_same)
  next
    case False
    then have Q: "Q \<in> dom Y"
      using that by auto
    then have "node_in lv Y Q \<in> node_in lv Y ` dom Y"
      by (rule imageI)
    then have ne: "node_in lv Y Q \<noteq> ?i"
      using fresh by auto
    have "(\<sigma>(?i \<mapsto> v)) (node_in lv ?Y Q) = \<sigma> (node_in lv Y Q)"
      by (simp only: old[OF Q] fun_upd_other[OF ne])
    also have "\<dots> = Y Q"
      using val Q by blast
    finally show ?thesis
      using False by simp
  qed
  ultimately show ?thesis
    unfolding node_rel_def by blast
qed

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>A known node is looked up on both sides. A new node with a new input gets the same
  fresh value on both sides. A new node whose input is known sets the flag on both sides. The
  labels of the path must contribute the same blocks on both sides.\<close>

lemma node_ro_tree_walk:
  assumes "node_rel lv \<sigma> Y" and "P = [] \<or> P \<in> dom Y" and "label_stable lv Y"
    and "\<forall>a \<in> set as. f a = lv Y a"
  shows "rel_spmf (\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> node_rel lv \<sigma>' Y2))
    (node_ro_walk lv f P as \<sigma> Y b) (node_walk lv P as Y b)"
  using assms
proof (induct as arbitrary: P \<sigma> Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  let ?Q = "P @ [a]"
  let ?i = "lv Y a XOR chain_val Y P"
  have f: "f a = lv Y a" and fs: "\<forall>a \<in> set as. f a = lv Y a"
    using Cons.prems(4) by simp_all
  have val: "\<forall>Q \<in> dom Y. \<sigma> (node_in lv Y Q) = Y Q" and sub: "dom \<sigma> \<subseteq> node_in lv Y ` dom Y"
    using Cons.prems(1) by (simp_all add: node_rel_def)
  show ?case
  proof (cases "?Q \<in> dom Y")
    case True
    then obtain w where w: "Y ?Q = Some w"
      by auto
    have "\<sigma> ?i = Some w"
      using bspec[OF val True] w by simp
    then have ro: "cipher_prf.random_oracle \<sigma> ?i = return_spmf (w, \<sigma>)"
      by (simp add: cipher_prf.random_oracle_def)
    have upd: "Y(?Q \<mapsto> w) = Y"
      using w by (rule map_upd_triv)
    show ?thesis
      using Cons.hyps[OF Cons.prems(1) _ Cons.prems(3) fs, of ?Q b] True by (simp add: f ro upd)
  next
    case new: False
    show ?thesis
    proof (cases "?i \<in> node_in lv Y ` dom Y")
      case False
      then have "\<sigma> ?i = None"
        using sub by auto
      then have ro: "cipher_prf.random_oracle \<sigma> ?i =
          bind_spmf (spmf_of_set UNIV) (\<lambda>v. return_spmf (v, \<sigma>(?i \<mapsto> v)))"
        by (simp add: cipher_prf.random_oracle_def)
      have IH: "rel_spmf (\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> node_rel lv \<sigma>' Y2))
          (node_ro_walk lv f ?Q as (\<sigma>(?i \<mapsto> v)) (Y(?Q \<mapsto> v)) b') (node_walk lv ?Q as (Y(?Q \<mapsto> v)) b')"
        for v b'
      proof (rule Cons.hyps[OF node_rel_upd[OF Cons.prems(1,2) new Cons.prems(3) False] _
            label_stable_upd_new[OF Cons.prems(3) new]])
        show "?Q = [] \<or> ?Q \<in> dom (Y(?Q \<mapsto> v))"
          by simp
        have "lv (Y(?Q \<mapsto> v)) = lv Y"
          by (rule label_stable_upd[OF Cons.prems(3) new])
        then show "\<forall>a \<in> set as. f a = lv (Y(?Q \<mapsto> v)) a"
          using fs by (simp only:)
      qed
      show ?thesis
        using new False by (simp add: f ro) (rule rel_spmf_bind_reflI, rule IH)
    next
      case True
      show ?thesis
        using new True
        by (simp add: f, intro rel_spmf_lossless)
          (auto simp: cipher_prf.random_oracle_def split: option.splits dest: node_ro_walk_flag
              node_walk_flag)
    qed
  qed
qed

definition ro_tree_rel :: "(block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow>
    (block list \<rightharpoonup> block) \<times> nat \<times> bool \<Rightarrow> bool" where
  "ro_tree_rel s1 s2 \<longleftrightarrow> fst (snd s1) = fst s2 \<and> snd (snd s1) = snd (snd s2) \<and> tree_rel (fst s1)
      (fst s2)"

lemma lossless_ro_tree_oracle: "lossless_spmf (ro_tree_oracle V s x)"
  by (cases s) (simp add: ro_tree_oracle_def split_def)

lemma lossless_tree_oracle: "lossless_spmf (tree_oracle V s x)"
  by (cases s) (simp add: tree_oracle_def split_def)

lemma ro_tree_step:
  assumes "ro_tree_rel s1 s2"
  shows "rel_spmf (\<lambda>(a, s1') (a', s2').
     snd (snd s1') = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = a' \<and> ro_tree_rel s1' s2'))
    (ro_tree_oracle V s1 x) (tree_oracle V s2 x)"
proof -
  obtain \<sigma> Y b k where s1: "s1 = (\<sigma>, Y, b)" and s2: "s2 = (Y, k, b)" and rel: "tree_rel \<sigma> Y"
    using assms by (cases s1; cases s2) (auto simp: ro_tree_rel_def)
  show ?thesis
  proof (cases "V x")
    case True
    then show ?thesis
      by (simp add: s1 s2 ro_tree_oracle_def tree_oracle_def)
        (rule rel_spmf_bindI[OF node_ro_tree_walk[OF rel disjI1[OF refl] label_stable_const,
              where as = x and b = b]], auto simp: ro_tree_rel_def)
  next
    case False
    then show ?thesis
      using rel by (simp add: s1 s2 ro_tree_oracle_def tree_oracle_def ro_tree_rel_def)
  qed
qed

text \<open>The game with the random function and the tree world agree until the flag is set. This is
  the first part of the proof.\<close>

lemma ro_tree_coupling:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (a', s2). snd (snd s1) = snd (snd s2) \<and> (\<not> snd (snd s2) \<longrightarrow> a = a'))
    (exec_gpv (ro_tree_oracle V) \<A> (Map.empty, Map.empty, False))
        (exec_gpv (tree_oracle V) \<A> (Map.empty, 0, False))"
proof (rule exec_gpv_oracle_bisim_bad_full[where X = ro_tree_rel and ?bad1.0 = "\<lambda>s. snd (snd s)"
    and ?bad2.0 = "\<lambda>s. snd (snd s)"])
  show "ro_tree_rel (Map.empty, Map.empty, False) (Map.empty, 0, False)"
    by (simp add: ro_tree_rel_def node_rel_def tree_closed_def)
  show "callee_invariant (ro_tree_oracle V) (\<lambda>s. snd (snd s))"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (ro_tree_oracle V s x)" and "snd (snd s)"
    then show "snd (snd s')"
      by (cases s) (auto simp: ro_tree_oracle_def split: if_splits intro: node_ro_walk_flag)
  qed simp
  show "callee_invariant (tree_oracle V) (\<lambda>s. snd (snd s))"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (tree_oracle V s x)" and "snd (snd s)"
    then show "snd (snd s')"
      by (cases s) (auto simp: tree_oracle_def split: if_splits intro: node_walk_flag)
  qed simp
  fix s1 s2 x
  assume "ro_tree_rel s1 s2"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2').
     snd (snd s1') = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = b \<and> ro_tree_rel s1' s2'))
      (ro_tree_oracle V s1 x) (tree_oracle V s2 x)"
    by (rule ro_tree_step)
qed (simp_all add: assms lossless_ro_tree_oracle lossless_tree_oracle)

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

subsubsection \<open>Tree World is a Random Function on the Admissible Messages\<close>

lemma node_walk_known:
  "tree_closed Y \<Longrightarrow> P @ as \<in> dom Y \<Longrightarrow> node_walk lv P as Y b = return_spmf (Y, b)"
proof (induct as arbitrary: P)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  have "P @ [a] \<in> dom Y"
    using tree_closed_prefix[OF Cons.prems(1), of "P @ [a]" as] Cons.prems(2) by simp
  then show ?case
    using Cons.hyps[OF Cons.prems(1), of "P @ [a]"] Cons.prems(2) by simp
qed

text \<open>The admissible messages @{text x} have the paths @{text "p x"}. None of these paths is a
  proper prefix of another. A new admissible message gets a fresh value at its last node. Its other
  new nodes are proper prefixes of its path. Therefore they are not the paths of admissible
  messages, and their values are not answers.\<close>

lemma node_walk_new:
  assumes closed: "tree_closed Y" and P: "P = [] \<or> P \<in> dom Y"
    and V: "V x" and path: "P @ as = p x" and new: "p x \<notin> dom Y" and ne: "as \<noteq> []"
    and pf: "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix (p x) (p y) \<Longrightarrow> x = y"
    and agree: "\<forall>z. V z \<longrightarrow> T z = Y (p z)"
  shows "rel_spmf (\<lambda>(Y', b') (r, T'). r = Some (chain_val Y' (p x)) \<and> tree_closed Y' \<and>
      dom Y \<subseteq> dom Y' \<and> (\<forall>z. V z \<longrightarrow> T' z = Y' (p z)))
    (node_walk lv P as Y b) (rf_oracle V T x)"
  using closed P path new ne agree
proof (induct as arbitrary: P Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  show ?case
  proof (cases "as = []")
    case True
    have Q: "P @ [a] = p x"
      using Cons.prems(3) True by simp
    have T: "T x = None"
      using Cons.prems(4,6) V by auto
    have agree': "\<forall>z. V z \<longrightarrow> (T(x \<mapsto> v)) z = (Y(p x \<mapsto> v)) (p z)" for v
      using Cons.prems(6) pf[OF _ V] by auto
    show ?thesis
      using Cons.prems(1,2,4) T V True agree' unfolding Q[symmetric]
      by (simp add: rf_oracle_def random_function.random_oracle_def map_spmf_conv_bind_spmf)
        (rule rel_spmf_bind_reflI, auto intro: tree_closed_upd)
  next
    case False
    have np: "p z \<noteq> P @ [a]" if "V z" for z
    proof
      assume pz: "p z = P @ [a]"
      then have "prefix (p z) (p x)"
        using Cons.prems(3) by (simp add: prefix_def flip: Cons.prems(3))
      then have "z = x"
        using pf that V by blast
      then show False
        using pz Cons.prems(3) False by simp
    qed
    show ?thesis
    proof (cases "P @ [a] \<in> dom Y")
      case True
      then show ?thesis
        using Cons.hyps[of Y "P @ [a]" b] Cons.prems False by simp
    next
      case newQ: False
      have IH: "rel_spmf (\<lambda>(Y', b') (r, T'). r = Some (chain_val Y' (p x)) \<and> tree_closed Y' \<and>
          dom Y \<subseteq> dom Y' \<and> (\<forall>z. V z \<longrightarrow> T' z = Y' (p z)))
          (node_walk lv (P @ [a]) as (Y(P @ [a] \<mapsto> v)) b') (rf_oracle V T x)" for v b'
      proof -
        have c1: "tree_closed (Y(P @ [a] \<mapsto> v))"
          using Cons.prems(1,2) by (rule tree_closed_upd)
        have c2: "P @ [a] = [] \<or> P @ [a] \<in> dom (Y(P @ [a] \<mapsto> v))"
          by simp
        have c3: "(P @ [a]) @ as = p x"
          using Cons.prems(3) by simp
        have c4: "p x \<notin> dom (Y(P @ [a] \<mapsto> v))"
          using Cons.prems(4) np[OF V] by simp
        have c6: "\<forall>z. V z \<longrightarrow> T z = (Y(P @ [a] \<mapsto> v)) (p z)"
          using Cons.prems(6) np by simp
        show ?thesis
          using Cons.hyps[OF c1 c2 c3 c4 False c6]
          by (rule rel_spmf_mono) (fastforce simp: subset_iff domIff)
      qed
      show ?thesis
        using newQ by simp (rule rel_spmf_bindI1[OF IH], simp)
    qed
  qed
qed

text \<open>The tree world is a random function on the admissible messages. This is the second part of
  the proof.\<close>

lemma tree_rf:
  assumes ne: "\<And>x. V x \<Longrightarrow> x \<noteq> []"
    and pf: "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
  shows "run_gpv (tree_oracle V) \<A> (Map.empty, 0, False) = run_gpv (rf_oracle V) \<A> Map.empty"
proof -
  let ?X = "\<lambda>(s :: (block list \<rightharpoonup> block) \<times> nat \<times> bool) (T :: block list \<rightharpoonup> block).
    tree_closed (fst s) \<and> (\<forall>z. V z \<longrightarrow> T z = fst s z)"
  have step: "rel_spmf (\<lambda>(a, s') (a', T'). a = a' \<and> ?X s' T') (tree_oracle V s x) (rf_oracle V T x)"
    if X: "?X s T" for s T x
  proof -
    obtain Y k b where s: "s = (Y, k, b)"
      by (cases s)
    have closed: "tree_closed Y" and agree: "\<forall>z. V z \<longrightarrow> T z = Y z"
      using X by (simp_all add: s)
    show ?thesis
    proof (cases "V x")
      case V: True
      show ?thesis
      proof (cases "x \<in> dom Y")
        case True
        then obtain w where w: "Y x = Some w"
          by auto
        then have "chain_val Y x = w"
          using ne[OF V] by (simp add: chain_val_def)
        then show ?thesis
          using node_walk_known[OF closed, where P = "[]" and as = x and b = b] True V w agree
              closed
          by (simp add: s tree_oracle_def rf_oracle_def random_function.random_oracle_def)
      next
        case False
        have "rel_spmf (\<lambda>(Y', b') (r, T'). r = Some (chain_val Y' x) \<and> tree_closed Y' \<and>
            dom Y \<subseteq> dom Y' \<and> (\<forall>z. V z \<longrightarrow> T' z = Y' z))
            (tree_walk [] x Y b) (rf_oracle V T x)"
          by (rule node_walk_new[where p = "\<lambda>x. x"])
            (use closed V False ne[OF V] pf agree in simp_all)
        then have "rel_spmf (\<lambda>(a, s') (a', T'). a = a' \<and> ?X s' T')
            (tree_walk [] x Y b \<bind> (\<lambda>(Y', b'). return_spmf (Some (chain_val Y' x), Y', Suc k, b')))
            (rf_oracle V T x \<bind> return_spmf)"
          by (rule rel_spmf_bindI) auto
        then show ?thesis
          using V by (simp add: s tree_oracle_def)
      qed
    next
      case False
      then show ?thesis
        using X by (simp add: s tree_oracle_def rf_oracle_def)
    qed
  qed
  show ?thesis
  proof (rule run_gpv_oracle_bisim[where X = ?X])
    show "?X (Map.empty, 0, False) Map.empty"
      by (simp add: tree_closed_def)
  qed (rule step)
qed

subsubsection \<open>Flag implies a Collision in the Final Tree\<close>

lemma node_coll_upd:
  assumes closed: "tree_closed Y" and new: "Q \<notin> dom Y" and ne: "Q \<noteq> []"
    and st: "label_stable lv Y" and coll: "node_coll lv Y \<or> node_in lv Y Q \<in> node_in lv Y ` dom Y"
  shows "node_coll lv (Y(Q \<mapsto> v))"
proof -
  let ?Y = "Y(Q \<mapsto> v)"
  have old: "node_in lv ?Y Q' = node_in lv Y Q'" if "Q' \<in> dom Y" for Q'
    using node_in_upd[OF closed new ne that st] .
  have dom: "dom ?Y = insert Q (dom Y)"
    by simp
  have intro: "node_coll lv ?Y" if "Q1 \<in> dom ?Y" "Q2 \<in> dom ?Y" "Q1 \<noteq> Q2"
      "node_in lv ?Y Q1 = node_in lv ?Y Q2" for Q1 Q2
    using that unfolding node_coll_def by blast
  from coll show ?thesis
  proof
    assume "node_coll lv Y"
    then obtain Q1 Q2 where Q: "Q1 \<in> dom Y" "Q2 \<in> dom Y" "Q1 \<noteq> Q2"
        "node_in lv Y Q1 = node_in lv Y Q2"
      unfolding node_coll_def by blast
    show ?thesis
      by (rule intro[of Q1 Q2]) (use Q old in \<open>simp_all add: dom\<close>)
  next
    assume "node_in lv Y Q \<in> node_in lv Y ` dom Y"
    then obtain Q' where eq: "node_in lv Y Q = node_in lv Y Q'" and Q': "Q' \<in> dom Y"
      by (rule imageE)
    have neq: "Q \<noteq> Q'"
      using Q' new by auto
    have "node_in lv ?Y Q = node_in lv ?Y Q'"
      using eq old[OF Q'] node_in_upd_new[OF new ne st] by simp
    then show ?thesis
      using intro[OF _ _ neq] by (simp add: dom Q')
  qed
qed

text \<open>A walk keeps the tree closed. It adds the nodes of its path that are missing and no
  other nodes. It sets the flag only together with a collision.\<close>

lemma node_walk_inv:
  assumes "(Y', b') \<in> set_spmf (node_walk lv P as Y b)" and "tree_closed Y"
    and "P = [] \<or> P \<in> dom Y" and "label_stable lv Y"
  shows "tree_closed Y' \<and> dom Y \<subseteq> dom Y' \<and>
    dom Y' \<subseteq> dom Y \<union> (\<lambda>n. take n (P @ as)) ` {Suc (length P)..length P + length as} \<and>
    ((b \<longrightarrow> node_coll lv Y) \<longrightarrow> b' \<longrightarrow> node_coll lv Y') \<and> (as \<noteq> [] \<longrightarrow> P @ as \<in> dom Y')"
  using assms
proof (induct as arbitrary: P Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  let ?S = "\<lambda>Q as. (\<lambda>n. take n (Q @ as)) ` {Suc (length Q)..length Q + length as}"
  have sub: "?S (P @ [a]) as \<subseteq> ?S P (a # as)"
    by (auto simp: image_iff)
  have Qin: "P @ [a] \<in> ?S P (a # as)"
    by (rule image_eqI[where x = "Suc (length P)"]) simp_all
  show ?case
  proof (cases "P @ [a] \<in> dom Y")
    case True
    then have "(Y', b') \<in> set_spmf (node_walk lv (P @ [a]) as Y b)"
      using Cons.prems(1) by simp
    note IH0 = Cons.hyps[OF this Cons.prems(2) _ Cons.prems(4)]
    have IH: "tree_closed Y' \<and> dom Y \<subseteq> dom Y' \<and> dom Y' \<subseteq> dom Y \<union> ?S (P @ [a]) as \<and>
        ((b \<longrightarrow> node_coll lv Y) \<longrightarrow> b' \<longrightarrow> node_coll lv Y') \<and> (as \<noteq> [] \<longrightarrow> P @ a # as \<in> dom Y')"
      using IH0 True unfolding append_assoc append_Cons append_Nil by blast
    have d3: "P @ a # as \<in> dom Y'"
      using IH True by (cases "as = []") auto
    have d2: "dom Y' \<subseteq> dom Y \<union> ?S P (a # as)"
      using IH sub by blast
    show ?thesis
      using IH d2 d3 by blast
  next
    case False
    let ?Y = "Y(P @ [a] \<mapsto> v)"
    obtain v where v: "(Y', b') \<in> set_spmf (node_walk lv (P @ [a]) as (Y(P @ [a] \<mapsto> v))
        (b \<or> node_in lv Y (P @ [a]) \<in> node_in lv Y ` dom Y))"
      using Cons.prems(1) False by auto
    have closed': "tree_closed (Y(P @ [a] \<mapsto> v))"
      using Cons.prems(2,3) by (rule tree_closed_upd)
    have c2: "P @ [a] = [] \<or> P @ [a] \<in> dom (Y(P @ [a] \<mapsto> v))"
      by simp
    note IH0 = Cons.hyps[OF v closed' c2 label_stable_upd_new[OF Cons.prems(4) False]]
    have IH: "tree_closed Y' \<and> dom (Y(P @ [a] \<mapsto> v)) \<subseteq> dom Y' \<and>
        dom Y' \<subseteq> dom (Y(P @ [a] \<mapsto> v)) \<union> ?S (P @ [a]) as \<and>
        (((b \<or> node_in lv Y (P @ [a]) \<in> node_in lv Y ` dom Y) \<longrightarrow>
          node_coll lv (Y(P @ [a] \<mapsto> v))) \<longrightarrow> b' \<longrightarrow> node_coll lv Y') \<and>
        (as \<noteq> [] \<longrightarrow> P @ a # as \<in> dom Y')"
      using IH0 unfolding append_assoc append_Cons append_Nil by blast
    have coll: "(b \<longrightarrow> node_coll lv Y) \<longrightarrow> b' \<longrightarrow> node_coll lv Y'"
      using IH node_coll_upd[OF Cons.prems(2) False _ Cons.prems(4), of v] by blast
    have d1: "dom Y \<subseteq> dom Y'"
      using IH by auto
    have d3: "P @ a # as \<in> dom Y'"
      using IH by (cases "as = []") auto
    have "dom Y' \<subseteq> insert (P @ [a]) (dom Y) \<union> ?S (P @ [a]) as"
      using IH by (simp only: dom_fun_upd option.simps if_False)
    then have d2: "dom Y' \<subseteq> dom Y \<union> ?S P (a # as)"
      using sub Qin by blast
    show ?thesis
      using IH d1 d2 d3 coll by blast
  qed
qed

text \<open>The invariant of the tree world has four parts. The tree is closed. It has at most
  @{text "len \<cdot> k"} nodes after @{text k} admissible queries. Every node is a nonempty prefix of an
  admissible message. The flag implies a collision.\<close>

definition tree_inv :: "(block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> (block list \<rightharpoonup> block) \<times> nat \<times> bool \<Rightarrow> bool" where
  "tree_inv V len s \<longleftrightarrow> tree_closed (fst s) \<and> finite (dom (fst s)) \<and> card (dom (fst s)) \<le> len * fst
      (snd s) \<and>
    (\<forall>Q \<in> dom (fst s). Q \<noteq> [] \<and> (\<exists>x. V x \<and> prefix Q x)) \<and> (snd (snd s) \<longrightarrow> tree_coll (fst s))"

lemma tree_inv_oracle:
  assumes V: "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
  shows "callee_invariant (tree_oracle V) (tree_inv V len)"
proof unfold_locales
  fix s x y s'
  assume step: "(y, s') \<in> set_spmf (tree_oracle V s x)" and inv: "tree_inv V len s"
  obtain Y k b where s: "s = (Y, k, b)"
    by (cases s)
  have closed: "tree_closed Y" and fin: "finite (dom Y)" and card: "card (dom Y) \<le> len * k"
    and nodes: "\<forall>Q \<in> dom Y. Q \<noteq> [] \<and> (\<exists>x. V x \<and> prefix Q x)" and coll: "b \<longrightarrow> tree_coll Y"
    using inv by (simp_all add: s tree_inv_def)
  show "tree_inv V len s'"
  proof (cases "V x")
    case True
    then obtain Y' b' where w: "(Y', b') \<in> set_spmf (tree_walk [] x Y b)" and s':
        "s' = (Y', Suc k, b')"
      using step by (auto simp: s tree_oracle_def)
    let ?N = "(\<lambda>n. take n x) ` {Suc 0..length x}"
    have I: "tree_closed Y' \<and> dom Y \<subseteq> dom Y' \<and> dom Y' \<subseteq> dom Y \<union> ?N \<and>
        ((b \<longrightarrow> tree_coll Y) \<longrightarrow> b' \<longrightarrow> tree_coll Y')"
      using node_walk_inv[OF w closed disjI1[OF refl] label_stable_const] by simp
    have finN: "finite ?N" and cardN: "card ?N \<le> length x"
      using card_image_le[of "{Suc 0..length x}" "\<lambda>n. take n x"] by simp_all
    have fin': "finite (dom Y')"
      using I fin finN by (meson finite_UnI finite_subset)
    have "card (dom Y') \<le> card (dom Y \<union> ?N)"
      using I fin finN by (intro card_mono) auto
    also have "\<dots> \<le> card (dom Y) + card ?N"
      by (rule card_Un_le)
    also have "\<dots> \<le> len * Suc k"
      using card cardN V[OF True] by simp
    finally have card': "card (dom Y') \<le> len * Suc k" .
    have nodes': "Q \<noteq> [] \<and> (\<exists>x. V x \<and> prefix Q x)" if "Q \<in> dom Y'" for Q
    proof -
      have "Q \<in> dom Y \<or> Q \<in> ?N"
        using I that by auto
      then show ?thesis
      proof
        assume "Q \<in> ?N"
        then obtain n where "Suc 0 \<le> n" "n \<le> length x" "Q = take n x"
          by auto
        then show ?thesis
          using True V[OF True] by (auto intro: take_is_prefix)
      qed (use nodes in blast)
    qed
    show ?thesis
      using I fin' card' nodes' coll by (simp add: s' tree_inv_def)
  next
    case False
    then show ?thesis
      using step inv by (simp add: s tree_oracle_def)
  qed
qed simp

subsubsection \<open>Shifting the Values of the Inner Nodes\<close>

lemma dom_node_shift [simp]: "dom (node_shift S d Y) = dom Y"
  by (auto simp: node_shift_def)

lemma node_shift_upd:
  "node_shift S d (Y(Q \<mapsto> v)) = (node_shift S d Y)(Q \<mapsto> (if S Q then v XOR d Q else v))"
  by (auto simp: node_shift_def)

lemma node_shift_empty [simp]: "node_shift S d Map.empty = Map.empty"
  by (simp add: node_shift_def)

lemma chain_val_node_shift: "\<not> S x \<Longrightarrow> chain_val (node_shift S d Y) x = chain_val Y x"
  by (cases "Y x") (simp_all add: chain_val_def node_shift_def)

lemma uniform_shift:
  "map_spmf (\<lambda>v. if c then v XOR e else v) (spmf_of_set UNIV) = spmf_of_set (UNIV :: block set)"
  by (cases c) (use xor_uniform_block[of e] in \<open>simp_all add: xor.commute\<close>)

text \<open>A fresh value @{text v} of a node is coupled with the shifted value on the other side.\<close>

lemma node_walk_shift:
  "rel_spmf (\<lambda>(Y1, b1) (Y2, b2). Y2 = node_shift S d Y1)
    (node_walk lv P as Y b) (node_walk lv P as (node_shift S d Y) b2)"
proof (induct as arbitrary: P Y b b2)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  let ?Q = "P @ [a]"
  let ?f = "\<lambda>v. if S ?Q then v XOR d ?Q else v"
  let ?Y = "node_shift S d Y"
  show ?case
  proof (cases "?Q \<in> dom Y")
    case True
    then show ?thesis
      using Cons.hyps by simp
  next
    case False
    have u: "map_spmf ?f (spmf_of_set UNIV) = spmf_of_set UNIV"
      by (rule uniform_shift)
    have "bind_spmf (spmf_of_set UNIV) (\<lambda>v. node_walk lv ?Q as (node_shift S d (Y(?Q \<mapsto> v))) c)
        = bind_spmf (map_spmf ?f (spmf_of_set UNIV))
            (\<lambda>v. node_walk lv ?Q as (?Y(?Q \<mapsto> v)) c)" for c
      by (simp add: bind_map_spmf o_def node_shift_upd)
    then have r: "node_walk lv P (a # as) ?Y b2 = bind_spmf (spmf_of_set UNIV)
        (\<lambda>v. node_walk lv ?Q as (node_shift S d (Y(?Q \<mapsto> v)))
          (b2 \<or> lv ?Y a XOR chain_val ?Y P \<in> node_in lv ?Y ` dom Y))"
      using False by (simp only: u) simp
    show ?thesis
      unfolding r using False by simp (rule rel_spmf_bind_reflI, rule Cons.hyps)
  qed
qed

text \<open>The answers are the values of admissible messages, which are not shifted. Therefore a
  collision has the same probability in the final tree and in the shifted final tree.\<close>

lemma tree_oracle_shift:
  "map_spmf (\<lambda>s. tree_coll (tree_shift V d (fst (snd s))))
      (exec_gpv (tree_oracle V) \<A> (Map.empty, 0, False))
    = map_spmf (\<lambda>s. tree_coll (fst (snd s))) (exec_gpv (tree_oracle V) \<A> (Map.empty, 0, False))"
proof -
  let ?X = "\<lambda>(s1 :: (block list \<rightharpoonup> block) \<times> nat \<times> bool) (s2 :: (block list \<rightharpoonup> block) \<times> nat \<times> bool).
    fst s2 = tree_shift V d (fst s1)"
  have step: "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> ?X s1' s2') (tree_oracle V s1 x)
      (tree_oracle V s2 x)"
    if X: "?X s1 s2" for s1 s2 x
  proof -
    obtain Y k b k2 b2 where s1: "s1 = (Y, k, b)" and s2: "s2 = (tree_shift V d Y, k2, b2)"
      using X by (cases s1; cases s2) auto
    show ?thesis
    proof (cases "V x")
      case True
      then show ?thesis
        by (simp add: s1 s2 tree_oracle_def)
          (rule rel_spmf_bindI[OF node_walk_shift], auto simp: chain_val_node_shift)
    next
      case False
      then show ?thesis
        by (simp add: s1 s2 tree_oracle_def)
    qed
  qed
  show ?thesis
    unfolding spmf_rel_eq[symmetric] spmf_rel_map
    by (rule rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = ?X, OF _ step]]) auto
qed

subsubsection \<open>Counting the Shifts that make Two Nodes collide\<close>

lemma chain_val_shift_cong:
  "d1 P = d2 P \<Longrightarrow> chain_val (node_shift S d1 Y) P = chain_val (node_shift S d2 Y) P"
  by (simp add: chain_val_def node_shift_def split: option.split)

lemma chain_val_shift_inner:
  "P \<in> dom Y \<Longrightarrow> P \<noteq> [] \<Longrightarrow> S P \<Longrightarrow> chain_val (node_shift S d Y) P = chain_val Y P XOR d P"
  by (auto simp: chain_val_def node_shift_def)

text \<open>Let @{text D} be a finite set of shifts that is closed under changes of the value at the
  node @{text P}. Let @{text F} be an event with this property: if @{text F} holds, the shift at
  all other nodes determines the shift at @{text P}. Then at most a fraction
  @{text "1/2\<^sup>1\<^sup>2\<^sup>8"} of the shifts in @{text D} satisfies @{text F}.\<close>

lemma card_fix_coord:
  fixes D :: "('a \<Rightarrow> block) set"
  assumes finD: "finite D" and D: "\<And>d e. d \<in> D \<Longrightarrow> d(P := e) \<in> D"
    and det: "\<And>d1 d2. d1 \<in> D \<Longrightarrow> d2 \<in> D \<Longrightarrow> F d1 \<Longrightarrow> F d2 \<Longrightarrow>
      (\<forall>z. z \<noteq> P \<longrightarrow> d1 z = d2 z) \<Longrightarrow> d1 P = d2 P"
  shows "card {d \<in> D. F d} * 2 ^ 128 \<le> card D"
proof -
  let ?E = "{d \<in> D. F d}"
  let ?h = "\<lambda>(d :: 'a \<Rightarrow> block, e :: block). d(P := d P XOR e)"
  have "inj_on ?h (?E \<times> UNIV)"
  proof (rule inj_onI, clarify)
    fix d1 e1 d2 e2
    assume d1: "d1 \<in> D" "F d1" and d2: "d2 \<in> D" "F d2"
      and eq: "d1(P := d1 P XOR e1) = d2(P := d2 P XOR e2)"
    have off: "\<forall>z. z \<noteq> P \<longrightarrow> d1 z = d2 z"
      using eq by (auto simp: fun_eq_iff split: if_split_asm)
    have "d1 P = d2 P"
      by (rule det[OF d1(1) d2(1) d1(2) d2(2) off])
    then have dd: "d1 = d2"
      using off by auto
    then have "e1 = e2"
      using fun_cong[OF eq, of P] by (simp add: xor_left_cancel_block)
    with dd show "d1 = d2 \<and> e1 = e2"
      by simp
  qed
  moreover have "?h ` (?E \<times> UNIV) \<subseteq> D"
    using D by auto
  ultimately have "card (?E \<times> (UNIV :: block set)) \<le> card D"
    using finD by (rule card_inj_on_le)
  moreover have "finite ?E"
    using finD by simp
  ultimately show ?thesis
    by (simp add: card_cartesian_product card_word)
qed

text \<open>The next lemma is the union bound over the unordered pairs of distinct nodes. The event of a
  pair is symmetric in its two nodes. Hence one ordering of each pair suffices. An injection of
  the nodes into the natural numbers selects the ordering.\<close>

lemma node_coll_card:
  assumes finD: "finite D" and fin: "finite (dom Y)"
    and pair: "\<And>Q Q'. Q \<in> dom Y \<Longrightarrow> Q' \<in> dom Y \<Longrightarrow> Q \<noteq> Q' \<Longrightarrow>
      card {d \<in> D. node_in lv (node_shift S d Y) Q = node_in lv (node_shift S d Y) Q'} * 2 ^ 128
        \<le> card D"
  shows "card {d \<in> D. node_coll lv (node_shift S d Y)} * 2 ^ 129 \<le> card (dom Y) ^ 2 * card D"
proof -
  obtain f where f: "bij_betw f (dom Y) {0..<card (dom Y)}"
    using ex_bij_betw_finite_nat[OF fin] by blast
  then have finj: "inj_on f (dom Y)"
    by (rule bij_betw_imp_inj_on)
  let ?Pairs = "{p \<in> dom Y \<times> dom Y. fst p \<noteq> snd p}"
  let ?Lt = "{p \<in> ?Pairs. f (fst p) < f (snd p)}"
  let ?Gt = "{p \<in> ?Pairs. f (snd p) < f (fst p)}"
  let ?E = "\<lambda>p. {d \<in> D. node_in lv (node_shift S d Y) (fst p) =
    node_in lv (node_shift S d Y) (snd p)}"
  have finP: "finite ?Pairs"
    using fin by (auto intro: finite_subset[of _ "dom Y \<times> dom Y"])
  have finLt: "finite ?Lt"
    by (rule finite_subset[OF _ finP]) blast
  have finGt: "finite ?Gt"
    by (rule finite_subset[OF _ finP]) blast
  have union: "?Pairs = ?Lt \<union> ?Gt"
  proof (rule equalityI)
    show "?Pairs \<subseteq> ?Lt \<union> ?Gt"
    proof
      fix p
      assume p: "p \<in> ?Pairs"
      then have "f (fst p) \<noteq> f (snd p)"
        using finj by (auto dest: inj_onD)
      then have "f (fst p) < f (snd p) \<or> f (snd p) < f (fst p)"
        by auto
      with p show "p \<in> ?Lt \<union> ?Gt"
        by blast
    qed
    show "?Lt \<union> ?Gt \<subseteq> ?Pairs"
      by blast
  qed
  have disj: "?Lt \<inter> ?Gt = {}"
    by auto
  have swap: "bij_betw prod.swap ?Lt ?Gt"
    by (rule bij_betwI[of prod.swap _ _ prod.swap]) (auto simp: image_iff)
  have cardP: "card ?Pairs = 2 * card ?Lt"
  proof -
    have "card ?Pairs = card (?Lt \<union> ?Gt)"
      by (rule arg_cong[OF union])
    also have "\<dots> = card ?Lt + card ?Gt"
      by (rule card_Un_disjoint[OF finLt finGt disj])
    also have "card ?Gt = card ?Lt"
      by (rule bij_betw_same_card[OF swap, symmetric])
    finally show ?thesis
      by simp
  qed
  have sub: "{d \<in> D. node_coll lv (node_shift S d Y)} \<subseteq> (\<Union>p \<in> ?Lt. ?E p)"
  proof
    fix d
    assume "d \<in> {d \<in> D. node_coll lv (node_shift S d Y)}"
    then obtain Q Q' where d: "d \<in> D" and Q: "Q \<in> dom Y" "Q' \<in> dom Y" "Q \<noteq> Q'"
      and eq: "node_in lv (node_shift S d Y) Q = node_in lv (node_shift S d Y) Q'"
      unfolding node_coll_def by auto
    have "f Q \<noteq> f Q'"
      using finj Q by (auto dest: inj_onD)
    then consider "f Q < f Q'" | "f Q' < f Q"
      by linarith
    then show "d \<in> (\<Union>p \<in> ?Lt. ?E p)"
    proof cases
      case 1
      then show ?thesis
        using d Q eq by force
    next
      case 2
      then show ?thesis
        using d Q eq by force
    qed
  qed
  have each: "card (?E p) * 2 ^ 128 \<le> card D" if p: "p \<in> ?Lt" for p
    by (rule pair) (use p in auto)
  have finU: "finite (\<Union>p \<in> ?Lt. ?E p)"
    by (rule finite_subset[OF _ finD]) auto
  have main: "card {d \<in> D. node_coll lv (node_shift S d Y)} * 2 ^ 128 \<le> card ?Lt * card D"
  proof -
    have "card {d \<in> D. node_coll lv (node_shift S d Y)} \<le> card (\<Union>p \<in> ?Lt. ?E p)"
      using sub finU by (rule card_mono[rotated])
    also have "\<dots> \<le> (\<Sum>p \<in> ?Lt. card (?E p))"
      by (rule card_UN_le[OF finLt])
    finally have "card {d \<in> D. node_coll lv (node_shift S d Y)} * 2 ^ 128 \<le>
        (\<Sum>p \<in> ?Lt. card (?E p)) * 2 ^ 128"
      by simp
    also have "\<dots> = (\<Sum>p \<in> ?Lt. card (?E p) * 2 ^ 128)"
      by (rule sum_distrib_right)
    also have "\<dots> \<le> (\<Sum>p \<in> ?Lt. card D)"
      by (rule sum_mono) (rule each)
    also have "\<dots> = card ?Lt * card D"
      by simp
    finally show ?thesis .
  qed
  have "card {d \<in> D. node_coll lv (node_shift S d Y)} * 2 ^ 129 =
      2 * (card {d \<in> D. node_coll lv (node_shift S d Y)} * 2 ^ 128)"
    by simp
  also have "\<dots> \<le> 2 * (card ?Lt * card D)"
    using main by (rule mult_left_mono) simp
  also have "\<dots> = card ?Pairs * card D"
    using cardP by simp
  also have "\<dots> \<le> card (dom Y \<times> dom Y) * card D"
    using fin by (intro mult_le_mono1 card_mono) auto
  also have "\<dots> = card (dom Y) ^ 2 * card D"
    by (simp add: card_cartesian_product power2_eq_square)
  finally show ?thesis .
qed

text \<open>Let the parent @{text P} of @{text Q} be an inner node that is not the parent of
  @{text Q'}. Then the collision fixes the shift at @{text P} given the shift elsewhere.\<close>

lemma shift_pair_card:
  assumes finD: "finite D" and D: "\<And>d e. d \<in> D \<Longrightarrow> d(P := e) \<in> D"
    and P: "P \<in> dom Y" "P \<noteq> []" "\<not> V P" and Q: "butlast Q = P" and Q': "butlast Q' \<noteq> P"
  shows "card {d \<in> D. chain_in (tree_shift V d Y) Q = chain_in (tree_shift V d Y) Q'} * 2 ^ 128 \<le>
      card D"
proof (rule card_fix_coord[OF finD D])
  fix d1 d2
  assume F1: "chain_in (tree_shift V d1 Y) Q = chain_in (tree_shift V d1 Y) Q'"
    and F2: "chain_in (tree_shift V d2 Y) Q = chain_in (tree_shift V d2 Y) Q'"
    and off: "\<forall>z. z \<noteq> P \<longrightarrow> d1 z = d2 z"
  have inQ: "chain_in (tree_shift V d Y) Q = (last Q XOR chain_val Y P) XOR d P" for d
    using chain_val_shift_inner[of P Y "\<lambda>Q. \<not> V Q" d] P by (simp add: node_in_def Q xor.assoc)
  have "chain_in (tree_shift V d1 Y) Q' = chain_in (tree_shift V d2 Y) Q'"
    using off Q' chain_val_shift_cong[of d1 "butlast Q'" d2] by (simp add: node_in_def)
  then have "(last Q XOR chain_val Y P) XOR d1 P = (last Q XOR chain_val Y P) XOR d2 P"
    using F1 F2 by (simp only: inQ)
  then show "d1 P = d2 P"
    by (simp only: xor_left_cancel_block)
qed

text \<open>Two different nodes with the same parent have different last blocks, and therefore
  different inputs. If the parents differ, then one parent is an inner node that is not the
  parent of the other node.\<close>

lemma shift_coll_card:
  assumes finD: "finite D" and D: "\<And>d P e. d \<in> D \<Longrightarrow> length P < len \<Longrightarrow> d(P := e) \<in> D"
    and closed: "tree_closed Y" and fin: "finite (dom Y)"
    and nodes: "\<forall>Q \<in> dom Y. Q \<noteq> [] \<and> (\<exists>x. V x \<and> prefix Q x)"
    and Vlen: "\<And>x. V x \<Longrightarrow> length x \<le> len" and pf: "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
  shows "card {d \<in> D. tree_coll (tree_shift V d Y)} * 2 ^ 129 \<le> card (dom Y) ^ 2 * card D"
proof (rule node_coll_card[OF finD fin])
  have parent: "butlast Q \<in> dom Y \<and> \<not> V (butlast Q) \<and> length (butlast Q) < len"
    if Q: "Q \<in> dom Y" "butlast Q \<noteq> []" for Q
  proof -
    obtain x where x: "V x" "prefix Q x" and ne: "Q \<noteq> []"
      using nodes Q(1) by blast
    have Qeq: "Q = butlast Q @ [last Q]"
      using ne by simp
    have "butlast Q \<in> dom Y"
      using tree_closed_prefix[OF closed, of "butlast Q" "[last Q]"] Q Qeq by simp
    moreover have lt: "length (butlast Q) < length x"
      using prefix_length_le[OF x(2)] ne by (cases Q) auto
    moreover have "\<not> V (butlast Q)"
    proof
      assume "V (butlast Q)"
      moreover have "prefix (butlast Q) x"
        using x(2) prefix_order.trans[OF prefixeq_butlast] by blast
      ultimately have "butlast Q = x"
        using pf x(1) by blast
      then show False
        using lt by simp
    qed
    ultimately show ?thesis
      using Vlen[OF x(1)] by simp
  qed
  have pair: "card {d \<in> D. chain_in (tree_shift V d Y) Q = chain_in (tree_shift V d Y) Q'} *
      2 ^ 128 \<le> card D" if Q: "Q \<in> dom Y" "butlast Q \<noteq> []" "butlast Q \<noteq> butlast Q'" for Q Q'
  proof -
    have par: "butlast Q \<in> dom Y \<and> \<not> V (butlast Q) \<and> length (butlast Q) < len"
      using parent Q by blast
    show ?thesis
      by (rule shift_pair_card[OF finD, of "butlast Q"]) (use D par Q in auto)
  qed
  fix Q Q'
  assume Q: "Q \<in> dom Y" "Q' \<in> dom Y" "Q \<noteq> Q'"
  have neQ: "Q \<noteq> []" "Q' \<noteq> []"
    using nodes Q by auto
  show "card {d \<in> D. chain_in (tree_shift V d Y) Q = chain_in (tree_shift V d Y) Q'} * 2 ^ 128
      \<le> card D"
  proof (cases "butlast Q = butlast Q'")
    case same: True
    have "chain_in (tree_shift V d Y) Q \<noteq> chain_in (tree_shift V d Y) Q'" for d
    proof
      assume "chain_in (tree_shift V d Y) Q = chain_in (tree_shift V d Y) Q'"
      then have "last Q = last Q'"
        using same by (simp add: node_in_def xor_right_cancel_block)
      then have "Q = Q'"
        by (rule butlast_last_eqI[OF neQ same])
      then show False
        using Q(3) by simp
    qed
    then show ?thesis
      by simp
  next
    case diff: False
    show ?thesis
    proof (cases "butlast Q = []")
      case True
      have "butlast Q' \<noteq> []" "butlast Q' \<noteq> butlast Q"
        using True diff by auto
      then have "card {d \<in> D. chain_in (tree_shift V d Y) Q' = chain_in (tree_shift V d Y) Q} *
          2 ^ 128 \<le> card D"
        by (rule pair[OF Q(2)])
      moreover have "{d \<in> D. chain_in (tree_shift V d Y) Q' = chain_in (tree_shift V d Y) Q} =
          {d \<in> D. chain_in (tree_shift V d Y) Q = chain_in (tree_shift V d Y) Q'}"
        by auto
      ultimately show ?thesis
        by simp
    next
      case False
      then show ?thesis
        using diff by (rule pair[OF Q(1)])
    qed
  qed
qed

text \<open>The set @{text "shifts len"} contains the functions that vanish on lists of length
  @{text len} or more. It is finite (lemma @{text finite_shifts}). Every inner node is shorter
  than @{text len}. Therefore the shift at an inner node is uniform.\<close>

definition shifts :: "nat \<Rightarrow> ('l list \<Rightarrow> block) set" where
  "shifts len = {d. \<forall>Q. len \<le> length Q \<longrightarrow> d Q = 0}"

lemma finite_shifts: "finite (shifts len :: ('l::finite list \<Rightarrow> block) set)"
proof -
  have "finite {xs :: 'l list. set xs \<subseteq> UNIV \<and> length xs \<le> len}"
    by (rule finite_lists_length_le) simp
  then have A: "finite {Q :: 'l list. length Q < len}"
    by (rule finite_subset[rotated]) auto
  have "(shifts len :: ('l list \<Rightarrow> block) set) =
      {f. \<forall>x. (x \<in> {Q. length Q < len} \<longrightarrow> f x \<in> UNIV) \<and> (x \<notin> {Q. length Q < len} \<longrightarrow> f x = 0)}"
    by (auto simp: shifts_def not_less)
  moreover have "finite {f :: 'l list \<Rightarrow>
      block. \<forall>x. (x \<in> {Q. length Q < len} \<longrightarrow> f x \<in> UNIV) \<and> (x \<notin> {Q. length Q < len} \<longrightarrow> f x = 0)}"
    by (rule finite_set_of_finite_funs[OF A]) simp
  ultimately show ?thesis
    by simp
qed

lemma shifts_nonempty: "shifts len \<noteq> {}"
  by (auto simp: shifts_def intro!: exI[of _ "\<lambda>_. 0"])

lemma shifts_upd: "d \<in> shifts len \<Longrightarrow> length P < len \<Longrightarrow> d(P := e) \<in> shifts len"
  by (auto simp: shifts_def)

text \<open>Let @{text D} be a finite nonempty set of shifts. Let the shifted event @{text "E d"} have
  the same distribution as the event @{text "E\<^sub>0"} for every shift @{text d}. For each outcome
  of the game, let at most the fraction @{text "n\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"} of the shifts in @{text D} satisfy
  the shifted event. Then the probability of @{text "E\<^sub>0"} is at most @{text "n\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"}.\<close>

lemma shift_average_bound:
  assumes finD: "finite D" and neD: "D \<noteq> {}"
    and shift: "\<And>d. map_spmf (E d) G = map_spmf E0 G"
    and count: "\<And>x. x \<in> set_spmf G \<Longrightarrow> card {d \<in> D. E d x} * 2 ^ 129 \<le> n ^ 2 * card D"
  shows "spmf (map_spmf E0 G) True \<le> real n ^ 2 / 2 ^ 129"
proof -
  have "map_spmf E0 G = bind_spmf (spmf_of_set D) (\<lambda>d. map_spmf (E d) G)"
    by (simp add: shift bind_spmf_const weight_spmf_of_set finD neD)
  also have "\<dots> = bind_spmf G (\<lambda>x. map_spmf (\<lambda>d. E d x) (spmf_of_set D))"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  finally have eq: "map_spmf E0 G = bind_spmf G (\<lambda>x. map_spmf (\<lambda>d. E d x) (spmf_of_set D))" .
  have pos: "0 < card D"
    using finD neD by (simp add: card_gt_0_iff)
  show ?thesis
    unfolding eq
  proof (rule spmf_bind_leI)
    fix x
    assume x: "x \<in> set_spmf G"
    have "spmf (map_spmf (\<lambda>d. E d x) (spmf_of_set D)) True = card {d \<in> D. E d x} / card D"
      by (simp add: spmf_map measure_spmf_of_set finD vimage_def Int_def conj_commute)
    also have "\<dots> \<le> real n ^ 2 / 2 ^ 129"
      using count[OF x] pos
      by (simp add: divide_le_eq le_divide_eq field_simps flip: of_nat_mult of_nat_power)
    finally show "spmf (map_spmf (\<lambda>d. E d x) (spmf_of_set D)) True \<le> real n ^ 2 / 2 ^ 129" .
  qed simp
qed

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>For the tree of \<^latex>\<open>\texttt{CBC-MAC}\<close>, let the collision event be invariant under a shift
  of the inner nodes. Then its probability is at most @{text "n\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"} for tables of at most
  @{text n} nodes on a prefix-free set of paths.\<close>

lemma coll_bound_shift:
  assumes shift:
      "\<And>d. map_spmf (\<lambda>x. tree_coll (tree_shift V d (Yf x))) G = map_spmf (\<lambda>x. tree_coll (Yf x)) G"
    and reach: "\<And>x. x \<in> set_spmf G \<Longrightarrow> tree_closed (Yf x) \<and> finite (dom (Yf x)) \<and> card
        (dom (Yf x)) \<le> n \<and> (\<forall>Q \<in> dom (Yf x). Q \<noteq> [] \<and> (\<exists>y. V y \<and> prefix Q y))"
    and Vlen: "\<And>y. V y \<Longrightarrow> length y \<le> len" and pf: "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
  shows "spmf (map_spmf (\<lambda>x. tree_coll (Yf x)) G) True \<le> real n ^ 2 / 2 ^ 129"
proof (rule shift_average_bound[OF finite_shifts shifts_nonempty shift])
  fix x
  assume x: "x \<in> set_spmf G"
  note R = reach[OF x]
  let ?D = "shifts len :: (block list \<Rightarrow> block) set"
  have "card {d \<in> ?D. tree_coll (tree_shift V d (Yf x))} * 2 ^ 129 \<le>
      card (dom (Yf x)) ^ 2 * card ?D"
  proof (rule shift_coll_card[OF finite_shifts])
    show "d \<in> ?D \<Longrightarrow> length P < len \<Longrightarrow> d(P := e) \<in> ?D" for d P e
      by (rule shifts_upd)
  qed (use R Vlen pf in auto)
  also have "\<dots> \<le> n ^ 2 * card ?D"
    using R by (simp add: power_mono)
  finally show "card {d \<in> ?D. tree_coll (tree_shift V d (Yf x))} * 2 ^ 129 \<le> n ^ 2 * card ?D" .
qed

text \<open>The next lemma bounds the probability of a collision in the tree world. This is the third
  part of the proof.\<close>

lemma tree_coll_bound:
  assumes V: "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and pf: "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and bound: "interaction_any_bounded_by \<A> q"
  shows "spmf
      (map_spmf (\<lambda>s. tree_coll (fst (snd s))) (exec_gpv (tree_oracle V) \<A> (Map.empty, 0, False)))
      True
    \<le> (real q * real len) ^ 2 / 2 ^ 129"
proof -
  let ?G = "exec_gpv (tree_oracle V) \<A> (Map.empty, 0, False)"
  have inv: "callee_invariant (tree_oracle V) (tree_inv V len)"
    using V by (rule tree_inv_oracle)
  have cnt: "fst (snd s') \<le> Suc (fst (snd s))" if "(y, s') \<in> set_spmf (tree_oracle V s x)" for s x
      y s'
    using that by (cases s) (auto simp: tree_oracle_def split: if_splits)
  have reach: "tree_closed (fst (snd x)) \<and> finite (dom (fst (snd x))) \<and>
      card (dom (fst (snd x))) \<le> q * len \<and>
      (\<forall>Q \<in> dom (fst (snd x)). Q \<noteq> [] \<and> (\<exists>y. V y \<and> prefix Q y))" if x: "x \<in> set_spmf ?G" for x
  proof -
    obtain a s where xs: "x = (a, s)"
      by (cases x)
    have I: "tree_inv V len s"
      using callee_invariant_on.exec_gpv_invariant[OF inv x[unfolded xs]]
      by (simp add: tree_inv_def tree_closed_def)
    have "fst (snd s) \<le> q + fst (snd (Map.empty :: block list \<rightharpoonup> block, 0 :: nat, False))"
      by (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF bound x[unfolded xs]])
        (auto intro: cnt)
    then have k: "fst (snd s) \<le> q"
      by simp
    have "card (dom (fst s)) \<le> len * fst (snd s)"
      using I by (simp add: tree_inv_def)
    also have "\<dots> \<le> q * len"
      using k by simp
    finally show ?thesis
      using I by (simp add: xs tree_inv_def)
  qed
  have "spmf (map_spmf (\<lambda>s. tree_coll (fst (snd s))) ?G) True \<le> real (q * len) ^ 2 / 2 ^ 129"
    by (rule coll_bound_shift[OF tree_oracle_shift reach]) (use V pf in auto)
  then show ?thesis
    by simp
qed

subsubsection \<open>CBC-MAC is a PRF\<close>

text \<open>The bound of the theorem has two terms. The first term is the advantage of the reduction of
  \<^latex>\<open>Section~\ref{sec:mac-red}\<close> against the cipher as a pseudo-random function. This reduction
  makes at most @{text "q \<cdot> len"} queries to the cipher
  (@{thm [source] cbc_mac_reduction_bounded}). The second term bounds the probability that two
  cipher inputs collide (@{thm [source] tree_coll_bound}).\<close>

theorem cbc_mac_prf:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> cipher_prf.advantage (mac_reduction cbc_mac_gpv V \<A>) + (q * len)\<^sup>2 / 2 ^ 129"
proof (rule mac_prf_advantage_le_rf)
  show "exec_gpv (cipher_prf.prf_oracle k) (cbc_mac_gpv x) () =
      return_spmf (mac_tag \<C>\<B>\<C>\<M>\<A>\<C> (cipher k) x, ())" for k x
    by (rule exec_prf_cbc_mac_gpv)
  have ne: "\<And>x. V x \<Longrightarrow> x \<noteq> []"
    using assms(1) by simp_all
  have init: "tree_inv V len (Map.empty, 0, False)"
    by (simp add: tree_inv_def tree_closed_def)
  have "\<bar>spmf (run_gpv (ro_tree_oracle V) \<A> (Map.empty, Map.empty, False)) True
      - spmf (run_gpv (tree_oracle V) \<A> (Map.empty, 0, False)) True\<bar>
      \<le> (real q * real len)\<^sup>2 / 2 ^ 129"
    by (rule flag_coll_distance[where coll = "\<lambda>s. tree_coll (fst s)",
          OF ro_tree_coupling[OF assms(4)] tree_inv_oracle[OF assms(1)] init _
            tree_coll_bound[OF assms(1,2,3)]])
      (auto simp: tree_inv_def)
  then show "\<bar>spmf (run_gpv (mac_rf_oracle cbc_mac_gpv V) \<A> Map.empty) True - spmf
      (run_gpv (rf_oracle V) \<A> Map.empty) True\<bar>
      \<le> (real q * real len)\<^sup>2 / 2 ^ 129"
    by (simp add: mac_rf_ro_tree tree_rf[OF ne assms(2)])
qed

corollary cbc_mac_prf_fixed:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = len) \<A>
    \<le> cipher_prf.advantage (mac_reduction cbc_mac_gpv (\<lambda>x. length x = len) \<A>)
      + (q * len)\<^sup>2 / 2 ^ 129"
  using assms by (intro cbc_mac_prf) (auto simp: prefix_def)

text \<open>\<^latex>\<open>\texttt{CBC-MAC}\<close> is unforgeable on a prefix-free set of nonempty messages. The bound
  follows from the theorems @{text cbc_mac_prf} and @{text prf_imp_upf}
  (\<^latex>\<open>Section~\ref{sec:mac-notions}\<close>). The reduction @{text upf_reduction} of
  \<^latex>\<open>Section~\ref{sec:adversaries}\<close> asks one query more than the forger. The term @{text "1/2\<^sup>1\<^sup>2\<^sup>8"}
  is the probability of a guessed tag. Without the restriction to a prefix-free set,
  \<^latex>\<open>\texttt{CBC-MAC}\<close> is not unforgeable, as the forgery of \<^latex>\<open>Section~\ref{sec:mode-cbc-mac}\<close> shows.
  The corollary states the result for messages of exactly @{text len} blocks.\<close>

theorem cbc_mac_upf:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> cipher_prf.advantage (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))
      + ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
proof -
  have "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upf_reduction V \<A>) + 1 / card (UNIV :: block set)"
    by (rule prf_imp_upf)
  moreover have "mac_prf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upf_reduction V \<A>)
    \<le> cipher_prf.advantage (mac_reduction cbc_mac_gpv V (upf_reduction V \<A>))
      + ((real q + 1) * len)\<^sup>2 / 2 ^ 129"
    using cbc_mac_prf[OF assms(1,2) upf_reduction_bounded[OF assms(3)]
        upf_reduction_lossless[OF assms(4)]] by (simp add: add.commute)
  moreover have "card (UNIV :: block set) = 2 ^ 128"
    by (simp add: card_word)
  ultimately show ?thesis by simp
qed

corollary cbc_mac_upf_fixed:
  assumes "0 < len" and "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> (\<lambda>x. length x = len) \<A>
    \<le> cipher_prf.advantage
          (mac_reduction cbc_mac_gpv (\<lambda>x. length x = len) (upf_reduction (\<lambda>x. length x = len) \<A>))
      + ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
  using assms by (intro cbc_mac_upf) (auto simp: prefix_def)

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CBC_MAC_PRF\<close>\<close>
