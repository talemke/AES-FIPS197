subsection \<open>CCM is IND-CPA and INT-CTXT\<close>

text \<open>\<^latex>\<open>\label{sec:ccm}\<close>This subsection proves that \<^latex>\<open>\texttt{CCM}\<close> is \<^latex>\<open>\texttt{IND-CPA}\<close>
  and \<^latex>\<open>\texttt{INT-CTXT}\<close> against nonce-respecting adversaries. The theorems are
  @{text ccm_ind_cpa} in \<^latex>\<open>Section~\ref{sec:ccm-cpa}\<close> and @{text ccm_int_ctxt} in
  \<^latex>\<open>Section~\ref{sec:ccm-ctxt}\<close>.

  Let @{text q} be the number of queries, and let @{text len} bound the number of cipher
  evaluations of one query. Let @{text t} be the length of the tag in bytes. Then the
  \<^latex>\<open>\texttt{IND-CPA}\<close> advantage of an adversary exceeds the \<^latex>\<open>\texttt{PRF}\<close> advantage of
  its reduction by at most \<^latex>\<open>\mbox{\<close>@{text "(q \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"}\<^latex>\<open>}\<close>. The
  \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage of a forger exceeds the \<^latex>\<open>\texttt{PRF}\<close> advantage of
  its reduction by at most
  \<^latex>\<open>\mbox{\<close>@{text "((q + 1) \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9 + 1/2\<^sup>8\<^sup>t"}\<^latex>\<open>}\<close>. The forgery is one more
  query, and it counts only if its decryption needs at most @{text len} evaluations
  (@{text ccm_forgery_ok} in \<^latex>\<open>Section~\ref{sec:adversaries}\<close>).

  \<^citet>\<open>\<open>Theorems 1 and 2\<close> in Jon02\<close> proves bounds of the same form for authenticity and for
  privacy. The notion of privacy in that paper is stronger than the left-or-right notion that is
  proved here (\<^latex>\<open>Section~\ref{sec:aead-notions}\<close>). The two proofs of this subsection
  follow the steps of \<^latex>\<open>Section~\ref{sec:method}\<close> and reuse the tree of
  \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>.

  \<^latex>\<open>\texttt{CCM}\<close> evaluates the cipher on the formatted input, by \<^latex>\<open>\texttt{CBC-MAC}\<close>, and on the
  counter blocks. The formatting makes the inputs of \<^latex>\<open>\texttt{CBC-MAC}\<close> prefix-free, and
  their first block differs from every counter block. Therefore all evaluations of the cipher are
  walks in one tree over a prefix-free set of paths.
    \<^item> For \<^latex>\<open>\texttt{IND-CPA}\<close>, the counter blocks of a fresh nonce are fresh nodes of the tree.
      Their values hide the payload and the tag.
    \<^item> For \<^latex>\<open>\texttt{INT-CTXT}\<close>, there are two cases for the formatted input of a forgery. In the
      first case, it is a node that an earlier query created, and the tag check succeeds only for
      the ciphertext of that query. In the second case, its value is fresh, and the tag check
      succeeds with probability at most @{text "1/2\<^sup>8\<^sup>t"}.\<close>

theory AES_CCM_Security
  imports AES_CBC_MAC_PRF AES_CPA_Reduction
begin \<comment> \<open>begin-theory \<open>AES_CCM_Security\<close>\<close>

unbundle bit_operations_syntax

subsubsection \<open>Big-Endian Length Fields\<close>

text \<open>The length fields of \<^latex>\<open>\texttt{CCM}\<close> are big-endian. The function @{text be_val} reads
  them back.\<close>

lemma be_bytes_Suc: "be_bytes (Suc k) x = of_nat (x div 256 ^ k) # be_bytes k x"
  by (simp add: be_bytes_def map_upt_Suc del: upt_Suc)

primrec be_val :: "byte list \<Rightarrow> nat" where
  "be_val [] = 0"
| "be_val (b # bs) = unat b * 256 ^ length bs + be_val bs"

lemma length_be_bytes [simp]: "length (be_bytes k x) = k"
  by (simp add: be_bytes_def)

lemma be_val_be_bytes: "be_val (be_bytes k x) = x mod 256 ^ k"
proof (induct k)
  case 0
  then show ?case
    by (simp add: be_bytes_def)
next
  case (Suc k)
  have "unat (of_nat (x div 256 ^ k) :: byte) = x div 256 ^ k mod 256"
    by (simp add: unat_of_nat)
  moreover have "x mod 256 ^ Suc k = 256 ^ k * (x div 256 ^ k mod 256) + x mod 256 ^ k"
    by (simp only: power_Suc2 mod_mult2_eq)
  ultimately show ?case
    using Suc by (simp add: be_bytes_Suc)
qed

lemma be_bytes_inj:
  assumes "be_bytes k x = be_bytes k y" and "x < 256 ^ k" and "y < 256 ^ k"
  shows "x = y"
proof -
  have "x mod 256 ^ k = y mod 256 ^ k"
    using arg_cong[OF assms(1), of be_val] by (simp only: be_val_be_bytes)
  then show ?thesis
    using assms(2,3) by simp
qed


subsubsection \<open>Formatting\<close>

text \<open>The lemmas of this part have three goals. First, for valid parameters, no counter block
  is the first block of a formatted input. Second, the formatted inputs of valid parameters are
  prefix-free (lemma @{text ccm_format_prefix}). Third, counter blocks of different nonces or
  indices differ, for valid nonces and for indices that fit into the counter field.
  \<^latex>\<open>Section~\ref{sec:mode-ccm}\<close> defines the formatting function
  @{const ccm_format}.\<close>

lemma length_zero_pad: "length (zero_pad xs) = length xs + (16 - length xs mod 16) mod 16"
  unfolding zero_pad_def by (simp only: length_append length_replicate)

lemma dvd_length_zero_pad: "16 dvd length (zero_pad xs)"
proof -
  define n where "n = length xs"
  have e: "n = 16 * (n div 16) + n mod 16" and l: "n mod 16 < 16"
    by simp_all
  have "n + (16 - n mod 16) mod 16 = 16 * (n div 16) + (if n mod 16 = 0 then 0 else 16)"
  proof (cases "n mod 16 = 0")
    case False
    then show ?thesis
      using e l by (simp only: if_False mod_less)
  qed (use e in simp)
  then show ?thesis
    unfolding length_zero_pad n_def[symmetric] by simp
qed

lemma zero_pad_inj: "zero_pad xs = zero_pad ys \<Longrightarrow> length xs = length ys \<Longrightarrow> xs = ys"
  unfolding zero_pad_def by (simp only: append_eq_append_conv) simp

lemma length_ccm_b0: "length N \<le> 15 \<Longrightarrow> length (ccm_b0 t N A P) = 16"
  by (simp add: ccm_b0_def Let_def)

lemma bytes_ccm_counter:
  "length N \<le> 15 \<Longrightarrow> bytes_of_block (ccm_counter N i) =
      of_nat (15 - length N - 1) # N @ be_bytes (15 - length N) i"
  unfolding ccm_counter_def Let_def by (rule bytes_of_block_of_bytes) simp

text \<open>For valid parameters, the flags byte of @{text "B\<^sub>0"} is at least 8. The first byte of a
  counter block of a valid nonce is below 8. Therefore no such counter block is the first block
  of a formatted input of valid parameters.\<close>

definition ccm_flags :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> nat" where
  "ccm_flags t N A = (if A = [] then 0 else 64) + 8 * ((t - 2) div 2) + (15 - length N - 1)"

lemma ccm_b0_flags:
    "ccm_b0 t N A P = of_nat (ccm_flags t N A) # N @ be_bytes (15 - length N) (length P)"
  by (simp add: ccm_b0_def ccm_flags_def Let_def)

lemma ccm_flags_bounds:
  assumes "t \<in> {4, 6, 8, 10, 12, 14, 16}" and "length N \<in> {7..13}"
  shows "8 \<le> ccm_flags t N A" and "ccm_flags t N A < 128"
  using assms by (auto simp: ccm_flags_def)

lemma ccm_flags_eq:
    "ccm_flags t N A = 8 * ((if A = [] then 0 else 8) + (t - 2) div 2) + (15 - length N - 1)"
  by (simp add: ccm_flags_def)

lemma ccm_flags_mod:
  assumes "length N \<in> {7..13}"
  shows "ccm_flags t N A mod 8 = 15 - length N - 1"
proof -
  have "15 - length N - 1 < 8"
    using assms by auto
  then show ?thesis
    unfolding ccm_flags_eq by (simp only: mod_mult_self4 mod_less)
qed

lemma ccm_flags_div:
  assumes "t \<le> 16" and "length N \<in> {7..13}"
  shows "ccm_flags t N A div 64 = (if A = [] then 0 else 1)"
proof -
  have "8 * ((t - 2) div 2) + (15 - length N - 1) < 64"
    using assms by auto
  then show ?thesis
    unfolding ccm_flags_def by auto
qed

lemma unat_of_nat_byte: "n < 256 \<Longrightarrow> unat (of_nat n :: byte) = n"
  by (simp add: unat_of_nat)

lemma ccm_counter_ne_b0:
  assumes "ccm_valid t N A P" and "length N' \<in> {7..13}"
  shows "ccm_counter N' i \<noteq> of_bytes (ccm_b0 t N A P)"
proof
  assume eq: "ccm_counter N' i = of_bytes (ccm_b0 t N A P)"
  have t: "t \<in> {4, 6, 8, 10, 12, 14, 16}" and N: "length N \<in> {7..13}"
    using assms(1) by (simp_all add: ccm_valid_def)
  have "bytes_of_block (ccm_counter N' i) = ccm_b0 t N A P"
    using eq N length_ccm_b0[of N t A P] by (simp add: bytes_of_block_of_bytes)
  then have "(of_nat (15 - length N' - 1) :: byte) = of_nat (ccm_flags t N A)"
    using assms(2) by (simp add: bytes_ccm_counter ccm_b0_flags)
  then have "unat (of_nat (15 - length N' - 1) :: byte) = unat (of_nat (ccm_flags t N A) :: byte)"
    by simp
  then have "15 - length N' - 1 = ccm_flags t N A"
    using ccm_flags_bounds[OF t N, of A] assms(2) by (simp add: unat_of_nat_byte)
  moreover have "15 - length N' - 1 < 8"
    using assms(2) by (simp, arith)
  ultimately show False
    using ccm_flags_bounds[OF t N, of A] by linarith
qed

text \<open>Counter blocks of different nonces or indices differ. The lemma is for valid nonces and
  for indices that fit into the counter field.\<close>

lemma ccm_counter_inj:
  assumes N: "length N \<in> {7..13}" and N': "length N' \<in> {7..13}"
    and i: "i < 256 ^ (15 - length N)" and i': "i' < 256 ^ (15 - length N')"
    and eq: "ccm_counter N i = ccm_counter N' i'"
  shows "N = N' \<and> i = i'"
proof -
  have b: "of_nat (15 - length N - 1) # N @ be_bytes (15 - length N) i =
      (of_nat (15 - length N' - 1) :: byte) # N' @ be_bytes (15 - length N') i'"
    using arg_cong[OF eq, of bytes_of_block] N N' by (simp add: bytes_ccm_counter)
  then have "unat (of_nat (15 - length N - 1) :: byte) = unat (of_nat (15 - length N' - 1) :: byte)"
    by simp
  then have "15 - length N - 1 = 15 - length N' - 1"
    using N N' by (simp add: unat_of_nat_byte)
  then have len: "length N = length N'"
    using N N' by (simp, arith)
  then have "N = N'" and "be_bytes (15 - length N) i = be_bytes (15 - length N) i'"
    using b by simp_all
  moreover have "i = i'"
    using be_bytes_inj[OF calculation(2) i] i' len by simp
  ultimately show ?thesis
    by simp
qed

text \<open>The length of nonempty associated data of fewer than @{text "2\<^sup>6\<^sup>4"} bytes can be read
  from the first ten bytes of its encoding.\<close>

definition ccm_adlen :: "byte list \<Rightarrow> nat" where
  "ccm_adlen h = (if h ! 0 = 0xFF \<and> h ! 1 = 0xFF then be_val (take 8 (drop 2 h))
     else if h ! 0 = 0xFF \<and> h ! 1 = 0xFE then be_val (take 4 (drop 2 h))
     else be_val (take 2 h))"

lemma ccm_adlen_encode:
  assumes "A \<noteq> []" and "length A < 2 ^ 64"
  shows "ccm_adlen (take 10 (ccm_encode_ad A @ ys)) = length A"
proof (cases "length A < 2 ^ 16 - 2 ^ 8")
  case True
  have "length A div 256 < 255"
    using True by simp
  then have "unat (of_nat (length A div 256) :: byte) \<noteq> unat (0xFF :: byte)"
    by (simp add: unat_of_nat_byte)
  then have h0: "(of_nat (length A div 256) :: byte) \<noteq> 0xFF"
    by (rule contrapos_nn) simp
  have enc: "ccm_encode_ad A = be_bytes 2 (length A) @ A"
    using True assms(1) by (simp add: ccm_encode_ad_def)
  have b2: "be_bytes 2 (length A) = [of_nat (length A div 256), of_nat (length A)]"
    by (simp add: be_bytes_Suc numeral_2_eq_2 be_bytes_def)
  have "be_val (be_bytes 2 (length A)) = length A"
    using True by (simp add: be_val_be_bytes)
  then show ?thesis
    using h0 by (simp add: ccm_adlen_def enc b2)
next
  case False
  show ?thesis
  proof (cases "length A < 2 ^ 32")
    case True
    have enc: "ccm_encode_ad A = [0xFF, 0xFE] @ be_bytes 4 (length A) @ A"
      using True False assms(1) by (simp add: ccm_encode_ad_def)
    have "be_val (be_bytes 4 (length A)) = length A"
      using True by (simp add: be_val_be_bytes)
    then show ?thesis
      by (simp add: ccm_adlen_def enc)
  next
    case big: False
    have enc: "ccm_encode_ad A = [0xFF, 0xFF] @ be_bytes 8 (length A) @ A"
      using big False assms(1) by (simp add: ccm_encode_ad_def)
    have "be_val (be_bytes 8 (length A)) = length A"
      using assms(2) by (simp add: be_val_be_bytes)
    then show ?thesis
      by (simp add: ccm_adlen_def enc)
  qed
qed

lemma ccm_encode_ad_suffix: "\<exists>X. ccm_encode_ad A = X @ A"
  by (simp add: ccm_encode_ad_def)

lemma prefix_concat_map: "prefix xs ys \<Longrightarrow> prefix (concat (map f xs)) (concat (map f ys))"
  by (auto simp: prefix_def)

lemma length_ccm_format_dvd: "length N \<le> 15 \<Longrightarrow> 16 dvd length (ccm_format t N A P)"
  using dvd_length_zero_pad[of "ccm_encode_ad A"] dvd_length_zero_pad[of P]
  by (simp add: ccm_format_def length_ccm_b0)

lemma ccm_format_prefix_bytes:
  assumes "length N \<le> 15" and "length N' \<le> 15"
    and "prefix (blocks_of (ccm_format t N A P)) (blocks_of (ccm_format t N' A' P'))"
  shows "prefix (ccm_format t N A P) (ccm_format t N' A' P')"
  using prefix_concat_map[OF assms(3), of bytes_of_block]
  by (simp only: concat_blocks_of length_ccm_format_dvd assms(1,2))

text \<open>The formatted inputs of valid parameters are prefix-free, and the formatting is
  injective. The first block gives the nonce, the payload length and whether there is associated
  data. The next bytes give the length of the associated data. These values fix the total length.\<close>

lemma ccm_format_prefix:
  assumes v: "ccm_valid t N A P" and v': "ccm_valid t N' A' P'"
    and pre: "prefix (ccm_format t N A P) (ccm_format t N' A' P')"
  shows "N = N' \<and> A = A' \<and> P = P'"
proof -
  have t: "t \<in> {4, 6, 8, 10, 12, 14, 16}" and N: "length N \<in> {7..13}" and N': "length N' \<in> {7..13}"
    and lP: "length P < 2 ^ (8 * (15 - length N))" and lP': "length P' < 2 ^ (8 * (15 - length N'))"
    and lA: "length A < 2 ^ 64" and lA': "length A' < 2 ^ 64"
    using v v' by (simp_all add: ccm_valid_def)
  define R where "R = zero_pad (ccm_encode_ad A) @ zero_pad P"
  define R' where "R' = zero_pad (ccm_encode_ad A') @ zero_pad P'"
  obtain zs where f: "ccm_b0 t N' A' P' @ R' = ccm_b0 t N A P @ R @ zs"
    using pre by (auto simp: prefix_def ccm_format_def R_def R'_def)
  have "length (ccm_b0 t N' A' P') = length (ccm_b0 t N A P)"
    using N N' by (simp add: length_ccm_b0)
  then have B: "ccm_b0 t N' A' P' = ccm_b0 t N A P" and RR: "R' = R @ zs"
    using f by simp_all
  have hd: "(of_nat (ccm_flags t N' A') :: byte) = of_nat (ccm_flags t N A)"
    and tl: "N' @ be_bytes (15 - length N') (length P') = N @ be_bytes (15 - length N) (length P)"
    using B by (simp_all add: ccm_b0_flags)
  have "ccm_flags t N' A' = ccm_flags t N A"
    using arg_cong[OF hd, of unat] ccm_flags_bounds[OF t N, of A] ccm_flags_bounds[OF t N', of A']
    by (simp add: unat_of_nat_byte)
  then have fl: "ccm_flags t N' A' mod 8 = ccm_flags t N A mod 8"
      "ccm_flags t N' A' div 64 = ccm_flags t N A div 64"
    by simp_all
  have "15 - length N' - 1 = 15 - length N - 1"
    using fl(1) by (simp only: ccm_flags_mod[OF N] ccm_flags_mod[OF N'])
  then have lN: "length N' = length N"
    using N N' by (simp, arith)
  have t16: "t \<le> 16"
    using t by auto
  have AA: "(A' = []) = (A = [])"
    using fl(2) unfolding ccm_flags_div[OF t16 N] ccm_flags_div[OF t16 N'] by
        (simp split: if_splits)
  have NN: "N' = N" and "be_bytes (15 - length N) (length P') = be_bytes (15 - length N) (length P)"
    using tl lN by simp_all
  moreover have "(2 :: nat) ^ (8 * (15 - length N)) = 256 ^ (15 - length N)"
    by (simp add: power_mult)
  ultimately have PP: "length P' = length P"
    using be_bytes_inj[of "15 - length N" "length P'" "length P"] lP lP' lN by simp
  have AL: "length A' = length A"
  proof (cases "A = []")
    case False
    then have A'ne: "A' \<noteq> []"
      using AA by simp
    have R: "R = ccm_encode_ad A @
        (replicate ((16 - length (ccm_encode_ad A) mod 16) mod 16) 0 @ zero_pad P)"
      by (simp add: R_def zero_pad_def)
    have R'': "R' = ccm_encode_ad A' @
        (replicate ((16 - length (ccm_encode_ad A') mod 16) mod 16) 0 @ zero_pad P')"
      by (simp add: R'_def zero_pad_def)
    have "0 < length (zero_pad (ccm_encode_ad A))"
      using False by (simp add: zero_pad_def ccm_encode_ad_def)
    then have "16 \<le> length (zero_pad (ccm_encode_ad A))"
      using dvd_length_zero_pad by (rule dvd_imp_le[rotated])
    then have "10 \<le> length R"
      by (simp add: R_def)
    then have "take 10 R' = take 10 R"
      by (simp add: RR)
    then have "ccm_adlen (take 10 R') = ccm_adlen (take 10 R)"
      by simp
    then show ?thesis
      unfolding R R'' ccm_adlen_encode[OF False lA] ccm_adlen_encode[OF A'ne lA'] .
  qed (use AA in simp)
  have le: "length (ccm_encode_ad A') = length (ccm_encode_ad A)"
    using AL AA by (simp add: ccm_encode_ad_def)
  have lz: "length (zero_pad (ccm_encode_ad A')) = length (zero_pad (ccm_encode_ad A))"
    "length (zero_pad P') = length (zero_pad P)"
    using le PP by (simp_all only: length_zero_pad)
  then have "length R' = length R"
    by (simp add: R_def R'_def)
  then have "R' = R"
    using RR by simp
  then have z1: "zero_pad (ccm_encode_ad A') = zero_pad (ccm_encode_ad A)" and z2:
      "zero_pad P' = zero_pad P"
    using lz by (simp_all add: R_def R'_def)
  have PPP: "P' = P"
    using zero_pad_inj[OF z2 PP] .
  have e: "ccm_encode_ad A' = ccm_encode_ad A"
    using zero_pad_inj[OF z1 le] .
  obtain X X' where X: "ccm_encode_ad A = X @ A" and X': "ccm_encode_ad A' = X' @ A'"
    using ccm_encode_ad_suffix[of A] ccm_encode_ad_suffix[of A'] by blast
  have "X' @ A' = X @ A"
    using e X X' by simp
  then have "A' = A"
    using AL by simp
  then show ?thesis
    using NN PPP by simp
qed

lemma ccm_blocks_prefix:
  assumes v: "ccm_valid t N A P" and v': "ccm_valid t N' A' P'"
    and pre: "prefix (blocks_of (ccm_format t N A P)) (blocks_of (ccm_format t N' A' P'))"
  shows "N = N' \<and> A = A' \<and> P = P'"
proof -
  have "length N \<le> 15" "length N' \<le> 15"
    using v v' by (auto simp: ccm_valid_def)
  then show ?thesis
    using ccm_format_prefix[OF v v' ccm_format_prefix_bytes[OF _ _ pre]] by simp
qed

lemma blocks_ccm_format:
  assumes "length N \<le> 15"
  shows "blocks_of (ccm_format t N A P) =
      of_bytes (ccm_b0 t N A P) # blocks_of (zero_pad (ccm_encode_ad A) @ zero_pad P)"
proof -
  obtain b bs where B: "ccm_b0 t N A P = b # bs" and l: "length bs = 15"
    using length_ccm_b0[OF assms, of t A P] by (cases "ccm_b0 t N A P") auto
  show ?thesis
    unfolding ccm_format_def B blocks_of_def using l by simp
qed

subsubsection \<open>Several Walks in the Tree\<close>

text \<open>\<^latex>\<open>\texttt{CCM}\<close> calls the cipher on the formatted input with \<^latex>\<open>\texttt{CBC-MAC}\<close> and on
  the counter blocks. A counter block @{text c} is the one-block path @{text "[c]"}, and its input
  is @{text c}. Therefore the tree of \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close> holds all calls. A call of
  \<^latex>\<open>\texttt{CCM}\<close> is a list of walks, each from the root. The walks return the values at the ends
  of their paths.\<close>

primrec tree_walks :: "block list list \<Rightarrow> (block list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow>
    (block list \<times> (block list \<rightharpoonup> block) \<times> bool) spmf" where
  "tree_walks [] Y b = return_spmf ([], Y, b)"
| "tree_walks (x # xs) Y b = bind_spmf (tree_walk [] x Y b) (\<lambda>(Y1, b1).
     map_spmf (\<lambda>(vs, Y2, b2). (chain_val Y1 x # vs, Y2, b2)) (tree_walks xs Y1 b1))"

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

definition path_nodes :: "block list list \<Rightarrow> block list set" where
  "path_nodes xs = {Q. Q \<noteq> [] \<and> (\<exists>x \<in> set xs. prefix Q x)}"

lemma path_nodes_Cons: "path_nodes (x # xs) = path_nodes [x] \<union> path_nodes xs"
  by (auto simp: path_nodes_def)

lemma path_nodes_single: "path_nodes [x] \<subseteq> (\<lambda>n. take n x) ` {Suc 0..length x}"
proof
  fix Q
  assume "Q \<in> path_nodes [x]"
  then have "Q \<noteq> []" and "prefix Q x"
    by (simp_all add: path_nodes_def)
  then have "Q = take (length Q) x" and "length Q \<in> {Suc 0..length x}"
    by (auto simp: prefix_def Suc_le_eq)
  then show "Q \<in> (\<lambda>n. take n x) ` {Suc 0..length x}"
    by blast
qed

lemma finite_card_path_nodes:
    "finite (path_nodes xs) \<and> card (path_nodes xs) \<le> sum_list (map length xs)"
proof (induct xs)
  case Nil
  then show ?case
    by (simp add: path_nodes_def)
next
  case (Cons x xs)
  have f1: "finite (path_nodes [x])"
    by (rule finite_subset[OF path_nodes_single]) simp
  have c1: "card (path_nodes [x]) \<le> length x"
    using card_mono[OF _ path_nodes_single[of x]]
        card_image_le[of "{Suc 0..length x}" "\<lambda>n. take n x"] by simp
  have "card (path_nodes (x # xs)) \<le> card (path_nodes [x]) + card (path_nodes xs)"
    unfolding path_nodes_Cons[of x xs] by (rule card_Un_le)
  then show ?case
    using Cons f1 c1 by (simp add: path_nodes_Cons[of x xs])
qed

lemma lossless_tree_walks [simp]: "lossless_spmf (tree_walks xs Y b)"
  by (induct xs arbitrary: Y b) (auto simp: split_def)

lemma tree_walks_flag: "(vs, Y', b') \<in> set_spmf (tree_walks xs Y b) \<Longrightarrow> b \<Longrightarrow> b'"
proof (induct xs arbitrary: Y b vs)
  case (Cons x xs)
  then obtain Y1 b1 vs1 where w: "(Y1, b1) \<in> set_spmf (tree_walk [] x Y b)"
    and r: "(vs1, Y', b') \<in> set_spmf (tree_walks xs Y1 b1)"
    by auto
  show ?case
    using Cons.hyps[OF r node_walk_flag[OF w Cons.prems(2)]] .
qed simp

lemma tree_walk_nodes:
  assumes "(Y', b') \<in> set_spmf (tree_walk [] x Y b)" and "tree_closed Y"
  shows "tree_closed Y' \<and> dom Y \<subseteq> dom Y' \<and> dom Y' \<subseteq> dom Y \<union> path_nodes [x] \<and>
      ((b \<longrightarrow> tree_coll Y) \<longrightarrow> b' \<longrightarrow> tree_coll Y')"
proof -
  have I: "tree_closed Y' \<and> dom Y \<subseteq> dom Y' \<and> dom Y' \<subseteq> dom Y \<union> (\<lambda>n. take n x) ` {Suc 0..length x} \<and>
      ((b \<longrightarrow> tree_coll Y) \<longrightarrow> b' \<longrightarrow> tree_coll Y')"
    using node_walk_inv[OF assms disjI1[OF refl] label_stable_const] by simp
  have "(\<lambda>n. take n x) ` {Suc 0..length x} \<subseteq> path_nodes [x]"
    by (auto simp: path_nodes_def take_is_prefix)
  then show ?thesis
    using I by blast
qed

lemma tree_walks_nodes:
  assumes "(vs, Y', b') \<in> set_spmf (tree_walks xs Y b)" and "tree_closed Y"
  shows "tree_closed Y' \<and> dom Y \<subseteq> dom Y' \<and> dom Y' \<subseteq> dom Y \<union> path_nodes xs \<and>
    ((b \<longrightarrow> tree_coll Y) \<longrightarrow> b' \<longrightarrow> tree_coll Y') \<and> length vs = length xs"
  using assms
proof (induct xs arbitrary: Y b vs)
  case Nil
  then show ?case
    by (simp add: path_nodes_def)
next
  case (Cons x xs)
  then obtain Y1 b1 vs1 where w: "(Y1, b1) \<in> set_spmf (tree_walk [] x Y b)"
    and r: "(vs1, Y', b') \<in> set_spmf (tree_walks xs Y1 b1)" and vs: "vs = chain_val Y1 x # vs1"
    by auto
  note I1 = tree_walk_nodes[OF w Cons.prems(2)]
  note I2 = Cons.hyps[OF r conjunct1[OF I1]]
  have "dom Y' \<subseteq> dom Y \<union> path_nodes (x # xs)"
    using I1 I2 path_nodes_Cons[of x xs] by blast
  moreover have "length vs = length (x # xs)"
    using I2 vs by simp
  ultimately show ?case
    using I1 I2 by blast
qed

text \<open>A shift changes only the nodes that do not satisfy @{text V}. Therefore the walks to paths
  that satisfy @{text V} return the same values after a shift.\<close>

lemma tree_walks_shift:
  assumes "\<forall>x \<in> set xs. V x"
  shows "rel_spmf (\<lambda>(vs1, Y1, b1) (vs2, Y2, b2). vs1 = vs2 \<and> Y2 = tree_shift V d Y1)
    (tree_walks xs Y b) (tree_walks xs (tree_shift V d Y) b2)"
  using assms
proof (induct xs arbitrary: Y b b2)
  case Nil
  then show ?case
    by simp
next
  case (Cons x xs)
  show ?case
    unfolding tree_walks.simps
  proof (rule rel_spmf_bindI[OF node_walk_shift[where S = "\<lambda>Q. \<not> V Q" and d = d and P = "[]"
      and as = x and Y = Y and b = b and ?b2.0 = b2]])
    fix p1 p2 :: "(block list \<rightharpoonup> block) \<times> bool"
    assume r: "(\<lambda>(Y1, b1) (Y2, b2). Y2 = tree_shift V d Y1) p1 p2"
    obtain Y1 b1 b2' where p1: "p1 = (Y1, b1)" and p2: "p2 = (tree_shift V d Y1, b2')"
      using r by (cases p1; cases p2) auto
    have "chain_val (tree_shift V d Y1) x = chain_val Y1 x"
      using Cons.prems by (simp add: chain_val_node_shift)
    then show "rel_spmf (\<lambda>(vs1, Y1, b1) (vs2, Y2, b2). vs1 = vs2 \<and> Y2 = tree_shift V d Y1)
        ((\<lambda>(Y1, b1).
           map_spmf (\<lambda>(vs, Y2, b2). (chain_val Y1 x # vs, Y2, b2)) (tree_walks xs Y1 b1)) p1)
        ((\<lambda>(Y1, b1).
           map_spmf (\<lambda>(vs, Y2, b2). (chain_val Y1 x # vs, Y2, b2)) (tree_walks xs Y1 b1)) p2)"
      unfolding p1 p2 prod.case spmf_rel_map
      using Cons.prems by (auto intro: rel_spmf_mono[OF Cons.hyps])
  qed
qed

text \<open>The function @{text ro_walks} is the random function under the same walks. It has the
  tree as ghost state.\<close>

primrec ro_walks :: "block list list \<Rightarrow> (block \<rightharpoonup> block) \<Rightarrow> (block list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow>
    (block list \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool) spmf" where
  "ro_walks [] \<sigma> Y b = return_spmf ([], \<sigma>, Y, b)"
| "ro_walks (x # xs) \<sigma> Y b = bind_spmf (ro_walk [] x \<sigma> Y b) (\<lambda>(\<sigma>1, Y1, b1).
     map_spmf (\<lambda>(vs, \<sigma>2, Y2, b2). (chain_val Y1 x # vs, \<sigma>2, Y2, b2)) (ro_walks xs \<sigma>1 Y1 b1))"

lemma lossless_ro_walks [simp]: "lossless_spmf (ro_walks xs \<sigma> Y b)"
  by (induct xs arbitrary: \<sigma> Y b) (auto simp: split_def)

lemma ro_walks_flag: "(vs, \<sigma>', Y', b') \<in> set_spmf (ro_walks xs \<sigma> Y b) \<Longrightarrow> b \<Longrightarrow> b'"
proof (induct xs arbitrary: \<sigma> Y b vs)
  case (Cons x xs)
  then obtain \<sigma>1 Y1 b1 vs1 where w: "(\<sigma>1, Y1, b1) \<in> set_spmf (ro_walk [] x \<sigma> Y b)"
    and r: "(vs1, \<sigma>', Y', b') \<in> set_spmf (ro_walks xs \<sigma>1 Y1 b1)"
    by auto
  show ?case
    using Cons.hyps[OF r node_ro_walk_flag[OF w Cons.prems(2)]] .
qed simp

lemma ro_walks_append:
  "ro_walks (xs @ ys) \<sigma> Y b = bind_spmf (ro_walks xs \<sigma> Y b) (\<lambda>(vs, \<sigma>1, Y1, b1).
     map_spmf (\<lambda>(ws, \<sigma>2, Y2, b2). (vs @ ws, \<sigma>2, Y2, b2)) (ro_walks ys \<sigma>1 Y1 b1))"
  by (induct xs arbitrary: \<sigma> Y b) (simp_all add: map_spmf_conv_bind_spmf split_def)

text \<open>Until the flag is set, the random function and the tree world agree.\<close>

lemma ro_tree_walks:
  assumes "tree_rel \<sigma> Y"
  shows "rel_spmf
      (\<lambda>(vs1, \<sigma>', Y1, b1) (vs2, Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> vs1 = vs2 \<and> Y1 = Y2 \<and> tree_rel \<sigma>' Y2))
    (ro_walks xs \<sigma> Y b) (tree_walks xs Y b)"
  using assms
proof (induct xs arbitrary: \<sigma> Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons x xs)
  have w: "rel_spmf (\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> tree_rel \<sigma>' Y2))
      (ro_walk [] x \<sigma> Y b) (tree_walk [] x Y b)"
    by (rule node_ro_tree_walk[OF Cons.prems disjI1[OF refl] label_stable_const]) simp
  show ?case
    unfolding ro_walks.simps tree_walks.simps
  proof (rule rel_spmf_bindI[OF w])
    fix p1 p2
    assume r: "(\<lambda>(\<sigma>', Y1, b1) (Y2, b2). b1 = b2 \<and> (\<not> b2 \<longrightarrow> Y1 = Y2 \<and> tree_rel \<sigma>' Y2)) p1 p2"
    obtain \<sigma>1 Y1 b1 Y2 where p1: "p1 = (\<sigma>1, Y1, b1)" and p2: "p2 = (Y2, b1)"
      and r': "\<not> b1 \<longrightarrow> Y1 = Y2 \<and> tree_rel \<sigma>1 Y2"
      using r by (cases p1; cases p2) auto
    show "rel_spmf (\<lambda>(vs1, \<sigma>', Y1, b1) (vs2, Y2, b2).
       b1 = b2 \<and> (\<not> b2 \<longrightarrow> vs1 = vs2 \<and> Y1 = Y2 \<and> tree_rel \<sigma>' Y2))
        ((\<lambda>(\<sigma>1, Y1, b1).
           map_spmf (\<lambda>(vs, \<sigma>2, Y2, b2). (chain_val Y1 x # vs, \<sigma>2, Y2, b2)) (ro_walks xs \<sigma>1 Y1 b1))
            p1)
        ((\<lambda>(Y1, b1).
           map_spmf (\<lambda>(vs, Y2, b2). (chain_val Y1 x # vs, Y2, b2)) (tree_walks xs Y1 b1)) p2)"
    proof (cases b1)
      case True
      show ?thesis
        unfolding p1 p2 prod.case spmf_rel_map
        by (rule rel_spmf_lossless) (auto simp: True dest: ro_walks_flag tree_walks_flag)
    next
      case False
      then have "Y1 = Y2" and "tree_rel \<sigma>1 Y2"
        using r' by simp_all
      then show ?thesis
        unfolding p1 p2 prod.case spmf_rel_map by (auto intro: rel_spmf_mono[OF Cons.hyps])
    qed
  qed
qed

text \<open>The oracle versions of \<^latex>\<open>\texttt{CBC-MAC}\<close> and of the counter blocks are walks.\<close>

lemma exec_ro_cbc_mac_gpv:
  "exec_gpv cipher_prf.random_oracle (cbc_mac_gpv x) \<sigma> = map_spmf
      (\<lambda>(\<sigma>', Y', b'). (chain_val Y' x, \<sigma>')) (ro_walk [] x \<sigma> Y b)"
  using exec_ro_cbc_chain_gpv[of Y "[]" x \<sigma> b] by (simp add: cbc_mac_gpv_def)

lemma ro_walk_single:
  "ro_walk [] [c] \<sigma> Y b = map_spmf
      (\<lambda>(v, \<sigma>'). (\<sigma>', Y([c] \<mapsto> v), b \<or> ([c] \<notin> dom Y \<and> c \<in> chain_in Y ` dom Y)))
    (cipher_prf.random_oracle \<sigma> c)"
  by (simp add: map_spmf_conv_bind_spmf split_def)

lemma exec_ro_query_all:
  "exec_gpv cipher_prf.random_oracle (query_all cs) \<sigma> = map_spmf (\<lambda>(vs, \<sigma>', Y', b'). (vs, \<sigma>'))
      (ro_walks (map (\<lambda>c. [c]) cs) \<sigma> Y b)"
proof (induct cs arbitrary: \<sigma> Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons c cs)
  have IH: "exec_gpv cipher_prf.random_oracle (query_all cs) (snd y) \<bind>
      (\<lambda>xa. return_spmf (fst y # fst xa, snd xa)) =
      ro_walks (map (\<lambda>c. [c]) cs) (snd y) (Y([c] \<mapsto> fst y))
          (b \<or> [c] \<notin> dom Y \<and> c \<in> chain_in Y ` dom Y) \<bind>
        (\<lambda>ya. return_spmf (fst y # fst ya, fst (snd ya)))" for y
    unfolding Cons.hyps[of "snd y" "Y([c] \<mapsto> fst y)" "b \<or> [c] \<notin> dom Y \<and> c \<in> chain_in Y ` dom Y"]
    by (simp add: map_spmf_conv_bind_spmf split_def)
  show ?case
    by (simp add: exec_gpv_bind ro_walk_single map_spmf_conv_bind_spmf split_def IH)
qed

text \<open>The paths of one encryption are the formatted input, the counter blocks of the payload
  and counter block 0. The ciphertext is computed from the values at their ends.\<close>

definition ccm_ctrs :: "byte list \<Rightarrow> nat \<Rightarrow> block list" where
  "ccm_ctrs N p = map (ccm_counter N) [1..<(p + 15) div 16 + 1]"

definition ccm_paths :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> block list list" where
  "ccm_paths t N A P = blocks_of (ccm_format t N A P) # map (\<lambda>c. [c])
      (ccm_ctrs N (length P) @ [ccm_counter N 0])"

definition ccm_out :: "nat \<Rightarrow> byte list \<Rightarrow> block list \<Rightarrow> byte list" where
  "ccm_out t P vs = xor_bytes P (concat (map bytes_of_block (butlast (tl vs)))) @
     xor_bytes (take t (bytes_of_block (hd vs))) (bytes_of_block (last vs))"

lemma exec_ro_ccm_encrypt:
  "exec_gpv cipher_prf.random_oracle (ccm_encrypt_gpv t N A P) \<sigma> =
    map_spmf (\<lambda>(vs, \<sigma>', Y', b'). (ccm_out t P vs, \<sigma>')) (ro_walks (ccm_paths t N A P) \<sigma> Y b)"
proof -
  define x where "x = blocks_of (ccm_format t N A P)"
  define cs where "cs = ccm_ctrs N (length P)"
  define c0 where "c0 = ccm_counter N 0"
  let ?F = "\<lambda>T S S0.
     xor_bytes P (concat (map bytes_of_block S)) @ xor_bytes (take t (bytes_of_block T))
       (bytes_of_block S0)"
  have "exec_gpv cipher_prf.random_oracle (ccm_encrypt_gpv t N A P) \<sigma> =
      exec_gpv cipher_prf.random_oracle (cbc_mac_gpv x) \<sigma> \<bind> (\<lambda>(T, \<sigma>1).
        exec_gpv cipher_prf.random_oracle (query_all cs) \<sigma>1 \<bind> (\<lambda>(S, \<sigma>2).
          cipher_prf.random_oracle \<sigma>2 c0 \<bind> (\<lambda>(S0, \<sigma>3). return_spmf (?F T S S0, \<sigma>3))))"
    by (simp add: ccm_encrypt_gpv_def exec_gpv_bind split_def x_def cs_def c0_def ccm_ctrs_def)
  also have "\<dots> = ro_walk [] x \<sigma> Y b \<bind> (\<lambda>(\<sigma>1, Y1, b1).
        ro_walks (map (\<lambda>c. [c]) cs) \<sigma>1 Y1 b1 \<bind> (\<lambda>(S, \<sigma>2, Y2, b2).
          ro_walk [] [c0] \<sigma>2 Y2 b2 \<bind>
              (\<lambda>(\<sigma>3, Y3, b3). return_spmf (?F (chain_val Y1 x) S (chain_val Y3 [c0]), \<sigma>3))))"
    unfolding exec_ro_cbc_mac_gpv[of x \<sigma> Y b] bind_map_spmf
  proof (rule bind_spmf_cong[OF refl], goal_cases)
    case (1 p)
    obtain \<sigma>1 Y1 b1 where p: "p = (\<sigma>1, Y1, b1)" by (rule prod_cases3)
    show ?case
      by (simp add: p exec_ro_query_all[of cs \<sigma>1 Y1 b1] bind_map_spmf split_def o_def)
  qed
  also have "\<dots> = map_spmf (\<lambda>(vs, \<sigma>', Y', b'). (ccm_out t P vs, \<sigma>'))
      (ro_walks (ccm_paths t N A P) \<sigma> Y b)"
    unfolding ccm_paths_def x_def[symmetric] cs_def[symmetric] c0_def[symmetric] map_append list.map
    by (simp add: ro_walks_append map_bind_spmf bind_map_spmf ccm_out_def split_def o_def)
  finally show ?thesis .
qed

text \<open>Distinct counter blocks that are not nodes give independent uniform values.\<close>

lemma tree_walks_fresh:
  assumes "distinct cs" and "\<forall>c \<in> set cs. [c] \<notin> dom Y"
  shows "map_spmf fst (tree_walks (map (\<lambda>c. [c]) cs) Y f) = uniform_blocks (length cs)"
  using assms
proof (induct cs arbitrary: Y f)
  case Nil
  then show ?case
    by simp
next
  case (Cons c cs)
  have IH:
      "map_spmf fst (tree_walks (map (\<lambda>c. [c]) cs) (Y([c] \<mapsto> v)) f') = uniform_blocks (length cs)"
      for v f'
  proof (rule Cons.hyps)
    show "distinct cs"
      using Cons.prems(1) by simp
    show "\<forall>c' \<in> set cs. [c'] \<notin> dom (Y([c] \<mapsto> v))"
      using Cons.prems by auto
  qed
  have IH': "tree_walks (map (\<lambda>c. [c]) cs) (Y([c] \<mapsto> v)) f' \<bind> (\<lambda>ya. return_spmf (v # fst ya)) =
      uniform_blocks (length cs) \<bind> (\<lambda>ys. return_spmf (v # ys))" for v f'
    using arg_cong[OF IH[of v f'], of "map_spmf (Cons v)"] by
        (simp add: spmf.map_comp o_def map_spmf_conv_bind_spmf)
  show ?case
    using Cons.prems(2) by
        (simp add: map_bind_spmf o_def split_def bind_map_spmf map_spmf_conv_bind_spmf IH')
qed


subsubsection \<open>Reduction for AEAD Modes\<close>

text \<open>As for the confidentiality modes (\<^latex>\<open>Section~\ref{sec:cpa-red}\<close>), the reduction plays two
  games. With the cipher as
  oracle, it plays the \<^latex>\<open>\texttt{IND-CPA}\<close> game of the mode. With a random function, it plays a
  game whose oracle runs the oracle version of the mode on the lazily sampled table.\<close>

definition aead_rf_oracle :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> 'x list bc_gpv) \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow>
    ('n \<times> 'x list \<times> 'x list \<times> 'x list, 'x list option, 'n set \<times> (block \<rightharpoonup> block)) callee" where
  "aead_rf_oracle enc V b = (\<lambda>(U, \<sigma>) (n, a, m0, m1).
     if n \<notin> U \<and> length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
       map_spmf (\<lambda>(c, \<sigma>'). (Some c, insert n U, \<sigma>'))
         (exec_gpv cipher_prf.random_oracle (enc n a (if b then m0 else m1)) \<sigma>)
     else return_spmf (None, U, \<sigma>))"

definition aead_rf_game :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> 'x list bc_gpv) \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n, 'x list) aead_cpa_adversary \<Rightarrow> bool spmf" where
  "aead_rf_game enc V \<A> = do {
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (aead_rf_oracle enc V b) \<A> ({}, Map.empty);
     return_spmf (b' = b)
   }"

lemma aead_cpa_game_0:
  assumes "\<And>k n a m. exec_gpv (cipher_prf.prf_oracle k) (enc n a m) () =
      return_spmf (aead_encrypt M (cipher k) n a m, ())"
  shows "cipher_prf.game_0 (aead_cpa_reduction enc V \<A>) = aead_ind_cpa_game M V \<A>"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_0_def aead_cpa_reduction_def aead_ind_cpa_game_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] assms cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
        rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. fst s1 = s2"]], auto simp:
        aead_lr_oracle_def map_spmf_conv_bind_spmf split_def intro!: rel_spmf_bind_reflI)

lemma aead_cpa_game_1: "cipher_prf.game_1 (aead_cpa_reduction enc V \<A>) = aead_rf_game enc V \<A>"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_1_def aead_cpa_reduction_def aead_rf_game_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b"]
        rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. s1 = s2"]], auto simp:
        aead_rf_oracle_def map_spmf_conv_bind_spmf split_def intro!: rel_spmf_bind_reflI)

text \<open>In the real world, the oracle version of \<^latex>\<open>\texttt{CCM}\<close> computes
  \<^latex>\<open>\texttt{CCM}\<close>.\<close>

lemma exec_prf_query_all:
    "exec_gpv (cipher_prf.prf_oracle k) (query_all cs) () = return_spmf (map (cipher k) cs, ())"
  by (induct cs) (simp_all add: exec_gpv_bind cipher_prf.prf_oracle_def)

lemma exec_prf_ccm_encrypt:
  "exec_gpv (cipher_prf.prf_oracle k) (ccm_encrypt_gpv t N A P) () =
      return_spmf (aead_encrypt (\<C>\<C>\<M> t) (cipher k) N A P, ())"
  by (simp add: ccm_encrypt_gpv_def exec_gpv_bind exec_prf_cbc_mac_gpv exec_prf_query_all
      cipher_prf.prf_oracle_def ccm_def ccm_encrypt_def ccm_tag_def ccm_keystream_def
      cbc_mac_mode_def o_def)


subsubsection \<open>Fresh Counter Blocks hide the Payload and the Tag\<close>

text \<open>This part proves that, with fresh counter blocks, the distribution of the ciphertext
  depends only on the lengths of the payload and of the tag.\<close>

lemma byte_at_xor: "byte_at (a XOR b :: 'a::len word) i = byte_at a i XOR byte_at b i"
  by (rule bit_word_eqI) (auto simp: bit_byte_at bit_xor_iff)

lemma bytes_of_block_xor:
    "bytes_of_block (a XOR b) = xor_bytes (bytes_of_block a) (bytes_of_block b)"
  by (simp add: bytes_of_block_def xor_bytes_def byte_at_xor zip_map_map zip_same_conv_map)

lemma zip_take_left_length: "zip X (take (length X) B) = zip X B"
proof (induct X arbitrary: B)
  case (Cons x X)
  then show ?case
    by (cases B) simp_all
qed simp

lemma xor_bytes_append_left:
    "length X \<le> length B \<Longrightarrow> xor_bytes X B = take (length X) (xor_bytes (X @ R) B)"
  by (simp add: xor_bytes_def take_map take_zip zip_take_left_length)

lemma xor_bytes_append_right:
  "length B = 16 \<Longrightarrow> xor_bytes X (B @ C) = xor_bytes (take 16 X) B @ xor_bytes (drop 16 X) C"
  by (simp add: xor_bytes_def zip_append2)

text \<open>A list of at most 16 bytes XORed with a uniform block is uniform.\<close>

lemma xor_uniform_bytes:
  assumes "length X \<le> 16"
  shows "map_spmf (\<lambda>v. xor_bytes X (bytes_of_block v)) (spmf_of_set UNIV) =
    map_spmf (\<lambda>v. take (length X) (bytes_of_block v)) (spmf_of_set UNIV)"
proof -
  define Z :: block where "Z = of_bytes (X @ replicate (16 - length X) 0)"
  have bZ: "bytes_of_block Z = X @ replicate (16 - length X) 0"
    unfolding Z_def using assms by (simp add: bytes_of_block_of_bytes)
  have "xor_bytes X (bytes_of_block v) = take (length X) (bytes_of_block (Z XOR v))" for v
    using assms by (simp add: bytes_of_block_xor bZ
        xor_bytes_append_left[of X _ "replicate (16 - length X) 0"])
  then have "map_spmf (\<lambda>v. xor_bytes X (bytes_of_block v)) (spmf_of_set UNIV) =
      map_spmf (\<lambda>v. take (length X) (bytes_of_block v)) (map_spmf (\<lambda>v. Z XOR v) (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def)
  then show ?thesis
    by (simp only: xor_uniform_block)
qed

lemma uniform_blocks_Suc_pair:
  "uniform_blocks (Suc n) = map_spmf (\<lambda>(v, vs). v # vs)
      (pair_spmf (spmf_of_set UNIV) (uniform_blocks n))"
  by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)

lemma uniform_blocks_snoc:
  "uniform_blocks (Suc n) = map_spmf (\<lambda>(S, v). S @ [v])
      (pair_spmf (uniform_blocks n) (spmf_of_set UNIV))"
proof (induct n)
  case 0
  then show ?case
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
next
  case (Suc n)
  show ?case
    by (subst uniform_blocks.simps, subst Suc) (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
qed

text \<open>The same holds for a keystream of @{text n} uniform blocks.\<close>

lemma xor_uniform_blocks_bytes:
  assumes "length X \<le> 16 * n"
  shows "map_spmf (\<lambda>vs. xor_bytes X (concat (map bytes_of_block vs))) (uniform_blocks n) =
    map_spmf (\<lambda>vs. take (length X) (concat (map bytes_of_block vs))) (uniform_blocks n)"
  using assms
proof (induct n arbitrary: X)
  case 0
  then show ?case
    by (simp add: xor_bytes_def)
next
  case (Suc n)
  let ?f = "\<lambda>(a :: byte list, b :: byte list). a @ b"
  have l: "length (drop 16 X) \<le> 16 * n" and l16: "length (take 16 X) \<le> 16"
    using Suc.prems by simp_all
  have "map_spmf (\<lambda>vs. xor_bytes X (concat (map bytes_of_block vs))) (uniform_blocks (Suc n)) =
      map_spmf ?f
          (pair_spmf (map_spmf (\<lambda>v. xor_bytes (take 16 X) (bytes_of_block v)) (spmf_of_set UNIV))
        (map_spmf (\<lambda>vs. xor_bytes (drop 16 X) (concat (map bytes_of_block vs)))
            (uniform_blocks n)))"
    unfolding uniform_blocks_Suc_pair by
        (simp add: pair_map_spmf spmf.map_comp o_def split_def xor_bytes_append_right)
  also have "\<dots> = map_spmf ?f
      (pair_spmf (map_spmf (\<lambda>v. take (length (take 16 X)) (bytes_of_block v)) (spmf_of_set UNIV))
        (map_spmf (\<lambda>vs. take (length (drop 16 X)) (concat (map bytes_of_block vs)))
            (uniform_blocks n)))"
    by (simp only: xor_uniform_bytes[OF l16] Suc.hyps[OF l])
  also have "\<dots> = map_spmf (\<lambda>vs. take (length X) (concat (map bytes_of_block vs)))
      (uniform_blocks (Suc n))"
    unfolding uniform_blocks_Suc_pair by
        (simp add: pair_map_spmf spmf.map_comp o_def split_def min_def)
  finally show ?case .
qed

text \<open>With fresh counter blocks, the ciphertext has the distribution @{text ccm_ct}, which
  depends only on the lengths.\<close>

definition ccm_ct :: "nat \<Rightarrow> nat \<Rightarrow> byte list spmf" where
  "ccm_ct t p = map_spmf
      (\<lambda>(S, S0). take p (concat (map bytes_of_block S)) @ take t (bytes_of_block S0))
     (pair_spmf (uniform_blocks ((p + 15) div 16)) (spmf_of_set UNIV))"

lemma ccm_out_uniform:
  assumes "t \<le> 16"
  shows "map_spmf (\<lambda>vs. ccm_out t P (T # vs)) (uniform_blocks (Suc ((length P + 15) div 16))) =
      ccm_ct t (length P)"
proof -
  let ?n = "(length P + 15) div 16"
  let ?f = "\<lambda>(a :: byte list, b :: byte list). a @ b"
  have lP: "length P \<le> 16 * ?n"
    by simp
  have lT: "length (take t (bytes_of_block T)) \<le> 16"
    by simp
  have "map_spmf (\<lambda>vs. ccm_out t P (T # vs)) (uniform_blocks (Suc ?n)) =
      map_spmf ?f (pair_spmf
          (map_spmf (\<lambda>S. xor_bytes P (concat (map bytes_of_block S))) (uniform_blocks ?n))
        (map_spmf (\<lambda>v. xor_bytes (take t (bytes_of_block T)) (bytes_of_block v))
            (spmf_of_set UNIV)))"
    unfolding uniform_blocks_snoc by
        (simp add: pair_map_spmf spmf.map_comp o_def split_def ccm_out_def)
  also have "\<dots> = ccm_ct t (length P)"
    unfolding xor_uniform_blocks_bytes[OF lP] xor_uniform_bytes[OF lT] ccm_ct_def
    using assms by (simp add: pair_map_spmf spmf.map_comp o_def split_def min_def)
  finally show ?thesis .
qed


subsubsection \<open>Tree World for CCM\<close>

text \<open>The random-function oracle of \<^latex>\<open>\texttt{CCM}\<close> has the tree as ghost state. The
  tree oracle samples a fresh value for every new node.\<close>

definition ccm_ro_oracle :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow>
    (byte list \<times> byte list \<times> byte list \<times> byte list, byte list option, byte list set \<times>
    (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool) callee" where
  "ccm_ro_oracle t V b = (\<lambda>(U, \<sigma>, Y, f) (n, a, m0, m1).
     if n \<notin> U \<and> length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
       map_spmf
         (\<lambda>(vs, \<sigma>', Y', f'). (Some (ccm_out t (if b then m0 else m1) vs), insert n U, \<sigma>', Y', f'))
         (ro_walks (ccm_paths t n a (if b then m0 else m1)) \<sigma> Y f)
     else return_spmf (None, U, \<sigma>, Y, f))"

definition ccm_tree_oracle :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow>
    (byte list \<times> byte list \<times> byte list \<times> byte list, byte list option, byte list set \<times>
    (block list \<rightharpoonup> block) \<times> bool) callee" where
  "ccm_tree_oracle t V b = (\<lambda>(U, Y, f) (n, a, m0, m1).
     if n \<notin> U \<and> length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
       map_spmf (\<lambda>(vs, Y', f'). (Some (ccm_out t (if b then m0 else m1) vs), insert n U, Y', f'))
         (tree_walks (ccm_paths t n a (if b then m0 else m1)) Y f)
     else return_spmf (None, U, Y, f))"

lemma ccm_rf_ro:
  "map_spmf fst (exec_gpv (aead_rf_oracle (ccm_encrypt_gpv t) V b) \<A> ({}, Map.empty)) =
      map_spmf fst (exec_gpv (ccm_ro_oracle t V b) \<A> ({}, Map.empty, Map.empty, False))"
proof -
  let ?X = "\<lambda>(s1 :: byte list set \<times> (block \<rightharpoonup> block))
      (s2 :: byte list set \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool).
         fst s1 = fst s2 \<and> snd s1 = fst (snd s2)"
  show ?thesis
  proof (rule run_gpv_oracle_bisim[where X = ?X])
    fix s1 s2 and x :: "byte list \<times> byte list \<times> byte list \<times> byte list"
    assume "?X s1 s2"
    then obtain U \<sigma> Y f where s1: "s1 = (U, \<sigma>)" and s2: "s2 = (U, \<sigma>, Y, f)"
      by (cases s1; cases s2) auto
    obtain n a m0 m1 where x: "x = (n, a, m0, m1)"
      by (cases x) auto
    show "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> ?X s1' s2')
        (aead_rf_oracle (ccm_encrypt_gpv t) V b s1 x) (ccm_ro_oracle t V b s2 x)"
      by (simp add: s1 s2 x aead_rf_oracle_def ccm_ro_oracle_def
          exec_ro_ccm_encrypt[where Y = Y and b = f] spmf_rel_map split_def)
          (auto intro!: rel_spmf_reflI)
  qed simp
qed

text \<open>Until a collision the two oracles agree.\<close>

definition ccm_rel :: "byte list set \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow>
    byte list set \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow> bool" where
  "ccm_rel s1 s2 \<longleftrightarrow> (case (s1, s2) of ((U1, \<sigma>, Y1, f1), (U2, Y2, f2)) \<Rightarrow> U1 = U2 \<and> Y1 = Y2 \<and> f1 = f2
      \<and> tree_rel \<sigma> Y2)"

lemma ccm_ro_tree_step:
  assumes "ccm_rel s1 s2"
  shows "rel_spmf (\<lambda>(a, s1') (a', s2').
     snd (snd (snd s1')) = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = a' \<and> ccm_rel s1' s2'))
      (ccm_ro_oracle t V b s1 x) (ccm_tree_oracle t V b s2 x)"
proof -
  obtain U \<sigma> Y f where s1: "s1 = (U, \<sigma>, Y, f)" and s2: "s2 = (U, Y, f)" and rel: "tree_rel \<sigma> Y"
    using assms by (cases s1; cases s2) (auto simp: ccm_rel_def)
  obtain n a m0 m1 where x: "x = (n, a, m0, m1)"
    by (cases x) auto
  show ?thesis
    unfolding s1 s2 x ccm_ro_oracle_def ccm_tree_oracle_def prod.case
    using rel by
        (auto simp: spmf_rel_map ccm_rel_def intro!: rel_spmf_mono[OF ro_tree_walks[OF rel]])
qed

lemma lossless_ccm_ro_oracle: "lossless_spmf (ccm_ro_oracle t V b s x)"
  by (cases s; cases x) (simp add: ccm_ro_oracle_def split_def)

lemma lossless_ccm_tree_oracle: "lossless_spmf (ccm_tree_oracle t V b s x)"
  by (cases s; cases x) (simp add: ccm_tree_oracle_def split_def)

lemma ccm_ro_tree_coupling:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf
      (\<lambda>(a, s1) (a', s2). snd (snd (snd s1)) = snd (snd s2) \<and> (\<not> snd (snd s2) \<longrightarrow> a = a'))
      (exec_gpv (ccm_ro_oracle t V b) \<A> ({}, Map.empty, Map.empty, False))
      (exec_gpv (ccm_tree_oracle t V b) \<A> ({}, Map.empty, False))"
proof (rule exec_gpv_oracle_bisim_bad_full[where X = ccm_rel and ?bad1.0 = "\<lambda>s. snd (snd (snd s))"
    and ?bad2.0 = "\<lambda>s. snd (snd s)"])
  show "ccm_rel ({}, Map.empty, Map.empty, False) ({}, Map.empty, False)"
    by (simp add: ccm_rel_def node_rel_def tree_closed_def)
  show "callee_invariant (ccm_ro_oracle t V b) (\<lambda>s. snd (snd (snd s)))"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (ccm_ro_oracle t V b s x)" and "snd (snd (snd s))"
    then show "snd (snd (snd s'))"
      by (cases s; cases x) (auto simp: ccm_ro_oracle_def split: if_splits dest: ro_walks_flag)
  qed simp
  show "callee_invariant (ccm_tree_oracle t V b) (\<lambda>s. snd (snd s))"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (ccm_tree_oracle t V b s x)" and "snd (snd s)"
    then show "snd (snd s')"
      by (cases s; cases x) (auto simp: ccm_tree_oracle_def split: if_splits dest: tree_walks_flag)
  qed simp
  fix s1 s2 x
  assume "ccm_rel s1 s2"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2').
     snd (snd (snd s1')) = snd (snd s2') \<and> (\<not> snd (snd s2') \<longrightarrow> a = b \<and> ccm_rel s1' s2'))
      (ccm_ro_oracle t V b s1 x) (ccm_tree_oracle t V b s2 x)"
    by (rule ccm_ro_tree_step)
qed (simp_all add: assms lossless_ccm_ro_oracle lossless_ccm_tree_oracle)


subsubsection \<open>Paths of CCM Queries\<close>

text \<open>A \<^latex>\<open>\texttt{CCM}\<close> query walks its formatted MAC input and one-block paths for its counter
  blocks. All these paths come from a prefix-free set of bounded length. The predicate
  @{text ccm_W} selects the paths of this set, as @{text V} selects the admissible messages in
  \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>. It is not the predicate @{text W} of the games.\<close>

definition ccm_W :: "nat \<Rightarrow> nat \<Rightarrow> block list \<Rightarrow> bool" where
  "ccm_W t len x \<longleftrightarrow> (\<exists>N A P. ccm_admissible t len N A P \<and> x = blocks_of (ccm_format t N A P)) \<or>
      (\<exists>N i. 0 < len \<and> length N \<in> {7..13} \<and> i < 256 ^ (15 - length N) \<and> x = [ccm_counter N i])"

lemma ccm_index_bound:
  assumes "ccm_valid t N A P" and "i \<le> (length P + 15) div 16"
  shows "i < 256 ^ (15 - length N)"
proof -
  have "length P < 256 ^ (15 - length N)"
    using assms(1) by (simp add: ccm_valid_def power_mult)
  moreover have "(length P + 15) div 16 \<le> length P \<or> length P = 0"
    by linarith
  ultimately show ?thesis
    using assms(2) by auto
qed

lemma length_ccm_ctrs [simp]: "length (ccm_ctrs N p) = (p + 15) div 16"
  by (simp add: ccm_ctrs_def)

lemma length_blocks_ccm_format:
  assumes "length N \<le> 15"
  shows "length (blocks_of (ccm_format t N A P)) = length (ccm_format t N A P) div 16"
proof -
  have "16 * length (blocks_of (ccm_format t N A P)) = length (ccm_format t N A P)"
    using assms by (intro length_blocks_of length_ccm_format_dvd)
  then show ?thesis
    by linarith
qed

lemma ccm_paths_cost:
  assumes "ccm_admissible t len N A P"
  shows "sum_list (map length (ccm_paths t N A P)) \<le> len"
proof -
  have "length N \<le> 15"
    using assms by (auto simp: ccm_admissible_def ccm_valid_def)
  then show ?thesis
    using assms by (simp add: ccm_paths_def length_blocks_ccm_format ccm_admissible_def
        ccm_cost_def sum_list_triv o_def)
qed

text \<open>For a nonce of at most 15 bytes, the oracle version of encryption makes at most
  @{const ccm_cost} queries. Decryption of a ciphertext takes at most as many queries as the
  encryption of the payload that the ciphertext implies. Therefore the reductions of the theorems
  make at most @{text "q \<cdot> len"} and @{text "(q + 1) \<cdot> len"} queries.\<close>

lemma length_ccm_format_mono:
  assumes "length N \<le> 15" and "length P \<le> length P'"
  shows "length (ccm_format t N A P) \<le> length (ccm_format t N A P')"
proof -
  have z: "length (zero_pad P) \<le> length (zero_pad P')"
  proof -
    obtain a where a: "length (zero_pad P) = 16 * a"
      using dvd_length_zero_pad[of P] by auto
    obtain b where b: "length (zero_pad P') = 16 * b"
      using dvd_length_zero_pad[of P'] by auto
    have "(16 - length P mod 16) mod 16 < 16"
      by simp
    then have "16 * a \<le> length P + 15"
      using a unfolding length_zero_pad by simp
    moreover have "length P' \<le> 16 * b"
      using b unfolding length_zero_pad by simp
    ultimately have "a \<le> b"
      using assms(2) by simp
    then show ?thesis
      by (simp add: a b)
  qed
  show ?thesis
    using z by (simp add: ccm_format_def length_ccm_b0[OF assms(1)])
qed

lemma ccm_encrypt_gpv_bounded:
  assumes "length N \<le> 15"
  shows "interaction_any_bounded_by (ccm_encrypt_gpv t N A P) (enat (ccm_cost t N A P))"
proof -
  let ?L = "map (ccm_counter N) [1..<(length P + 15) div 16 + 1]"
  have b: "interaction_any_bounded_by (ccm_encrypt_gpv t N A P)
      (enat (length (blocks_of (ccm_format t N A P)) + (length ?L + Suc 0)))"
    unfolding ccm_encrypt_gpv_def
    by (rule any_bounded_bind[OF cbc_mac_gpv_bounded], rule any_bounded_bind[OF query_all_bounded],
        rule any_bounded_Pause_bind, simp)
  show ?thesis
    by (rule any_bounded_mono[OF b]) (simp add: ccm_cost_def length_blocks_ccm_format[OF assms])
qed

lemma ccm_decrypt_gpv_bounded:
  "interaction_any_bounded_by (ccm_decrypt_gpv t N A C) (enat (ccm_cost t N A (drop t C)))"
proof (cases "length C < t \<or> \<not> ccm_valid t N A (drop t C)")
  case True
  then show ?thesis
    by (simp add: ccm_decrypt_gpv_def)
next
  case False
  then have nN: "length N \<le> 15"
    by (auto simp: ccm_valid_def)
  have fm: "length (blocks_of (ccm_format t N A P))
      \<le> length (blocks_of (ccm_format t N A (drop t C)))"
    if "length P \<le> length (drop t C)" for P
    using length_ccm_format_mono[OF nN that] unfolding length_blocks_ccm_format[OF nN]
    by (rule div_le_mono)
  let ?L = "map (ccm_counter N) [1..<(length C - t + 15) div 16 + 1]"
  have b: "interaction_any_bounded_by (ccm_decrypt_gpv t N A C)
      (enat (length ?L + Suc (length (blocks_of (ccm_format t N A (drop t C))))))"
    unfolding ccm_decrypt_gpv_def Let_def if_not_P[OF False]
    by (intro any_bounded_bind[OF query_all_bounded] any_bounded_Pause_bind any_bounded_bind_Done
        any_bounded_mono[OF cbc_mac_gpv_bounded]) (auto intro: fm)
  show ?thesis
    by (rule any_bounded_mono[OF b]) (simp add: ccm_cost_def length_blocks_ccm_format[OF nN])
qed

lemma ccm_encrypt_gpv_lossless: "lossless_gpv \<I>_full (ccm_encrypt_gpv t N A P)"
  unfolding ccm_encrypt_gpv_def
  by (auto intro!: lossless_bind_gpvI cbc_mac_gpv_lossless query_all_lossless)

lemma ccm_decrypt_gpv_lossless: "lossless_gpv \<I>_full (ccm_decrypt_gpv t N A C)"
  unfolding ccm_decrypt_gpv_def Let_def
  by (auto intro!: lossless_bind_gpvI cbc_mac_gpv_lossless query_all_lossless)

lemma ccm_cpa_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
  shows "interaction_any_bounded_by
    (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>) (enat (q * len))"
  by (rule aead_cpa_reduction_bounded[OF assms])
    (rule any_bounded_mono[OF ccm_encrypt_gpv_bounded]; auto simp: ccm_admissible_def ccm_valid_def)

lemma ccm_ctxt_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
  shows "interaction_any_bounded_by (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
    (ccm_admissible t len) (ccm_forgery_ok t len) \<A>) (enat ((q + 1) * len))"
proof (rule aead_ctxt_reduction_bounded[OF assms])
  show "interaction_any_bounded_by (ccm_encrypt_gpv t n a m) (enat len)"
    if "ccm_admissible t len n a m" for n a m
    using that by (intro any_bounded_mono[OF ccm_encrypt_gpv_bounded])
      (auto simp: ccm_admissible_def ccm_valid_def)
  show "interaction_any_bounded_by (ccm_decrypt_gpv t n a c) (enat len)"
    if "ccm_forgery_ok t len n a c" for n a c
    using that by (intro any_bounded_mono[OF ccm_decrypt_gpv_bounded])
      (auto simp: ccm_forgery_ok_def)
qed

lemma ccm_cpa_reduction_lossless:
  "lossless_gpv \<I>_full \<A> \<Longrightarrow>
    lossless_gpv \<I>_full (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)"
  by (rule aead_cpa_reduction_lossless[OF _ ccm_encrypt_gpv_lossless])

lemma ccm_ctxt_reduction_lossless:
  "lossless_gpv \<I>_full \<A> \<Longrightarrow> lossless_gpv \<I>_full (aead_ctxt_reduction (ccm_encrypt_gpv t)
    (ccm_decrypt_gpv t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>)"
  by (rule aead_ctxt_reduction_lossless[OF _ ccm_encrypt_gpv_lossless ccm_decrypt_gpv_lossless])

text \<open>The next lemmas show that every path of an admissible query satisfies @{text ccm_W}.
  They also show that the paths that satisfy @{text ccm_W} are nonempty, have at most
  @{text len} blocks and are prefix-free.\<close>

lemma ccm_paths_ctr:
  assumes "x \<in> set (ccm_paths t N A P)" and "x \<noteq> blocks_of (ccm_format t N A P)"
  obtains i where "i \<le> (length P + 15) div 16" and "x = [ccm_counter N i]"
proof -
  obtain c where c: "c \<in> set (ccm_ctrs N (length P)) \<or> c = ccm_counter N 0" and xc: "x = [c]"
    using assms by (auto simp: ccm_paths_def)
  from c obtain i where "i \<le> (length P + 15) div 16" and "c = ccm_counter N i"
  proof
    assume "c \<in> set (ccm_ctrs N (length P))"
    then obtain i where i: "i \<in> set [1..<(length P + 15) div 16 + 1]" and ci: "c = ccm_counter N i"
      by (auto simp: ccm_ctrs_def)
    from i have "i \<le> (length P + 15) div 16"
      by (simp only: set_upt atLeastLessThan_iff) linarith
    then show ?thesis
      using ci by (rule that)
  qed (use that in blast)
  then show ?thesis
    using that xc by blast
qed

lemma ccm_paths_W:
  assumes adm: "ccm_admissible t len N A P"
  shows "\<forall>x \<in> set (ccm_paths t N A P). ccm_W t len x"
proof
  fix x
  assume x: "x \<in> set (ccm_paths t N A P)"
  have v: "ccm_valid t N A P" and len: "0 < len"
    using adm by (auto simp: ccm_admissible_def ccm_cost_def)
  have N: "length N \<in> {7..13}"
    using v by (simp add: ccm_valid_def)
  show "ccm_W t len x"
  proof (cases "x = blocks_of (ccm_format t N A P)")
    case True
    then show ?thesis
      using adm unfolding ccm_W_def by blast
  next
    case False
    obtain i where i: "i \<le> (length P + 15) div 16" and xi: "x = [ccm_counter N i]"
      using x False by (rule ccm_paths_ctr)
    show ?thesis
      unfolding ccm_W_def using len N ccm_index_bound[OF v i] xi by blast
  qed
qed

lemma ccm_W_len:
  assumes "ccm_W t len x"
  shows "x \<noteq> [] \<and> length x \<le> len"
  using assms unfolding ccm_W_def
proof (elim disjE exE conjE)
  fix N A P
  assume adm: "ccm_admissible t len N A P" and x: "x = blocks_of (ccm_format t N A P)"
  have N: "length N \<le> 15"
    using adm by (auto simp: ccm_admissible_def ccm_valid_def)
  show ?thesis
    using adm N by (simp add: x blocks_ccm_format length_blocks_ccm_format[OF N, symmetric]
        ccm_admissible_def ccm_cost_def)
qed simp

lemma ccm_W_prefix_free:
  assumes x: "ccm_W t len x" and y: "ccm_W t len y" and pre: "prefix x y"
  shows "x = y"
proof -
  have hd_fmt: "\<exists>r. x = of_bytes (ccm_b0 t N A P) # r" if "x = blocks_of (ccm_format t N A P)"
      "ccm_valid t N A P" for x N A P
    using that by (simp add: blocks_ccm_format ccm_valid_def)
  show ?thesis
    using x y unfolding ccm_W_def
  proof (elim disjE exE conjE)
    fix N A P N' A' P'
    assume "ccm_admissible t len N A P" "x = blocks_of (ccm_format t N A P)"
        "ccm_admissible t len N' A' P'" "y = blocks_of (ccm_format t N' A' P')"
    then show ?thesis
      using ccm_blocks_prefix[of t N A P N' A' P'] pre by (simp add: ccm_admissible_def)
  next
    fix N A P N' i
    assume adm: "ccm_admissible t len N A P" and xf: "x = blocks_of (ccm_format t N A P)" and N':
        "length N' \<in> {7..13}" and yc: "y = [ccm_counter N' i]"
    have v: "ccm_valid t N A P"
      using adm by (simp add: ccm_admissible_def)
    obtain r where r: "x = of_bytes (ccm_b0 t N A P) # r"
      using hd_fmt[OF xf v] by blast
    have "of_bytes (ccm_b0 t N A P) = ccm_counter N' i"
      using pre r yc by (simp add: prefix_Cons)
    then show ?thesis
      using ccm_counter_ne_b0[OF v N', of i] by simp
  next
    fix N i N' A' P'
    assume N: "length N \<in> {7..13}" and xc: "x = [ccm_counter N i]" and adm:
        "ccm_admissible t len N' A' P'" and yf: "y = blocks_of (ccm_format t N' A' P')"
    have v: "ccm_valid t N' A' P'"
      using adm by (simp add: ccm_admissible_def)
    obtain r where r: "y = of_bytes (ccm_b0 t N' A' P') # r"
      using hd_fmt[OF yf v] by blast
    have "ccm_counter N i = of_bytes (ccm_b0 t N' A' P')"
      using pre r xc by (simp add: prefix_Cons)
    then show ?thesis
      using ccm_counter_ne_b0[OF v N, of i] by simp
  next
    fix N i N' i'
    assume "x = [ccm_counter N i]" "y = [ccm_counter N' i']"
    then show ?thesis
      using pre by (simp add: prefix_Cons)
  qed
qed


subsubsection \<open>Invariant of the Tree World\<close>

text \<open>Every node of the table lies on a path of an earlier query. Each query adds at most
  @{text len} nodes.\<close>

definition ccm_tree_inv :: "nat \<Rightarrow> nat \<Rightarrow> byte list set \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow> bool" where
  "ccm_tree_inv t len s \<longleftrightarrow> (case s of (U, Y, f) \<Rightarrow> finite U \<and> tree_closed Y \<and> finite (dom Y) \<and> card
      (dom Y) \<le> len * card U \<and> (\<forall>Q \<in> dom Y. \<exists>N A P. N \<in> U \<and> ccm_admissible t len N A P \<and> Q \<in>
      path_nodes (ccm_paths t N A P)) \<and> (f \<longrightarrow> tree_coll Y))"

lemma ccm_tree_inv_step:
  assumes inv: "ccm_tree_inv t len (U, Y, f)" and n: "n \<notin> U" and adm: "ccm_admissible t len n a P"
    and w: "(vs, Y', f') \<in> set_spmf (tree_walks (ccm_paths t n a P) Y f)"
  shows "ccm_tree_inv t len (insert n U, Y', f')"
proof -
  have finU: "finite U" and closed: "tree_closed Y" and fin: "finite (dom Y)" and card:
      "card (dom Y) \<le> len * card U"
    and nodes: "\<forall>Q \<in> dom Y. \<exists>N A P. N \<in> U \<and> ccm_admissible t len N A P \<and> Q \<in> path_nodes
        (ccm_paths t N A P)"
    and coll: "f \<longrightarrow> tree_coll Y"
    using inv by (simp_all add: ccm_tree_inv_def)
  note W = tree_walks_nodes[OF w closed]
  note PN = finite_card_path_nodes[of "ccm_paths t n a P"]
  have fin': "finite (dom Y')"
    using W fin PN by (meson finite_UnI finite_subset)
  have "card (dom Y') \<le> card (dom Y \<union> path_nodes (ccm_paths t n a P))"
    using W fin PN by (intro card_mono) auto
  also have "\<dots> \<le> card (dom Y) + card (path_nodes (ccm_paths t n a P))"
    by (rule card_Un_le)
  also have "\<dots> \<le> len * card U + len"
    using card PN ccm_paths_cost[OF adm] by linarith
  also have "\<dots> = len * card (insert n U)"
    using finU n by simp
  finally have card': "card (dom Y') \<le> len * card (insert n U)" .
  have nodes':
      "\<exists>N A P. N \<in> insert n U \<and> ccm_admissible t len N A P \<and> Q \<in> path_nodes (ccm_paths t N A P)"
      if "Q \<in> dom Y'" for Q
  proof -
    have "Q \<in> dom Y \<or> Q \<in> path_nodes (ccm_paths t n a P)"
      using W that by blast
    then show ?thesis
      using nodes adm by blast
  qed
  show ?thesis
    using finU W fin' card' nodes' coll by (simp add: ccm_tree_inv_def)
qed

lemma ccm_tree_inv_oracle:
    "callee_invariant (ccm_tree_oracle t (ccm_admissible t len) b) (ccm_tree_inv t len)"
proof unfold_locales
  fix s x y s'
  assume "(y, s') \<in> set_spmf (ccm_tree_oracle t (ccm_admissible t len) b s x)"
    and "ccm_tree_inv t len s"
  then show "ccm_tree_inv t len s'"
    by (cases s; cases x)
      (auto simp: ccm_tree_oracle_def split: if_splits intro: ccm_tree_inv_step)
qed simp


subsubsection \<open>Collision Probability\<close>

text \<open>The lemma @{text coll_bound_shift} of \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close> bounds the
  collision probability. A shift of the inner nodes does not change the tree world of
  \<^latex>\<open>\texttt{CCM}\<close>.\<close>

lemma ccm_tree_oracle_shift:
  "rel_spmf (\<lambda>(a, s1) (a', s2).
     a = a' \<and> fst s1 = fst s2 \<and> fst (snd s2) = tree_shift (ccm_W t len) d (fst (snd s1)))
    (exec_gpv (ccm_tree_oracle t (ccm_admissible t len) b) \<A> ({}, Map.empty, False))
        (exec_gpv (ccm_tree_oracle t (ccm_admissible t len) b) \<A> ({}, Map.empty, False))"
  by (rule exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. fst s1 = fst s2 \<and>
        fst (snd s2) = tree_shift (ccm_W t len) d (fst (snd s1))"])
    (simp add: node_shift_def,
      auto simp: split_paired_all ccm_tree_oracle_def spmf_rel_map
        intro!: rel_spmf_mono[OF tree_walks_shift[OF ccm_paths_W]])

lemma card_insert_le_Suc: "card (insert x A) \<le> Suc (card A)"
  by (cases "finite A") (simp_all add: card_insert_if)

lemma ccm_coll_bound:
  assumes bound: "interaction_any_bounded_by \<A> q"
  shows "spmf (map_spmf (\<lambda>x. tree_coll (fst (snd (snd x))))
      (exec_gpv (ccm_tree_oracle t (ccm_admissible t len) b) \<A> ({}, Map.empty, False))) True \<le>
      (real q * real len) ^ 2 / 2 ^ 129"
proof -
  let ?G = "exec_gpv (ccm_tree_oracle t (ccm_admissible t len) b) \<A> ({}, Map.empty, False)"
  let ?W = "ccm_W t len"
  have shift: "map_spmf (\<lambda>x. tree_coll (tree_shift ?W d (fst (snd (snd x))))) ?G = map_spmf
      (\<lambda>x. tree_coll (fst (snd (snd x)))) ?G" for d
    unfolding spmf_rel_eq[symmetric] spmf_rel_map by
        (rule rel_spmf_mono[OF ccm_tree_oracle_shift[of t len d b \<A>]]) auto
  have cnt: "card (fst s') \<le> Suc (card (fst s))" if
      "(y, s') \<in> set_spmf (ccm_tree_oracle t (ccm_admissible t len) b s x)" for s x y s'
    using that by (cases s; cases x)
        (auto simp: ccm_tree_oracle_def card_insert_le_Suc split: if_splits)
  have reach: "tree_closed (fst (snd (snd x))) \<and> finite (dom (fst (snd (snd x)))) \<and> card
      (dom (fst (snd (snd x)))) \<le>
      q * len \<and> (\<forall>Q \<in> dom (fst (snd (snd x))). Q \<noteq> [] \<and> (\<exists>y. ?W y \<and> prefix Q y))" if x:
      "x \<in> set_spmf ?G" for x
  proof -
    obtain a U Y f where xs: "x = (a, U, Y, f)"
      by (cases x) auto
    have I: "ccm_tree_inv t len (U, Y, f)"
      using callee_invariant_on.exec_gpv_invariant[OF ccm_tree_inv_oracle x[unfolded xs]]
      by (simp add: ccm_tree_inv_def tree_closed_def)
    have "card (fst (U, Y, f)) \<le>
        q + card (fst ({} :: byte list set, Map.empty :: block list \<rightharpoonup> block, False))"
      by (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF bound x[unfolded xs]])
          (auto intro: cnt)
    then have U: "card U \<le> q"
      by simp
    have "card (dom Y) \<le> len * card U"
      using I by (simp add: ccm_tree_inv_def)
    also have "\<dots> \<le> q * len"
      using U by simp
    finally have c: "card (dom Y) \<le> q * len" .
    have nodes: "\<forall>Q \<in> dom Y. \<exists>N A P. N \<in> U \<and> ccm_admissible t len N A P \<and> Q \<in> path_nodes
        (ccm_paths t N A P)"
      using I by (simp add: ccm_tree_inv_def)
    have "Q \<noteq> [] \<and> (\<exists>y. ?W y \<and> prefix Q y)" if Q: "Q \<in> dom Y" for Q
    proof -
      obtain N A P where adm: "ccm_admissible t len N A P" and QP:
          "Q \<in> path_nodes (ccm_paths t N A P)"
        using nodes Q by blast
      then show ?thesis
        using ccm_paths_W[OF adm] by (auto simp: path_nodes_def)
    qed
    then show ?thesis
      using I c by (simp add: xs ccm_tree_inv_def)
  qed
  have "spmf (map_spmf (\<lambda>x. tree_coll (fst (snd (snd x)))) ?G) True \<le> real (q * len) ^ 2 / 2 ^ 129"
    by (rule coll_bound_shift[OF shift reach]) (use ccm_W_len ccm_W_prefix_free in blast)+
  then show ?thesis
    by simp
qed

text \<open>The flag of the tree world implies a collision. Therefore it is set with probability at
  most @{text "(q \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"}.\<close>

lemma ccm_flag_bound:
  assumes bound: "interaction_any_bounded_by \<A> q"
  shows "spmf (map_spmf (\<lambda>x. snd (snd (snd x)))
      (exec_gpv (ccm_tree_oracle t (ccm_admissible t len) b) \<A> ({}, Map.empty, False))) True \<le>
      (real q * real len) ^ 2 / 2 ^ 129"
proof -
  let ?G = "exec_gpv (ccm_tree_oracle t (ccm_admissible t len) b) \<A> ({}, Map.empty, False)"
  have flag: "snd (snd (snd x)) \<longrightarrow> tree_coll (fst (snd (snd x)))" if x: "x \<in> set_spmf ?G" for x
  proof -
    obtain a U Y f where xs: "x = (a, U, Y, f)"
      by (cases x) auto
    have "ccm_tree_inv t len (U, Y, f)"
      using callee_invariant_on.exec_gpv_invariant[OF ccm_tree_inv_oracle x[unfolded xs]]
      by (simp add: ccm_tree_inv_def tree_closed_def)
    then show ?thesis
      by (simp add: xs ccm_tree_inv_def)
  qed
  have "spmf (map_spmf (\<lambda>x. snd (snd (snd x))) ?G) True =
      measure (measure_spmf ?G) {x. snd (snd (snd x))}"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "\<dots> \<le> measure (measure_spmf ?G) {x. tree_coll (fst (snd (snd x)))}"
  by (rule measure_spmf_mono_support) (use flag in auto)
  also have "\<dots> = spmf (map_spmf (\<lambda>x. tree_coll (fst (snd (snd x)))) ?G) True"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "\<dots> \<le> (real q * real len) ^ 2 / 2 ^ 129"
    by (rule ccm_coll_bound[OF bound])
  finally show ?thesis .
qed


subsubsection \<open>Tree World does not depend on the Bit\<close>

text \<open>The tree world answers every admissible query that has a fresh nonce with the distribution
  @{text ccm_ct}, for both values of the hidden bit. Therefore the bit has no effect on the
  answers (lemma @{text ccm_tree_indep}). The reason is that the counter blocks of a fresh nonce
  are fresh nodes. The formatted inputs start with a block that is no counter block, and counter
  blocks of different nonces differ.\<close>

lemma ccm_ctr_not_prefix_fmt:
  assumes v: "ccm_valid t N A P" and n: "length n \<in> {7..13}"
  shows "\<not> prefix [ccm_counter n i] (blocks_of (ccm_format t N A P))"
proof
  assume pre: "prefix [ccm_counter n i] (blocks_of (ccm_format t N A P))"
  have "\<exists>r. blocks_of (ccm_format t N A P) = of_bytes (ccm_b0 t N A P) # r"
    using v by (simp add: blocks_ccm_format ccm_valid_def)
  then show False
    using pre ccm_counter_ne_b0[OF v n, of i] by (auto simp: prefix_Cons)
qed

lemma ccm_ctr_prefix_path:
  assumes x: "x \<in> set (ccm_paths t N A P)" and v: "ccm_valid t N A P" and pre:
      "prefix [ccm_counter n i] x"
    and n: "length n \<in> {7..13}" and i: "i < 256 ^ (15 - length n)"
  shows "n = N"
proof (cases "x = blocks_of (ccm_format t N A P)")
  case True
  then show ?thesis
    using ccm_ctr_not_prefix_fmt[OF v n, of i] pre by simp
next
  case False
  obtain j where j: "j \<le> (length P + 15) div 16" and xj: "x = [ccm_counter N j]"
    using x False by (rule ccm_paths_ctr)
  have eq: "ccm_counter n i = ccm_counter N j"
    using pre xj by (simp add: prefix_Cons)
  have N: "length N \<in> {7..13}"
    using v by (simp add: ccm_valid_def)
  show ?thesis
    using ccm_counter_inj[OF n N i ccm_index_bound[OF v j] eq] by simp
qed

lemma ccm_ctr_fresh:
  assumes nodes: "\<forall>Q \<in> dom Y. \<exists>N A P. N \<in> U \<and> ccm_admissible t len N A P \<and> Q \<in> path_nodes
      (ccm_paths t N A P)"
    and n: "n \<notin> U" and v: "ccm_valid t n a P" and Y1:
        "dom Y1 \<subseteq> dom Y \<union> path_nodes [blocks_of (ccm_format t n a P)]"
    and i: "i < 256 ^ (15 - length n)"
  shows "[ccm_counter n i] \<notin> dom Y1"
proof
  assume c: "[ccm_counter n i] \<in> dom Y1"
  have nl: "length n \<in> {7..13}"
    using v by (simp add: ccm_valid_def)
  show False
  proof (cases "[ccm_counter n i] \<in> dom Y")
    case True
    then obtain N A' P' where NU: "N \<in> U" and adm: "ccm_admissible t len N A' P'" and Q:
        "[ccm_counter n i] \<in> path_nodes (ccm_paths t N A' P')"
      using nodes by blast
    then obtain x where x: "x \<in> set (ccm_paths t N A' P')" and pre: "prefix [ccm_counter n i] x"
      by (auto simp: path_nodes_def)
    have "n = N"
      using ccm_ctr_prefix_path[OF x _ pre nl i] adm by (simp add: ccm_admissible_def)
    then show False
      using NU n by simp
  next
    case False
    then have "prefix [ccm_counter n i] (blocks_of (ccm_format t n a P))"
      using c Y1 by (auto simp: path_nodes_def)
    then show False
      using ccm_ctr_not_prefix_fmt[OF v nl] by blast
  qed
qed

lemma distinct_ccm_counters:
  assumes v: "ccm_valid t n a P"
  shows "distinct (ccm_ctrs n (length P) @ [ccm_counter n 0])"
proof -
  let ?is = "[1..<(length P + 15) div 16 + 1] @ [0]"
  have nl: "length n \<in> {7..13}"
    using v by (simp add: ccm_valid_def)
  have b: "i < 256 ^ (15 - length n)" if "i \<in> set ?is" for i
    using that by (intro ccm_index_bound[OF v]) auto
  have "inj_on (ccm_counter n) (set ?is)"
    by (rule inj_onI) (use ccm_counter_inj[OF nl nl b b] in blast)
  moreover have "distinct ?is"
    by simp
  ultimately have "distinct (map (ccm_counter n) ?is)"
    by (simp only: distinct_map)
  then show ?thesis
    by (simp add: ccm_ctrs_def)
qed

lemma ccm_tree_walks_split:
  "map_spmf (\<lambda>(vs, Y', f'). ccm_out t P vs) (tree_walks (ccm_paths t n a P) Y f) =
    bind_spmf (tree_walk [] (blocks_of (ccm_format t n a P)) Y f) (\<lambda>(Y1, f1).
       map_spmf (\<lambda>vs. ccm_out t P (chain_val Y1 (blocks_of (ccm_format t n a P)) # vs))
         (map_spmf fst
         (tree_walks (map (\<lambda>c. [c]) (ccm_ctrs n (length P) @ [ccm_counter n 0])) Y1 f1)))"
  unfolding ccm_paths_def tree_walks.simps(2) map_bind_spmf by
      (simp only: o_def split_def spmf.map_comp fst_conv)

text \<open>Therefore the ciphertext of an admissible query with a fresh nonce has the distribution
  @{text ccm_ct}.\<close>

lemma ccm_tree_out:
  assumes inv: "ccm_tree_inv t len (U, Y, f)" and n: "n \<notin> U" and adm: "ccm_admissible t len n a P"
  shows "map_spmf (\<lambda>(vs, Y', f'). ccm_out t P vs) (tree_walks (ccm_paths t n a P) Y f) = ccm_ct t
      (length P)"
proof -
  let ?x = "blocks_of (ccm_format t n a P)"
  let ?cs = "ccm_ctrs n (length P) @ [ccm_counter n 0]"
  have v: "ccm_valid t n a P"
    using adm by (simp add: ccm_admissible_def)
  have t16: "t \<le> 16"
    using v by (auto simp: ccm_valid_def)
  have closed: "tree_closed Y"
    and nodes: "\<forall>Q \<in> dom Y. \<exists>N A P. N \<in> U \<and> ccm_admissible t len N A P \<and> Q \<in> path_nodes
        (ccm_paths t N A P)"
    using inv by (simp_all add: ccm_tree_inv_def)
  have uni: "map_spmf fst (tree_walks (map (\<lambda>c. [c]) ?cs) Y1 f1) =
      uniform_blocks (Suc ((length P + 15) div 16))"
    if w: "(Y1, f1) \<in> set_spmf (tree_walk [] ?x Y f)" for Y1 f1
  proof -
    have Y1: "dom Y1 \<subseteq> dom Y \<union> path_nodes [?x]"
      using tree_walk_nodes[OF w closed] by blast
    have "\<forall>c \<in> set ?cs. [c] \<notin> dom Y1"
    proof
      fix c
      assume "c \<in> set ?cs"
      then obtain i where i: "i \<in> set ([1..<(length P + 15) div 16 + 1] @ [0])" and c:
          "c = ccm_counter n i"
        by (auto simp: ccm_ctrs_def)
      from i have "i \<le> (length P + 15) div 16"
        by auto
      then have "i < 256 ^ (15 - length n)"
        by (rule ccm_index_bound[OF v])
      then show "[c] \<notin> dom Y1"
        unfolding c by (rule ccm_ctr_fresh[OF nodes n v Y1])
    qed
    then show ?thesis
      using tree_walks_fresh[OF distinct_ccm_counters[OF v]] by simp
  qed
  have "map_spmf (\<lambda>(vs, Y', f'). ccm_out t P vs) (tree_walks (ccm_paths t n a P) Y f) =
      bind_spmf (tree_walk [] ?x Y f) (\<lambda>(Y1, f1).
         map_spmf (\<lambda>vs. ccm_out t P (chain_val Y1 ?x # vs))
           (map_spmf fst (tree_walks (map (\<lambda>c. [c]) ?cs) Y1 f1)))"
    by (rule ccm_tree_walks_split)
  also have "\<dots> = bind_spmf (tree_walk [] ?x Y f) (\<lambda>_. ccm_ct t (length P))"
  proof (rule bind_spmf_cong)
    fix p
    assume p: "p \<in> set_spmf (tree_walk [] ?x Y f)"
    obtain Y1 f1 where p_def: "p = (Y1, f1)"
      by (cases p)
    show
        "(case p of (Y1, f1) \<Rightarrow> map_spmf (\<lambda>vs. ccm_out t P (chain_val Y1 ?x # vs))
        (map_spmf fst (tree_walks (map (\<lambda>c. [c]) ?cs) Y1 f1))) = ccm_ct t (length P)"
      unfolding p_def prod.case uni[OF p[unfolded p_def]] by (rule ccm_out_uniform[OF t16])
  qed simp
  also have "\<dots> = ccm_ct t (length P)"
    by (simp add: bind_spmf_const lossless_weight_spmfD[OF lossless_node_walk])
  finally show ?thesis .
qed

lemma rel_spmf_map_eq_support:
  assumes eq: "map_spmf f p = map_spmf g q" and P: "\<And>x. x \<in> set_spmf p \<Longrightarrow> P x" and Q:
      "\<And>y. y \<in> set_spmf q \<Longrightarrow> Q y"
  shows "rel_spmf (\<lambda>x y. f x = g y \<and> P x \<and> Q y) p q"
proof -
  have "rel_spmf (=) (map_spmf f p) (map_spmf g q)"
    using eq by (simp add: spmf_rel_eq)
  then have "rel_spmf (\<lambda>x y. f x = g y) p q"
    by (simp only: spmf_rel_map)
  then show ?thesis
    by (rule rel_spmf_mono_strong) (simp add: P Q)
qed

lemma ccm_tree_indep:
  "map_spmf fst
      (exec_gpv (ccm_tree_oracle t (ccm_admissible t len) True) \<A> ({}, Map.empty, False)) =
      map_spmf fst
      (exec_gpv (ccm_tree_oracle t (ccm_admissible t len) False) \<A> ({}, Map.empty, False))"
proof -
  let ?O = "ccm_tree_oracle t (ccm_admissible t len)"
  let ?X = "\<lambda>s1 s2. fst s1 = fst s2 \<and> ccm_tree_inv t len s1 \<and> ccm_tree_inv t len s2"
  show ?thesis
  proof (rule run_gpv_oracle_bisim[where X = ?X])
    show "?X ({}, Map.empty, False) ({}, Map.empty, False)"
      by (simp add: ccm_tree_inv_def tree_closed_def)
    fix s1 s2 and x :: "byte list \<times> byte list \<times> byte list \<times> byte list"
    assume X: "?X s1 s2"
    then obtain U Y1 f1 Y2 f2 where s1: "s1 = (U, Y1, f1)" and s2: "s2 = (U, Y2, f2)"
      and I1: "ccm_tree_inv t len (U, Y1, f1)" and I2: "ccm_tree_inv t len (U, Y2, f2)"
      by (cases s1; cases s2) auto
    obtain n a m0 m1 where x: "x = (n, a, m0, m1)"
      by (cases x)
    show "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> ?X s1' s2') (?O True s1 x) (?O False s2 x)"
    proof (cases "n \<notin> U \<and> length m0 =
        length m1 \<and> ccm_admissible t len n a m0 \<and> ccm_admissible t len n a m1")
      case True
      then have n: "n \<notin> U" and l: "length m0 = length m1" and a0: "ccm_admissible t len n a m0"
          and a1: "ccm_admissible t len n a m1"
        by simp_all
      have eq: "map_spmf (\<lambda>(vs, Y', f'). ccm_out t m0 vs)
          (tree_walks (ccm_paths t n a m0) Y1 f1) = map_spmf (\<lambda>(vs, Y', f'). ccm_out t m1 vs)
          (tree_walks (ccm_paths t n a m1) Y2 f2)"
        unfolding ccm_tree_out[OF I1 n a0] ccm_tree_out[OF I2 n a1] l ..
      have R: "rel_spmf (\<lambda>p1 p2.
         (case p1 of (vs, Y', f') \<Rightarrow> ccm_out t m0 vs) = (case p2 of (vs, Y', f') \<Rightarrow> ccm_out t m1 vs)
           \<and> (case p1 of (vs, Y', f') \<Rightarrow> ccm_tree_inv t len (insert n U, Y', f')) \<and>
           (case p2 of (vs, Y', f') \<Rightarrow> ccm_tree_inv t len (insert n U, Y', f')))
          (tree_walks (ccm_paths t n a m0) Y1 f1) (tree_walks (ccm_paths t n a m1) Y2 f2)"
        by (rule rel_spmf_map_eq_support[OF eq])
            (auto intro: ccm_tree_inv_step[OF I1 n a0] ccm_tree_inv_step[OF I2 n a1])
      show ?thesis
        unfolding s1 s2 x ccm_tree_oracle_def prod.case if_P[OF True] if_True if_False spmf_rel_map
        by (rule rel_spmf_mono[OF R]) auto
    next
      case False
      show ?thesis
        unfolding s1 s2 x ccm_tree_oracle_def prod.case if_not_P[OF False] using I1 I2 by simp
    qed
  qed
qed


subsubsection \<open>CCM is IND-CPA\<close>

text \<open>\<^latex>\<open>\label{sec:ccm-cpa}\<close>The proof of the theorem has four steps. The game with a random
  function is equal to the game that has the tree as ghost state (@{thm [source] ccm_rf_ro}).
  Until a collision, that game agrees with the tree world
  (@{thm [source] ccm_ro_tree_coupling}). In the tree world, the guess is independent of the bit
  (@{thm [source] ccm_tree_indep}). A collision has probability at most
  @{text "(q \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"} (@{thm [source] ccm_flag_bound}).\<close>

theorem ccm_ind_cpa:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aead_ind_cpa_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) \<A>
    \<le> cipher_prf.advantage (aead_cpa_reduction (ccm_encrypt_gpv t) (ccm_admissible t len) \<A>)
      + (q * len)\<^sup>2 / 2 ^ 129"
proof -
  let ?V = "ccm_admissible t len"
  define P_RO where "P_RO = bind_spmf coin_spmf (\<lambda>b.
     map_spmf (\<lambda>x. (fst x = b, snd (snd (snd (snd x)))))
       (exec_gpv (ccm_ro_oracle t ?V b) \<A> ({}, Map.empty, Map.empty, False)))"
  define P_TR where "P_TR = bind_spmf coin_spmf (\<lambda>b.
     map_spmf (\<lambda>x. (fst x = b, snd (snd (snd x))))
       (exec_gpv (ccm_tree_oracle t ?V b) \<A> ({}, Map.empty, False)))"
  have rel: "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y)) P_RO P_TR"
    unfolding P_RO_def P_TR_def
    by (intro rel_spmf_bind_reflI, unfold spmf_rel_map, rule
        rel_spmf_mono[OF ccm_ro_tree_coupling[OF assms(2)]]) auto
  have "aead_rf_game (ccm_encrypt_gpv t) ?V \<A> = bind_spmf coin_spmf (\<lambda>b.
     map_spmf (\<lambda>a. a = b)
       (map_spmf fst (exec_gpv (aead_rf_oracle (ccm_encrypt_gpv t) ?V b) \<A> ({}, Map.empty))))"
    by (simp add: aead_rf_game_def map_spmf_conv_bind_spmf split_def)
  also have "\<dots> = map_spmf fst P_RO"
    by (simp add: ccm_rf_ro P_RO_def map_bind_spmf o_def spmf.map_comp)
  finally have rf:
      "spmf (aead_rf_game (ccm_encrypt_gpv t) ?V \<A>) True = measure (measure_spmf P_RO) {x. fst x}"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  have ll: "lossless_spmf
      (map_spmf fst (exec_gpv (ccm_tree_oracle t ?V True) \<A> ({}, Map.empty, False)))"
    by (auto intro: lossless_exec_gpv[where \<I> = \<I>_full] simp: assms(2) lossless_ccm_tree_oracle)
  have indep: "map_spmf fst (exec_gpv (ccm_tree_oracle t ?V b) \<A> ({}, Map.empty, False)) =
      map_spmf fst (exec_gpv (ccm_tree_oracle t ?V True) \<A> ({}, Map.empty, False))" for b
    by (cases b) (simp_all add: ccm_tree_indep)
  have "measure (measure_spmf P_TR) {x. fst x} = spmf (map_spmf fst P_TR) True"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "map_spmf fst P_TR = bind_spmf coin_spmf (\<lambda>b.
     map_spmf (\<lambda>a. a = b)
       (map_spmf fst (exec_gpv (ccm_tree_oracle t ?V b) \<A> ({}, Map.empty, False))))"
    by (simp add: P_TR_def map_bind_spmf o_def spmf.map_comp)
  also have "\<dots> = bind_spmf coin_spmf (\<lambda>b.
     map_spmf (\<lambda>a. a = b)
       (map_spmf fst (exec_gpv (ccm_tree_oracle t ?V True) \<A> ({}, Map.empty, False))))"
    by (rule bind_spmf_cong[OF refl], rule arg_cong[OF indep])
  finally have tr: "measure (measure_spmf P_TR) {x. fst x} = 1 / 2"
    using coin_game_half[OF ll] by simp
  have "measure (measure_spmf P_TR) {x. snd x} = spmf (map_spmf snd P_TR) True"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "\<dots> \<le> (real q * real len) ^ 2 / 2 ^ 129"
    unfolding P_TR_def map_bind_spmf o_def
  proof (rule spmf_bind_leI)
    fix b
    show "spmf (map_spmf snd (map_spmf (\<lambda>x. (fst x = b, snd (snd (snd x))))
        (exec_gpv (ccm_tree_oracle t ?V b) \<A> ({}, Map.empty, False)))) True \<le>
        (real q * real len) ^ 2 / 2 ^ 129"
      using ccm_flag_bound[OF assms(1), of t len b] by (simp add: spmf.map_comp o_def)
  qed simp
  finally have bad: "measure (measure_spmf P_RO) {x. snd x} \<le> (real q * real len) ^ 2 / 2 ^ 129"
    using fundamental_lemma_bad[OF rel] by simp
  have gap: "\<bar>spmf (aead_rf_game (ccm_encrypt_gpv t) ?V \<A>) True - 1 / 2\<bar> \<le>
      (real q * real len) ^ 2 / 2 ^ 129"
    using fundamental_lemma[OF rel] bad by (simp add: rf tr)
  have "cipher_prf.advantage (aead_cpa_reduction (ccm_encrypt_gpv t) ?V \<A>) =
      \<bar>spmf (aead_ind_cpa_game (\<C>\<C>\<M> t) ?V \<A>) True - spmf (aead_rf_game (ccm_encrypt_gpv t) ?V \<A>)
      True\<bar>"
    by (simp add: cipher_prf.advantage_def aead_cpa_game_0[OF exec_prf_ccm_encrypt] aead_cpa_game_1)
  with gap show ?thesis
    unfolding aead_ind_cpa_advantage_def by linarith
qed


subsubsection \<open>Reduction for INT-CTXT\<close>

text \<open>With the cipher as oracle, the reduction plays the \<^latex>\<open>\texttt{INT-CTXT}\<close> game. With a
  random function, it plays the game below. This game checks the forgery with the same table.\<close>

lemma exec_prf_ccm_decrypt:
  "exec_gpv (cipher_prf.prf_oracle k) (ccm_decrypt_gpv t N A C) () =
      return_spmf (aead_decrypt (\<C>\<C>\<M> t) (cipher k) D N A C, ())"
proof (cases "length C < t")
  case True
  then show ?thesis
    by (simp add: ccm_decrypt_gpv_def ccm_def ccm_decrypt_def)
next
  case tC: False
  show ?thesis
  proof (cases "ccm_valid t N A (drop t C)")
    case True
    have valid: "ccm_valid t N A (xor_bytes (take (length C - t) C) ks)" for ks
      using True by (simp add: ccm_valid_def min_less_iff_disj)
    show ?thesis
      using tC True by (simp add: ccm_decrypt_gpv_def exec_gpv_bind exec_prf_cbc_mac_gpv
          exec_prf_query_all cipher_prf.prf_oracle_def ccm_def ccm_decrypt_def ccm_tag_def
          ccm_keystream_def cbc_mac_mode_def o_def Let_def valid)
  next
    case False
    let ?P = "xor_bytes (take (length C - t) C) (ccm_keystream (cipher k) N (length C - t))"
    have vl: "ccm_valid t N A P \<longleftrightarrow> ccm_valid t N A P'" if "length P = length P'" for P P'
      using that by (simp add: ccm_valid_def)
    have len: "length ?P = length (drop t C)"
      using length_ccm_keystream[where len = "length C - t" and E = "cipher k" and N = N]
      by simp
    then have "\<not> ccm_valid t N A ?P"
      using False vl[OF len] by simp
    then show ?thesis
      using tC False by (simp add: ccm_decrypt_gpv_def ccm_def ccm_decrypt_def Let_def)
  qed
qed

text \<open>The predicate @{const ccm_forgery_ok} of the theorems bounds only the cost of a forgery. The
  proof uses the stronger predicate @{text ccm_valid_forgery}. This predicate also requires valid
  parameters and a ciphertext that is not shorter than the tag. If a forgery fails one of these two
  conditions, then the oracle version of decryption makes no query and returns @{text None}.
  Therefore the reduction is the same for both predicates.\<close>

definition ccm_valid_forgery :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_valid_forgery t len N A C \<longleftrightarrow> t \<le> length C \<and> ccm_admissible t len N A (drop t C)"

lemma ccm_ctxt_reduction_valid_forgery:
  "aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) V (ccm_forgery_ok t len) \<A> =
    aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) V (ccm_valid_forgery t len) \<A>"
proof -
  have eq: "(if ccm_forgery_ok t len n a c \<and> (n, a, c) \<notin> L then
        ccm_decrypt_gpv t n a c \<bind> (\<lambda>r. Done (r \<noteq> None)) else Done False) =
      (if ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L then
        ccm_decrypt_gpv t n a c \<bind> (\<lambda>r. Done (r \<noteq> None)) else Done False)"
    for n a c L
  proof (cases "ccm_valid_forgery t len n a c")
    case True
    then have "ccm_forgery_ok t len n a c"
      by (simp add: ccm_valid_forgery_def ccm_forgery_ok_def ccm_admissible_def)
    with True show ?thesis
      by simp
  next
    case False
    have "ccm_decrypt_gpv t n a c = Done None" if "ccm_forgery_ok t len n a c"
    proof -
      have "length c < t \<or> \<not> ccm_valid t n a (drop t c)"
        using that False
        by (auto simp: ccm_valid_forgery_def ccm_forgery_ok_def ccm_admissible_def)
      then show ?thesis
        by (simp add: ccm_decrypt_gpv_def)
    qed
    then show ?thesis
      using False by (cases "ccm_forgery_ok t len n a c") simp_all
  qed
  show ?thesis
    unfolding aead_ctxt_reduction_def by (simp only: eq)
qed

definition aead_ctxt_rf_oracle :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> 'x list bc_gpv) \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n \<times> 'x list \<times> 'x list, 'x list option, ('n set \<times> ('n \<times> 'x list \<times> 'x list) set) \<times>
    (block \<rightharpoonup> block)) callee" where
  "aead_ctxt_rf_oracle enc V = (\<lambda>((U, L), \<sigma>) (n, a, m).
     if n \<notin> U \<and> V n a m then
       map_spmf (\<lambda>(c, \<sigma>'). (Some c, (insert n U, insert (n, a, c) L), \<sigma>'))
         (exec_gpv cipher_prf.random_oracle (enc n a m) \<sigma>)
     else return_spmf (None, (U, L), \<sigma>))"

definition aead_ctxt_rf_game :: "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> 'x list bc_gpv) \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> 'x list option bc_gpv) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n, 'x list) aead_forger \<Rightarrow> bool spmf" where
  "aead_ctxt_rf_game enc dec V W \<A> = do {
     ((n, a, c), (U, L), \<sigma>) \<leftarrow> exec_gpv (aead_ctxt_rf_oracle enc V) \<A> (({}, {}), Map.empty);
     if W n a c \<and> (n, a, c) \<notin> L then
       map_spmf (\<lambda>(r, \<sigma>'). r \<noteq> None) (exec_gpv cipher_prf.random_oracle (dec n a c) \<sigma>)
     else return_spmf False
   }"

lemma aead_ctxt_game_1:
    "cipher_prf.game_1 (aead_ctxt_reduction enc dec V W \<A>) = aead_ctxt_rf_game enc dec V W \<A>"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_1_def aead_ctxt_reduction_def aead_ctxt_rf_game_def exec_gpv_bind
      exec_gpv_inline map_spmf_conv_bind_spmf split_def if_distrib[where f = "\<lambda>g. exec_gpv _ g _"]
      cong: if_cong)
    (intro rel_spmf_bindI[where R = "(=)"]
        rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "(=)"]], auto simp:
        aead_ctxt_rf_oracle_def map_spmf_conv_bind_spmf split_def intro!: rel_spmf_bind_reflI)

lemma aead_ctxt_game_0:
  assumes enc: "\<And>k n a m. exec_gpv (cipher_prf.prf_oracle k) (enc n a m) () =
      return_spmf (aead_encrypt M (cipher k) n a m, ())"
    and dec: "\<And>k n a c. exec_gpv (cipher_prf.prf_oracle k) (dec n a c) () =
        return_spmf (aead_decrypt M (cipher k) (inv_cipher k) n a c, ())"
  shows "cipher_prf.game_0 (aead_ctxt_reduction enc dec V W \<A>) = aead_int_ctxt_game M V W \<A>"
  unfolding spmf_rel_eq[symmetric]
  by (simp add: cipher_prf.game_0_def aead_ctxt_reduction_def aead_int_ctxt_game_def exec_gpv_bind
      exec_gpv_inline split_def o_def map_spmf_conv_bind_spmf
      if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] enc dec cong: if_cong)
    (intro rel_spmf_bind_reflI rel_spmf_bindI[where R = "\<lambda>(a, s1) (b, s2). a = b \<and> fst s1 = s2"]
        rel_spmf_mono[OF exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. fst s1 = s2"]], auto simp:
        aead_enc_oracle_def map_spmf_conv_bind_spmf split_def Let_def intro!: rel_spmf_bind_reflI)


subsubsection \<open>Decryption as Walks\<close>

text \<open>Decryption walks the counter blocks of the payload length and counter block 0. It
  recovers the payload and then walks its formatted input. The walks make no check of
  @{const ccm_valid}. Therefore lemma @{text exec_ro_ccm_decrypt} assumes valid parameters. The
  proof applies it only to forgeries that satisfy @{text ccm_valid_forgery}, which implies
  this assumption.\<close>

definition ccm_dec_ctrs :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> block list list" where
  "ccm_dec_ctrs t N C = map (\<lambda>c. [c]) (ccm_ctrs N (length C - t) @ [ccm_counter N 0])"

definition ccm_dec_P :: "nat \<Rightarrow> byte list \<Rightarrow> block list \<Rightarrow> byte list" where
  "ccm_dec_P t C vs = xor_bytes (take (length C - t) C) (concat (map bytes_of_block (butlast vs)))"

definition ccm_dec_ok :: "nat \<Rightarrow> byte list \<Rightarrow> block list \<Rightarrow> block \<Rightarrow> bool" where
  "ccm_dec_ok t C vs T \<longleftrightarrow> take t (bytes_of_block T) = xor_bytes (drop (length C - t) C)
      (bytes_of_block (last vs))"

definition ccm_ro_dec :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> (block \<rightharpoonup> block) \<Rightarrow>
    (block list \<rightharpoonup> block) \<Rightarrow> bool \<Rightarrow> (bool \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool) spmf"
    where
  "ccm_ro_dec t N A C \<sigma> Y f = (if length C < t then
      return_spmf (False, \<sigma>, Y, f)
    else bind_spmf (ro_walks (ccm_dec_ctrs t N C) \<sigma> Y f) (\<lambda>(vs, \<sigma>1, Y1, f1).
       map_spmf (\<lambda>(ws, \<sigma>2, Y2, f2). (ccm_dec_ok t C vs (hd ws), \<sigma>2, Y2, f2))
         (ro_walks [blocks_of (ccm_format t N A (ccm_dec_P t C vs))] \<sigma>1 Y1 f1)))"

definition ccm_tree_dec :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> (block list \<rightharpoonup> block) \<Rightarrow>
    bool \<Rightarrow> (bool \<times> (block list \<rightharpoonup> block) \<times> bool) spmf" where
  "ccm_tree_dec t N A C Y f = (if length C < t then
      return_spmf (False, Y, f)
    else bind_spmf (tree_walks (ccm_dec_ctrs t N C) Y f) (\<lambda>(vs, Y1, f1).
       map_spmf (\<lambda>(ws, Y2, f2). (ccm_dec_ok t C vs (hd ws), Y2, f2))
         (tree_walks [blocks_of (ccm_format t N A (ccm_dec_P t C vs))] Y1 f1)))"

lemma exec_ro_ccm_decrypt:
  assumes "ccm_valid t N A (drop t C)"
  shows "map_spmf (\<lambda>(r, \<sigma>'). r \<noteq> None)
      (exec_gpv cipher_prf.random_oracle (ccm_decrypt_gpv t N A C) \<sigma>) =
      map_spmf fst (ccm_ro_dec t N A C \<sigma> Y f)"
proof (cases "length C < t")
  case True
  then show ?thesis
    by (simp add: ccm_decrypt_gpv_def ccm_ro_dec_def)
next
  case False
  define p where "p = length C - t"
  define cs where "cs = ccm_ctrs N p"
  define c0 where "c0 = ccm_counter N 0"
  let ?x = "\<lambda>S. blocks_of (ccm_format t N A (xor_bytes (take p C) (concat (map bytes_of_block S))))"
  let ?ok = "\<lambda>S0 T. take t (bytes_of_block T) = xor_bytes (drop p C) (bytes_of_block S0)"
  have ex: "(\<exists>y. (if c then Some z else None) = Some y) \<longleftrightarrow> c" for c and z :: "byte list"
    by simp
  have "map_spmf (\<lambda>(r, \<sigma>'). r \<noteq> None)
      (exec_gpv cipher_prf.random_oracle (ccm_decrypt_gpv t N A C) \<sigma>) =
      exec_gpv cipher_prf.random_oracle (query_all cs) \<sigma> \<bind>
          (\<lambda>(S, \<sigma>2). cipher_prf.random_oracle \<sigma>2 c0 \<bind> (\<lambda>(S0, \<sigma>3).
        exec_gpv cipher_prf.random_oracle (cbc_mac_gpv (?x S)) \<sigma>3 \<bind>
            (\<lambda>(T, \<sigma>4). return_spmf (?ok S0 T))))"
    unfolding ccm_decrypt_gpv_def Let_def ccm_ctrs_def[symmetric] p_def[symmetric]
        cs_def[symmetric] c0_def[symmetric]
    using False assms by (simp add: exec_gpv_bind split_def map_bind_spmf o_def ex)
  also have "\<dots> = ro_walks (map (\<lambda>c. [c]) cs) \<sigma> Y f \<bind>
      (\<lambda>(S, \<sigma>2, Y2, f2). cipher_prf.random_oracle \<sigma>2 c0 \<bind> (\<lambda>(S0, \<sigma>3).
        exec_gpv cipher_prf.random_oracle (cbc_mac_gpv (?x S)) \<sigma>3 \<bind>
            (\<lambda>(T, \<sigma>4). return_spmf (?ok S0 T))))"
    by (simp add: exec_ro_query_all[of cs \<sigma> Y f] bind_map_spmf split_def o_def)
  also have "\<dots> = ro_walks (map (\<lambda>c. [c]) cs) \<sigma> Y f \<bind>
      (\<lambda>(S, \<sigma>2, Y2, f2). ro_walk [] [c0] \<sigma>2 Y2 f2 \<bind> (\<lambda>(\<sigma>3, Y3, f3).
        ro_walk [] (?x S) \<sigma>3 Y3 f3 \<bind>
            (\<lambda>(\<sigma>4, Y4, f4). return_spmf (?ok (chain_val Y3 [c0]) (chain_val Y4 (?x S))))))"
  proof (rule bind_spmf_cong[OF refl], goal_cases)
    case (1 p)
    obtain S \<sigma>2 Y2 f2 where p: "p = (S, \<sigma>2, Y2, f2)" by (rule prod_cases4)
    show ?case
      unfolding p split ro_walk_single bind_map_spmf
    proof (rule bind_spmf_cong[OF refl], goal_cases)
      case (1 q)
      obtain v \<sigma>3 where q: "q = (v, \<sigma>3)" by (rule prod.exhaust)
      show ?case
        by (simp add: q exec_ro_cbc_mac_gpv[of "?x S" \<sigma>3 "Y2([c0] \<mapsto> v)"
            "f2 \<or> [c0] \<notin> dom Y2 \<and> c0 \<in> chain_in Y2 ` dom Y2"] bind_map_spmf split_def o_def
            chain_val_def)
    qed
  qed
  also have "\<dots> = map_spmf fst (ccm_ro_dec t N A C \<sigma> Y f)"
    unfolding ccm_ro_dec_def ccm_dec_ctrs_def p_def[symmetric] cs_def[symmetric] c0_def[symmetric]
        map_append list.map
    using False by (simp add: ro_walks_append map_bind_spmf bind_map_spmf split_def o_def
        ccm_dec_P_def ccm_dec_ok_def p_def)
  finally show ?thesis .
qed

lemma lossless_ccm_ro_dec [simp]: "lossless_spmf (ccm_ro_dec t N A C \<sigma> Y f)"
  by (simp add: ccm_ro_dec_def split_def)

lemma lossless_ccm_tree_dec [simp]: "lossless_spmf (ccm_tree_dec t N A C Y f)"
  by (simp add: ccm_tree_dec_def split_def)

lemma ccm_ro_dec_flag: "(r, \<sigma>', Y', f') \<in> set_spmf (ccm_ro_dec t N A C \<sigma> Y f) \<Longrightarrow> f \<Longrightarrow> f'"
  by (auto simp: ccm_ro_dec_def split: if_splits dest!: ro_walks_flag node_ro_walk_flag)

lemma ccm_tree_dec_flag: "(r, Y', f') \<in> set_spmf (ccm_tree_dec t N A C Y f) \<Longrightarrow> f \<Longrightarrow> f'"
  by (auto simp: ccm_tree_dec_def split: if_splits dest!: tree_walks_flag node_walk_flag)

lemma ccm_ro_tree_dec:
  assumes rel: "tree_rel \<sigma> Y"
  shows "rel_spmf (\<lambda>(r1, \<sigma>', Y1, f1) (r2, Y2, f2). f1 = f2 \<and> (\<not> f2 \<longrightarrow> r1 = r2))
      (ccm_ro_dec t N A C \<sigma> Y f) (ccm_tree_dec t N A C Y f)"
proof (cases "length C < t")
  case True
  then show ?thesis
    by (simp add: ccm_ro_dec_def ccm_tree_dec_def)
next
  case False
  show ?thesis
    unfolding ccm_ro_dec_def ccm_tree_dec_def if_not_P[OF False]
  proof (rule rel_spmf_bindI[OF ro_tree_walks[OF rel]])
    fix p1 :: "block list \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool" and p2 ::
        "block list \<times> (block list \<rightharpoonup> block) \<times> bool"
    assume r:
        "(\<lambda>(vs1, \<sigma>', Y1, b1) (vs2, Y2, b2).
           b1 = b2 \<and> (\<not> b2 \<longrightarrow> vs1 = vs2 \<and> Y1 = Y2 \<and> tree_rel \<sigma>' Y2)) p1 p2"
    obtain vs1 \<sigma>1 Y1 f1 vs2 Y2 where p1: "p1 = (vs1, \<sigma>1, Y1, f1)" and p2: "p2 = (vs2, Y2, f1)"
      and r': "\<not> f1 \<longrightarrow> vs1 = vs2 \<and> Y1 = Y2 \<and> tree_rel \<sigma>1 Y2"
      using r by (cases p1; cases p2) auto
    show "rel_spmf (\<lambda>(r1, \<sigma>', Y1, f1) (r2, Y2, f2). f1 = f2 \<and> (\<not> f2 \<longrightarrow> r1 = r2))
        ((\<lambda>(vs, \<sigma>1, Y1, f1).
           map_spmf (\<lambda>(ws, \<sigma>2, Y2, f2). (ccm_dec_ok t C vs (hd ws), \<sigma>2, Y2, f2))
             (ro_walks [blocks_of (ccm_format t N A (ccm_dec_P t C vs))] \<sigma>1 Y1 f1)) p1)
        ((\<lambda>(vs, Y1, f1).
           map_spmf (\<lambda>(ws, Y2, f2). (ccm_dec_ok t C vs (hd ws), Y2, f2))
             (tree_walks [blocks_of (ccm_format t N A (ccm_dec_P t C vs))] Y1 f1)) p2)"
    proof (cases f1)
      case True
      show ?thesis
        unfolding p1 p2 prod.case spmf_rel_map
        by (rule rel_spmf_lossless)
            (auto simp: True dest: ro_walks_flag tree_walks_flag node_ro_walk_flag node_walk_flag)
    next
      case False
      then have e: "vs1 = vs2" "Y1 = Y2" and rel1: "tree_rel \<sigma>1 Y2"
        using r' by simp_all
      show ?thesis
        unfolding p1 p2 prod.case spmf_rel_map e
        by (rule rel_spmf_mono[OF ro_tree_walks[OF rel1]]) auto
    qed
  qed
qed


subsubsection \<open>INT-CTXT Game with the Tree as Ghost State and in the Tree World\<close>

text \<open>This part has three steps. First, the \<^latex>\<open>\texttt{INT-CTXT}\<close> game of the reduction with
  a random function is equal to a game with the tree as ghost state (lemma
  @{text ccm_ctxt_rf_ro}). Second, the definitions give the game in the tree world. Third, the
  two games agree until the flag is set (lemma @{text ccm_ctxt_coupling}).\<close>

definition ccm_ctxt_ro_oracle :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list \<times> byte list \<times> byte list, byte list option, byte list set \<times>
    (byte list \<times> byte list \<times> byte list) set \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool)
    callee" where
  "ccm_ctxt_ro_oracle t V = (\<lambda>(U, L, \<sigma>, Y, f) (n, a, m).
     if n \<notin> U \<and> V n a m then
       map_spmf (\<lambda>(vs, \<sigma>', Y', f').
          (Some (ccm_out t m vs), insert n U, insert (n, a, ccm_out t m vs) L, \<sigma>', Y', f'))
         (ro_walks (ccm_paths t n a m) \<sigma> Y f)
     else return_spmf (None, U, L, \<sigma>, Y, f))"

definition ccm_ctxt_tree_oracle :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list \<times> byte list \<times> byte list, byte list option, byte list set \<times>
    (byte list \<times> byte list \<times> byte list) set \<times> (block list \<rightharpoonup> block) \<times> bool) callee" where
  "ccm_ctxt_tree_oracle t V = (\<lambda>(U, L, Y, f) (n, a, m).
     if n \<notin> U \<and> V n a m then
       map_spmf (\<lambda>(vs, Y', f').
          (Some (ccm_out t m vs), insert n U, insert (n, a, ccm_out t m vs) L, Y', f'))
         (tree_walks (ccm_paths t n a m) Y f)
     else return_spmf (None, U, L, Y, f))"

definition ccm_ctxt_ro_game :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow> (byte list, byte list) aead_forger \<Rightarrow>
    (bool \<times> bool) spmf" where
  "ccm_ctxt_ro_game t V W \<A> = do {
     ((n, a, c), (U, L, \<sigma>, Y, f)) \<leftarrow> exec_gpv (ccm_ctxt_ro_oracle t V) \<A>
       ({}, {}, Map.empty, Map.empty, False);
     if W n a c \<and> (n, a, c) \<notin> L then
       map_spmf (\<lambda>(r, \<sigma>', Y', f'). (r, f')) (ccm_ro_dec t n a c \<sigma> Y f)
     else return_spmf (False, f)
   }"

definition ccm_ctxt_tree_game :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow> (byte list, byte list) aead_forger \<Rightarrow>
    (bool \<times> bool) spmf" where
  "ccm_ctxt_tree_game t V W \<A> = do {
     ((n, a, c), (U, L, Y, f)) \<leftarrow> exec_gpv (ccm_ctxt_tree_oracle t V) \<A> ({}, {}, Map.empty, False);
     if W n a c \<and> (n, a, c) \<notin> L then
       map_spmf (\<lambda>(r, Y', f'). (r, f')) (ccm_tree_dec t n a c Y f)
     else return_spmf (False, f)
   }"

lemma ccm_ctxt_rf_ro:
  assumes "\<And>n a c. W n a c \<Longrightarrow> ccm_valid t n a (drop t c)"
  shows "aead_ctxt_rf_game (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) V W \<A> =
      map_spmf fst (ccm_ctxt_ro_game t V W \<A>)"
proof -
  let ?X = "\<lambda>(s1 :: (byte list set \<times> (byte list \<times> byte list \<times> byte list) set) \<times> (block \<rightharpoonup> block))
      (s2 :: byte list set \<times> (byte list \<times> byte list \<times> byte list) set \<times> (block \<rightharpoonup> block) \<times>
      (block list \<rightharpoonup> block) \<times> bool).
         fst (fst s1) = fst s2 \<and> snd (fst s1) = fst (snd s2) \<and> snd s1 = fst (snd (snd s2))"
  have E: "rel_spmf (\<lambda>(a, s1) (a', s2). a = a' \<and> ?X s1 s2)
      (exec_gpv (aead_ctxt_rf_oracle (ccm_encrypt_gpv t) V) \<A> (({}, {}), Map.empty))
      (exec_gpv (ccm_ctxt_ro_oracle t V) \<A> ({}, {}, Map.empty, Map.empty, False))"
  proof (rule exec_gpv_oracle_bisim'[where X = ?X])
    fix s1 s2 and x :: "byte list \<times> byte list \<times> byte list"
    assume "?X s1 s2"
    then obtain U L \<sigma> Y f where s1: "s1 = ((U, L), \<sigma>)" and s2: "s2 = (U, L, \<sigma>, Y, f)"
      by (cases s1; cases s2) auto
    obtain n a m where x: "x = (n, a, m)"
      by (cases x) auto
    show "rel_spmf (\<lambda>(a, s1') (a', s2'). a = a' \<and> ?X s1' s2')
        (aead_ctxt_rf_oracle (ccm_encrypt_gpv t) V s1 x) (ccm_ctxt_ro_oracle t V s2 x)"
      by (simp add: s1 s2 x aead_ctxt_rf_oracle_def ccm_ctxt_ro_oracle_def
          exec_ro_ccm_encrypt[where Y = Y and b = f] spmf_rel_map split_def)
          (auto intro!: rel_spmf_reflI)
  qed simp
  show ?thesis
    unfolding spmf_rel_eq[symmetric] aead_ctxt_rf_game_def ccm_ctxt_ro_game_def map_bind_spmf o_def
  proof (rule rel_spmf_bindI[OF E])
    fix p1 :: "(byte list \<times> byte list \<times> byte list) \<times>
        (byte list set \<times> (byte list \<times> byte list \<times> byte list) set) \<times> (block \<rightharpoonup> block)"
      and p2 :: "(byte list \<times> byte list \<times> byte list) \<times> byte list set \<times>
          (byte list \<times> byte list \<times> byte list) set \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool"
    assume "(\<lambda>(a, s1) (a', s2). a = a' \<and> ?X s1 s2) p1 p2"
    then obtain n a c U L \<sigma> Y f where p1: "p1 = ((n, a, c), (U, L), \<sigma>)" and p2:
        "p2 = ((n, a, c), U, L, \<sigma>, Y, f)"
      by (cases p1; cases p2) auto
    show "rel_spmf (=)
        ((\<lambda>((n, a, c), (U, L), \<sigma>).
           if W n a c \<and> (n, a, c) \<notin> L then
             map_spmf (\<lambda>(r, \<sigma>'). r \<noteq> None)
               (exec_gpv cipher_prf.random_oracle (ccm_decrypt_gpv t n a c) \<sigma>)
           else return_spmf False) p1)
        (map_spmf fst
            ((\<lambda>((n, a, c), (U, L, \<sigma>, Y, f)).
               if W n a c \<and> (n, a, c) \<notin> L then
                 map_spmf (\<lambda>(r, \<sigma>', Y', f'). (r, f')) (ccm_ro_dec t n a c \<sigma> Y f)
               else return_spmf (False, f)) p2))"
    proof (cases "W n a c \<and> (n, a, c) \<notin> L")
      case True
      have v: "ccm_valid t n a (drop t c)"
        using True assms by blast
      show ?thesis
        unfolding p1 p2 prod.case exec_ro_ccm_decrypt[OF v, where Y = Y and f = f]
        by (simp add: spmf_rel_eq spmf.map_comp o_def split_def)
    next
      case False
      show ?thesis
        unfolding p1 p2 prod.case
        by (simp add: False spmf_rel_eq spmf.map_comp o_def split_def)
    qed
  qed
qed

lemma lossless_ccm_ctxt_ro_oracle: "lossless_spmf (ccm_ctxt_ro_oracle t V s x)"
  by (cases s; cases x) (simp add: ccm_ctxt_ro_oracle_def split_def)

lemma lossless_ccm_ctxt_tree_oracle: "lossless_spmf (ccm_ctxt_tree_oracle t V s x)"
  by (cases s; cases x) (simp add: ccm_ctxt_tree_oracle_def split_def)

definition ccm_ctxt_rel :: "byte list set \<times> (byte list \<times> byte list \<times> byte list) set \<times>
    (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow>
    byte list set \<times> (byte list \<times> byte list \<times> byte list) set \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow> bool"
    where
  "ccm_ctxt_rel s1 s2 \<longleftrightarrow> (case (s1, s2) of ((U1, L1, \<sigma>, Y1, f1), (U2, L2, Y2, f2)) \<Rightarrow> U1 = U2 \<and> L1 =
      L2 \<and> Y1 = Y2 \<and> f1 = f2 \<and> tree_rel \<sigma> Y2)"

lemma ccm_ctxt_exec_coupling:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf (\<lambda>(a, s1) (b, s2).
     snd (snd (snd (snd s1))) = snd (snd (snd s2)) \<and>
       (\<not> snd (snd (snd s2)) \<longrightarrow> a = b \<and> ccm_ctxt_rel s1 s2))
      (exec_gpv (ccm_ctxt_ro_oracle t V) \<A> ({}, {}, Map.empty, Map.empty, False))
      (exec_gpv (ccm_ctxt_tree_oracle t V) \<A> ({}, {}, Map.empty, False))"
proof (rule exec_gpv_oracle_bisim_bad_full[where X = ccm_ctxt_rel and ?bad1.0 =
    "\<lambda>s. snd (snd (snd (snd s)))" and ?bad2.0 = "\<lambda>s. snd (snd (snd s))"])
  show "ccm_ctxt_rel ({}, {}, Map.empty, Map.empty, False) ({}, {}, Map.empty, False)"
    by (simp add: ccm_ctxt_rel_def node_rel_def tree_closed_def)
  show "callee_invariant (ccm_ctxt_ro_oracle t V) (\<lambda>s. snd (snd (snd (snd s))))"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (ccm_ctxt_ro_oracle t V s x)" and "snd (snd (snd (snd s)))"
    then show "snd (snd (snd (snd s')))"
      by (cases s; cases x) (auto simp: ccm_ctxt_ro_oracle_def split: if_splits dest: ro_walks_flag)
  qed simp
  show "callee_invariant (ccm_ctxt_tree_oracle t V) (\<lambda>s. snd (snd (snd s)))"
  proof unfold_locales
    fix s x y s'
    assume "(y, s') \<in> set_spmf (ccm_ctxt_tree_oracle t V s x)" and "snd (snd (snd s))"
    then show "snd (snd (snd s'))"
      by (cases s; cases x)
          (auto simp: ccm_ctxt_tree_oracle_def split: if_splits dest: tree_walks_flag)
  qed simp
  fix s1 s2 and x :: "byte list \<times> byte list \<times> byte list"
  assume "ccm_ctxt_rel s1 s2"
  then obtain U L \<sigma> Y f where s1: "s1 = (U, L, \<sigma>, Y, f)" and s2: "s2 = (U, L, Y, f)" and rel:
      "tree_rel \<sigma> Y"
    by (cases s1; cases s2) (auto simp: ccm_ctxt_rel_def)
  obtain n a m where x: "x = (n, a, m)"
    by (cases x) auto
  show "rel_spmf (\<lambda>(a, s1') (b, s2').
     snd (snd (snd (snd s1'))) = snd (snd (snd s2')) \<and>
       (\<not> snd (snd (snd s2')) \<longrightarrow> a = b \<and> ccm_ctxt_rel s1' s2')) (ccm_ctxt_ro_oracle t V s1 x)
      (ccm_ctxt_tree_oracle t V s2 x)"
    unfolding s1 s2 x ccm_ctxt_ro_oracle_def ccm_ctxt_tree_oracle_def prod.case
    using rel by
        (auto simp: spmf_rel_map ccm_ctxt_rel_def intro!: rel_spmf_mono[OF ro_tree_walks[OF rel]])
qed (simp_all add: assms lossless_ccm_ctxt_ro_oracle lossless_ccm_ctxt_tree_oracle)

text \<open>Until the flag is set, the game with the ghost state agrees with the game in the tree
  world. The two games also agree on the check of the forgery.\<close>

lemma ccm_ctxt_coupling:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y)) (ccm_ctxt_ro_game t V W \<A>)
      (ccm_ctxt_tree_game t V W \<A>)"
  unfolding ccm_ctxt_ro_game_def ccm_ctxt_tree_game_def
proof (rule rel_spmf_bindI[OF ccm_ctxt_exec_coupling[OF assms]])
  fix p1 :: "(byte list \<times> byte list \<times> byte list) \<times> byte list set \<times>
      (byte list \<times> byte list \<times> byte list) set \<times> (block \<rightharpoonup> block) \<times> (block list \<rightharpoonup> block) \<times> bool"
    and p2 :: "(byte list \<times> byte list \<times> byte list) \<times> byte list set \<times>
        (byte list \<times> byte list \<times> byte list) set \<times> (block list \<rightharpoonup> block) \<times> bool"
  assume r:
      "(\<lambda>(a, s1) (b, s2).
         snd (snd (snd (snd s1))) = snd (snd (snd s2)) \<and>
           (\<not> snd (snd (snd s2)) \<longrightarrow> a = b \<and> ccm_ctxt_rel s1 s2)) p1 p2"
  obtain n a c U L \<sigma> Y f where p1: "p1 = ((n, a, c), U, L, \<sigma>, Y, f)"
    by (cases p1) auto
  obtain n' a' c' U' L' Y' f' where p2: "p2 = ((n', a', c'), U', L', Y', f')"
    by (cases p2) auto
  have ff: "f' = f" and r':
      "\<not> f \<longrightarrow> (n, a, c) = (n', a', c') \<and> ccm_ctxt_rel (U, L, \<sigma>, Y, f) (U', L', Y', f')"
    using r unfolding p1 p2 by auto
  show "rel_spmf (\<lambda>x y. snd x = snd y \<and> (\<not> snd y \<longrightarrow> fst x = fst y))
      ((\<lambda>((n, a, c), U, L, \<sigma>, Y, f).
         if W n a c \<and> (n, a, c) \<notin> L then
           map_spmf (\<lambda>(r, \<sigma>', Y', f'). (r, f')) (ccm_ro_dec t n a c \<sigma> Y f)
         else return_spmf (False, f)) p1)
      ((\<lambda>((n, a, c), U, L, Y, f).
         if W n a c \<and> (n, a, c) \<notin> L then
           map_spmf (\<lambda>(r, Y', f'). (r, f')) (ccm_tree_dec t n a c Y f)
         else return_spmf (False, f)) p2)"
  proof (cases f)
    case True
    have l: "snd x" if "x \<in> set_spmf (if W n a c \<and> (n, a, c) \<notin> L then
        map_spmf (\<lambda>(r, \<sigma>', Y', f'). (r, f')) (ccm_ro_dec t n a c \<sigma> Y f)
      else return_spmf (False, f))" for x
      using that True by (auto split: if_splits dest: ccm_ro_dec_flag)
    have r: "snd y" if "y \<in> set_spmf (if W n' a' c' \<and> (n', a', c') \<notin> L' then
        map_spmf (\<lambda>(r, Y', f'). (r, f')) (ccm_tree_dec t n' a' c' Y' f')
      else return_spmf (False, f'))" for y
      using that True ff by (auto split: if_splits dest: ccm_tree_dec_flag)
    show ?thesis
      unfolding p1 p2 prod.case
      by (rule rel_spmf_lossless) (simp_all add: l r)
  next
    case False
    then have e: "n' = n" "a' = a" "c' = c" "L' = L" "Y' = Y" and rel: "tree_rel \<sigma> Y"
      using r' ff by (simp_all add: ccm_ctxt_rel_def)
    show ?thesis
      unfolding p1 p2 prod.case e ff
      by (auto simp: spmf_rel_map False intro!: rel_spmf_mono[OF ccm_ro_tree_dec[OF rel]])
  qed
qed


subsubsection \<open>Guessing a Tag\<close>

text \<open>The first @{text t} bytes of a uniform block hit a fixed tag with probability at most
  @{text "1/2\<^sup>8\<^sup>t"}.\<close>

lemma bit_block_byte_at:
  assumes "n < 128"
  shows "bit (w :: block) n \<longleftrightarrow> bit (byte_at w (15 - n div 8)) (n mod 8)"
proof -
  have k: "n div 8 \<le> 15"
    using assms by simp
  have "128 - 8 * Suc (15 - n div 8) = 8 * (n div 8)"
    using k by (simp add: diff_mult_distrib2)
  then have e: "128 - 8 * Suc (15 - n div 8) + n mod 8 = n"
    by simp
  have m: "n mod 8 < 8"
    by simp
  show ?thesis
    using e m assms by (simp add: bit_byte_at)
qed

lemma bytes_of_block_inj:
  assumes "bytes_of_block a = bytes_of_block b"
  shows "a = b"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(128)"
  then have n: "n < 128"
    by simp
  have "byte_at a (15 - n div 8) = byte_at b (15 - n div 8)"
    using arg_cong[OF assms, of "\<lambda>xs. xs ! (15 - n div 8)"] by (simp add: bytes_of_block_def)
  then show "bit a n \<longleftrightarrow> bit b n"
    using bit_block_byte_at[OF n, of a] bit_block_byte_at[OF n, of b] by simp
qed

lemma card_tag_preimage: "card {T :: block. take t (bytes_of_block T) = u} \<le> 256 ^ (16 - t)"
proof -
  let ?S = "{T :: block. take t (bytes_of_block T) = u}"
  let ?L = "{ys :: byte list. set ys \<subseteq> UNIV \<and> length ys = 16 - t}"
  have finL: "finite ?L"
    by (rule finite_lists_length_eq) simp
  have "bytes_of_block ` ?S \<subseteq> (\<lambda>ys. u @ ys) ` ?L"
  proof
    fix xs
    assume "xs \<in> bytes_of_block ` ?S"
    then obtain T where T: "take t (bytes_of_block T) = u" and xs: "xs = bytes_of_block T"
      by blast
    have "u @ drop t xs = xs"
      unfolding xs T[symmetric] by (rule append_take_drop_id)
    moreover have "length (drop t xs) = 16 - t"
      using xs by simp
    ultimately show "xs \<in> (\<lambda>ys. u @ ys) ` ?L"
      by (intro image_eqI[of _ _ "drop t xs"]) simp_all
  qed
  then have "card (bytes_of_block ` ?S) \<le> card ((\<lambda>ys. u @ ys) ` ?L)"
    by (rule card_mono[rotated]) (rule finite_imageI[OF finL])
  also have "\<dots> \<le> card ?L"
    by (rule card_image_le[OF finL])
  also have "\<dots> = 256 ^ (16 - t)"
    using card_lists_length_eq[of "UNIV :: byte set" "16 - t"] by (simp add: card_word)
  finally show ?thesis
    using card_image[of bytes_of_block ?S] by (simp add: inj_on_def bytes_of_block_inj)
qed

lemma uniform_tag_guess:
  assumes "t \<le> 16"
  shows "spmf (map_spmf (\<lambda>T. take t (bytes_of_block T) = u) (spmf_of_set (UNIV :: block set)))
      True \<le> 1 / 2 ^ (8 * t)"
proof -
  have "spmf (map_spmf (\<lambda>T. take t (bytes_of_block T) = u) (spmf_of_set (UNIV :: block set)))
      True = real (card {T :: block. take t (bytes_of_block T) = u}) / 2 ^ 128"
    by (simp add: spmf_map measure_spmf_of_set vimage_def card_word)
  also have "\<dots> \<le> real (256 ^ (16 - t)) / 2 ^ 128"
    using card_tag_preimage[of t u] by (intro divide_right_mono) simp_all
  also have "\<dots> = 1 / 2 ^ (8 * t)"
  proof -
    have "8 * (16 - t) + 8 * t = 128"
      using assms by simp
    then have "(2 :: real) ^ 128 = 2 ^ (8 * (16 - t)) * 2 ^ (8 * t)"
      by (simp flip: power_add)
    then show ?thesis
      by (simp add: power_mult field_simps)
  qed
  finally show ?thesis .
qed


subsubsection \<open>Walks Only extend the Table\<close>

lemma tree_walk_le: "(Y', b') \<in> set_spmf (tree_walk P as Y b) \<Longrightarrow> Y \<subseteq>\<^sub>m Y'"
proof (induct as arbitrary: P Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  show ?case
  proof (cases "P @ [a] \<in> dom Y")
    case True
    then show ?thesis
      using Cons by simp
  next
    case False
    then obtain v where w: "(Y', b') \<in> set_spmf
        (tree_walk (P @ [a]) as (Y(P @ [a] \<mapsto> v)) (b \<or> a XOR chain_val Y P \<in> chain_in Y ` dom Y))"
      using Cons.prems by auto
    have "Y \<subseteq>\<^sub>m Y(P @ [a] \<mapsto> v)"
      using False by (simp add: map_le_def)
    then show ?thesis
      using Cons.hyps[OF w] by (rule map_le_trans)
  qed
qed

lemma tree_walk_end: "(Y', b') \<in> set_spmf (tree_walk P as Y b) \<Longrightarrow> as \<noteq> [] \<Longrightarrow> P @ as \<in> dom Y'"
proof (induct as arbitrary: P Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  show ?case
  proof (cases "as = []")
    case True
    then show ?thesis
      using Cons.prems(1) by (auto split: if_splits dest: tree_walk_le simp: map_le_def)
  next
    case ne: False
    show ?thesis
    proof (cases "P @ [a] \<in> dom Y")
      case True
      then have "(Y', b') \<in> set_spmf (tree_walk (P @ [a]) as Y b)"
        using Cons.prems(1) by simp
      from Cons.hyps[OF this ne] show ?thesis
        by simp
    next
      case False
      then obtain v where w: "(Y', b') \<in> set_spmf (tree_walk (P @ [a]) as (Y(P @ [a] \<mapsto> v))
          (b \<or> a XOR chain_val Y P \<in> chain_in Y ` dom Y))"
        using Cons.prems(1) by auto
      from Cons.hyps[OF w ne] show ?thesis
        by simp
    qed
  qed
qed

text \<open>The value at the end of a fresh path is uniform.\<close>

lemma tree_walk_fresh_end:
  assumes "as \<noteq> []" and "P @ as \<notin> dom Y"
  shows "map_spmf (\<lambda>(Y', b'). chain_val Y' (P @ as)) (tree_walk P as Y b) = spmf_of_set UNIV"
  using assms
proof (induct as arbitrary: P Y b)
  case Nil
  then show ?case
    by simp
next
  case (Cons a as)
  show ?case
  proof (cases "as = []")
    case True
    then have "P @ [a] \<notin> dom Y"
      using Cons.prems(2) by simp
    then show ?thesis
      using True by (simp add: map_spmf_conv_bind_spmf chain_val_def)
  next
    case ne: False
    show ?thesis
    proof (cases "P @ [a] \<in> dom Y")
      case True
      have "map_spmf (\<lambda>(Y', b'). chain_val Y' ((P @ [a]) @ as)) (tree_walk (P @ [a]) as Y b) =
          spmf_of_set UNIV"
        using Cons.prems(2) by (intro Cons.hyps[OF ne]) simp
      then show ?thesis
        using True by simp
    next
      case False
      have IH: "map_spmf (\<lambda>(Y', b'). chain_val Y' ((P @ [a]) @ as))
          (tree_walk (P @ [a]) as (Y(P @ [a] \<mapsto> v)) b') = spmf_of_set UNIV" for v b'
        using Cons.prems(2) ne by (intro Cons.hyps[OF ne]) auto
      have IH': "map_spmf (\<lambda>(Y', b'). chain_val Y' (P @ a # as))
          (tree_walk (P @ [a]) as (Y(P @ [a] \<mapsto> v)) b') = spmf_of_set UNIV" for v b'
        using IH[of v b'] by simp
      have "map_spmf (\<lambda>(Y', b'). chain_val Y' (P @ a # as)) (tree_walk P (a # as) Y b) = bind_spmf
          (spmf_of_set UNIV) (\<lambda>v.
             map_spmf (\<lambda>(Y', b'). chain_val Y' (P @ a # as)) (tree_walk (P @ [a]) as
               (Y(P @ [a] \<mapsto> v)) (b \<or> a XOR chain_val Y P \<in> chain_in Y ` dom Y)))"
        using False by (simp add: map_bind_spmf o_def)
      also have "\<dots> = spmf_of_set UNIV"
        by (simp add: IH' bind_spmf_const)
      finally show ?thesis
        by simp
    qed
  qed
qed

lemma chain_val_le: "Y \<subseteq>\<^sub>m Y' \<Longrightarrow> x \<in> dom Y \<Longrightarrow> chain_val Y' x = chain_val Y x"
  by (auto simp: chain_val_def map_le_def)

lemma tree_walks_vals:
  assumes "(vs, Y', f') \<in> set_spmf (tree_walks xs Y f)"
  shows "Y \<subseteq>\<^sub>m Y' \<and> vs = map (chain_val Y') xs \<and> (\<forall>x \<in> set xs. x \<noteq> [] \<longrightarrow> x \<in> dom Y')"
  using assms
proof (induct xs arbitrary: Y f vs)
  case Nil
  then show ?case
    by simp
next
  case (Cons x xs)
  then obtain Y1 f1 vs' where w: "(Y1, f1) \<in> set_spmf (tree_walk [] x Y f)"
    and ws: "(vs', Y', f') \<in> set_spmf (tree_walks xs Y1 f1)" and vs: "vs = chain_val Y1 x # vs'"
    by auto
  note IH = Cons.hyps[OF ws]
  have le1: "Y \<subseteq>\<^sub>m Y1"
    by (rule tree_walk_le[OF w])
  have le: "Y \<subseteq>\<^sub>m Y'"
    using le1 IH by (blast intro: map_le_trans)
  have xd: "x \<noteq> [] \<Longrightarrow> x \<in> dom Y1"
    using tree_walk_end[OF w] by simp
  have cv: "chain_val Y1 x = chain_val Y' x"
  proof (cases "x = []")
    case True
    then show ?thesis
      by (simp add: chain_val_def)
  next
    case False
    then show ?thesis
      using chain_val_le[of Y1 Y' x] IH xd by simp
  qed
  have "x \<noteq> [] \<longrightarrow> x \<in> dom Y'"
    using xd IH map_le_implies_dom_le by blast
  then show ?case
    using le IH cv vs by simp
qed


subsubsection \<open>Forgery in the Tree World\<close>

text \<open>Admissibility depends only on the length of the payload. Decryption recovers a payload
  of the length that the ciphertext implies.\<close>

lemma ccm_admissible_length:
  assumes "ccm_admissible t len N A P" and "length P' = length P"
  shows "ccm_admissible t len N A P'"
proof -
  have N: "length N \<le> 15"
    using assms(1) by (auto simp: ccm_admissible_def ccm_valid_def)
  have "length (ccm_format t N A P') = length (ccm_format t N A P)"
    using assms(2) by (simp only: ccm_format_def length_append length_ccm_b0[OF N] length_zero_pad)
  then show ?thesis
    using assms by (simp add: ccm_admissible_def ccm_valid_def ccm_cost_def)
qed

lemma length_ccm_dec_P:
  assumes "length vs = Suc ((length C - t + 15) div 16)"
  shows "length (ccm_dec_P t C vs) = length C - t"
proof -
  have "length (concat (map bytes_of_block (butlast vs))) = 16 * ((length C - t + 15) div 16)"
    using assms by (simp add: length_concat o_def sum_list_triv)
  then show ?thesis
    by (simp add: ccm_dec_P_def)
qed

lemma ccm_dec_ctrs_paths: "length P = length C - t \<Longrightarrow>
    ccm_paths t N A P = blocks_of (ccm_format t N A P) # ccm_dec_ctrs t N C"
  by (simp add: ccm_paths_def ccm_dec_ctrs_def)

lemma length_ccm_dec_ctrs: "length (ccm_dec_ctrs t N C) = Suc ((length C - t + 15) div 16)"
  by (simp add: ccm_dec_ctrs_def)

text \<open>The invariant of the \<^latex>\<open>\texttt{INT-CTXT}\<close> tree world is as follows. Every node of the
  table lies on a path of a recorded query. Let @{text "(N, A, P)"} be this query and @{text c}
  its ciphertext. All paths of the query are in the table, and the values at their ends
  determine @{text c}.\<close>

definition ccm_ctxt_inv :: "nat \<Rightarrow> nat \<Rightarrow>
    byte list set \<times> (byte list \<times> byte list \<times> byte list) set \<times> (block list \<rightharpoonup> block) \<times> bool \<Rightarrow> bool"
    where
  "ccm_ctxt_inv t len s \<longleftrightarrow> (case s of (U, L, Y, f) \<Rightarrow> ccm_tree_inv t len (U, Y, f) \<and>
      (\<forall>Q \<in> dom Y. \<exists>N A c P. (N, A, c) \<in> L \<and> ccm_admissible t len N A P \<and> c =
      ccm_out t P (map (chain_val Y) (ccm_paths t N A P)) \<and>
      (\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y) \<and> Q \<in> path_nodes (ccm_paths t N A P)))"

lemma ccm_paths_ne:
  assumes "x \<in> set (ccm_paths t N A P)" and "length N \<le> 15"
  shows "x \<noteq> []"
proof -
  have "blocks_of (ccm_format t N A P) \<noteq> []"
    using assms(2) by (simp add: blocks_ccm_format)
  then show ?thesis
    using assms(1) by (auto simp: ccm_paths_def)
qed

lemma ccm_ctxt_inv_step:
  assumes inv: "ccm_ctxt_inv t len (U, L, Y, f)" and n: "n \<notin> U" and adm:
      "ccm_admissible t len n a m"
    and w: "(vs, Y', f') \<in> set_spmf (tree_walks (ccm_paths t n a m) Y f)"
  shows "ccm_ctxt_inv t len (insert n U, insert (n, a, ccm_out t m vs) L, Y', f')"
proof -
  have I: "ccm_tree_inv t len (U, Y, f)"
    and nodes: "\<forall>Q \<in> dom Y. \<exists>N A c P. (N, A, c) \<in> L \<and> ccm_admissible t len N A P \<and> c =
        ccm_out t P (map (chain_val Y) (ccm_paths t N A P)) \<and>
        (\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y) \<and> Q \<in> path_nodes (ccm_paths t N A P)"
    using inv by (simp_all add: ccm_ctxt_inv_def)
  have closed: "tree_closed Y"
    using I by (simp add: ccm_tree_inv_def)
  have V: "Y \<subseteq>\<^sub>m Y'" "vs = map (chain_val Y') (ccm_paths t n a m)"
      "\<forall>x \<in> set (ccm_paths t n a m). x \<noteq> [] \<longrightarrow> x \<in> dom Y'"
    using tree_walks_vals[OF w] by simp_all
  have nN: "length n \<le> 15"
    using adm by (auto simp: ccm_admissible_def ccm_valid_def)
  have dom': "dom Y' \<subseteq> dom Y \<union> path_nodes (ccm_paths t n a m)"
    using tree_walks_nodes[OF w closed] by blast
  have old: "map (chain_val Y') (ccm_paths t N A P) =
      map (chain_val Y) (ccm_paths t N A P) \<and> (\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y')"
    if D: "\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y" for N A P
  proof
    show "map (chain_val Y') (ccm_paths t N A P) = map (chain_val Y) (ccm_paths t N A P)"
      using D chain_val_le[OF V(1)] by simp
    show "\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y'"
      using D map_le_implies_dom_le[OF V(1)] by blast
  qed
  have new: "\<forall>x \<in> set (ccm_paths t n a m). x \<in> dom Y'"
    using V(3) ccm_paths_ne[OF _ nN] by blast
  have nodes': "\<exists>N A c P. (N, A, c) \<in> insert (n, a, ccm_out t m vs) L \<and> ccm_admissible t len N A P
      \<and> c = ccm_out t P (map (chain_val Y') (ccm_paths t N A P)) \<and>
      (\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y') \<and> Q \<in> path_nodes (ccm_paths t N A P)"
    if Q: "Q \<in> dom Y'" for Q
  proof (cases "Q \<in> dom Y")
    case True
    then obtain N A c P where L: "(N, A, c) \<in> L" and admP: "ccm_admissible t len N A P" and c:
        "c = ccm_out t P (map (chain_val Y) (ccm_paths t N A P))"
      and D: "\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y" and QP: "Q \<in> path_nodes (ccm_paths t N A P)"
      using nodes by blast
    have c': "c = ccm_out t P (map (chain_val Y') (ccm_paths t N A P))"
      by (simp only: c conjunct1[OF old[OF D]])
    show ?thesis
      using L admP c' QP conjunct2[OF old[OF D]] by blast
  next
    case False
    then have QP: "Q \<in> path_nodes (ccm_paths t n a m)"
      using Q dom' by blast
    have c': "ccm_out t m vs = ccm_out t m (map (chain_val Y') (ccm_paths t n a m))"
      by (simp only: V(2))
    show ?thesis
      using adm QP c' new by blast
  qed
  have I': "ccm_tree_inv t len (insert n U, Y', f')"
    by (rule ccm_tree_inv_step[OF I n adm w])
  show ?thesis
    unfolding ccm_ctxt_inv_def prod.case using I' nodes' by blast
qed

lemma ccm_ctxt_inv_oracle:
    "callee_invariant (ccm_ctxt_tree_oracle t (ccm_admissible t len)) (ccm_ctxt_inv t len)"
proof unfold_locales
  fix s x y s'
  assume "(y, s') \<in> set_spmf (ccm_ctxt_tree_oracle t (ccm_admissible t len) s x)"
    and "ccm_ctxt_inv t len s"
  then show "ccm_ctxt_inv t len s'"
    by (cases s; cases x)
      (auto simp: ccm_ctxt_tree_oracle_def split: if_splits intro: ccm_ctxt_inv_step)
qed simp

lemma ccm_ctxt_inv_init: "ccm_ctxt_inv t len ({}, {}, Map.empty, False)"
  by (simp add: ccm_ctxt_inv_def ccm_tree_inv_def tree_closed_def)

text \<open>Assume that the formatted input of the recovered payload is already a node. Then it is the
  formatted input of a recorded query with the same nonce, associated data and payload.
  Therefore the tag check succeeds only for the recorded ciphertext.\<close>

lemma ccm_forge_known:
  assumes inv: "ccm_ctxt_inv t len (U, L, Y, f)" and W: "ccm_valid_forgery t len n a c" and nL:
      "(n, a, c) \<notin> L"
    and le: "Y \<subseteq>\<^sub>m Y1" and vs: "vs = map (chain_val Y1) (ccm_dec_ctrs t n c)"
    and e: "blocks_of (ccm_format t n a (ccm_dec_P t c vs)) \<in> dom Y"
  shows "\<not> ccm_dec_ok t c vs (chain_val Y (blocks_of (ccm_format t n a (ccm_dec_P t c vs))))"
proof
  define p where "p = length c - t"
  define P' where "P' = ccm_dec_P t c vs"
  define e' where "e' = blocks_of (ccm_format t n a P')"
  assume ok: "ccm_dec_ok t c vs (chain_val Y (blocks_of (ccm_format t n a (ccm_dec_P t c vs))))"
  have tc: "t \<le> length c" and admD: "ccm_admissible t len n a (drop t c)"
    using W by (simp_all add: ccm_valid_forgery_def)
  have lvs: "length vs = Suc ((length c - t + 15) div 16)"
    using vs by (simp add: length_ccm_dec_ctrs)
  have lP': "length P' = p"
    unfolding P'_def p_def by (rule length_ccm_dec_P[OF lvs])
  have admP': "ccm_admissible t len n a P'"
    using admD lP' by (intro ccm_admissible_length[OF admD]) (simp add: p_def)
  have vP': "ccm_valid t n a P'"
    using admP' by (simp add: ccm_admissible_def)
  have t16: "t \<le> 16"
    using vP' by (auto simp: ccm_valid_def)
  have nodes: "\<forall>Q \<in> dom Y. \<exists>N A c P. (N, A, c) \<in> L \<and> ccm_admissible t len N A P \<and> c =
      ccm_out t P (map (chain_val Y) (ccm_paths t N A P)) \<and>
      (\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y) \<and> Q \<in> path_nodes (ccm_paths t N A P)"
    using inv by (simp add: ccm_ctxt_inv_def)
  have e'Y: "e' \<in> dom Y"
    using e by (simp add: e'_def P'_def)
  obtain N A c0 P where L: "(N, A, c0) \<in> L" and admP: "ccm_admissible t len N A P"
    and c0: "c0 = ccm_out t P (map (chain_val Y) (ccm_paths t N A P))"
    and D: "\<forall>x \<in> set (ccm_paths t N A P). x \<in> dom Y" and eP: "e' \<in> path_nodes (ccm_paths t N A P)"
    using nodes e'Y by blast
  obtain x where xP: "x \<in> set (ccm_paths t N A P)" and pre: "prefix e' x"
    using eP by (auto simp: path_nodes_def)
  have Wx: "ccm_W t len x"
    using ccm_paths_W[OF admP] xP by blast
  have We: "ccm_W t len e'"
    unfolding ccm_W_def e'_def using admP' by blast
  have ex: "e' = x"
    by (rule ccm_W_prefix_free[OF We Wx pre])
  have vP: "ccm_valid t N A P"
    using admP by (simp add: ccm_admissible_def)
  have nN: "length n \<le> 15" and NN: "length N \<in> {7..13}"
    using vP' vP by (simp_all add: ccm_valid_def)
  have xf: "x = blocks_of (ccm_format t N A P)"
  proof (rule ccontr)
    assume ne: "x \<noteq> blocks_of (ccm_format t N A P)"
    obtain i where xi: "x = [ccm_counter N i]"
      using ccm_paths_ctr[OF xP ne] by blast
    have "of_bytes (ccm_b0 t n a P') = ccm_counter N i"
      using ex xi by (simp add: e'_def blocks_ccm_format[OF nN])
    then show False
      using ccm_counter_ne_b0[OF vP' NN, of i] by simp
  qed
  have same: "n = N \<and> a = A \<and> P' = P"
    using ccm_blocks_prefix[OF vP' vP] ex xf by (simp add: e'_def)
  have paths: "ccm_paths t N A P = e' # ccm_dec_ctrs t n c"
    using same lP' ccm_dec_ctrs_paths[of P' c t n a] by (simp add: e'_def p_def)
  have vs': "map (chain_val Y) (ccm_dec_ctrs t n c) = vs"
    unfolding vs using D paths chain_val_le[OF le] by simp
  define T0 where "T0 = chain_val Y e'"
  have c0': "c0 = ccm_out t P (T0 # vs)"
    using c0 paths vs' by (simp add: T0_def)
  define K where "K = concat (map bytes_of_block (butlast vs))"
  have lK: "length K = 16 * ((length c - t + 15) div 16)"
    using lvs by (simp add: K_def length_concat o_def sum_list_triv)
  have pK: "length (take p c) \<le> length K"
    using lK by (simp add: p_def)
  have P'K: "P' = xor_bytes (take p c) K"
    by (simp add: P'_def ccm_dec_P_def K_def p_def)
  have part1: "xor_bytes P K = take p c"
    using xor_bytes_cancel[OF pK] same P'K by simp
  have okT: "take t (bytes_of_block T0) = xor_bytes (drop p c) (bytes_of_block (last vs))"
    using ok by (simp add: ccm_dec_ok_def T0_def e'_def P'_def p_def)
  have ld: "length (drop p c) \<le> length (bytes_of_block (last vs))"
    using t16 tc by (simp add: p_def)
  have part2: "xor_bytes (take t (bytes_of_block T0)) (bytes_of_block (last vs)) = drop p c"
    unfolding okT by (rule xor_bytes_cancel[OF ld])
  have vne: "vs \<noteq> []"
    using lvs by auto
  have "c0 = take p c @ drop p c"
    unfolding c0' ccm_out_def list.sel K_def[symmetric] part1
    using part2 vne by simp
  then have "c0 = c"
    by simp
  then show False
    using L same nL by simp
qed

lemma ccm_fmt_not_ctr_node:
  assumes v: "ccm_valid t n a P"
  shows "blocks_of (ccm_format t n a P) \<notin> path_nodes (ccm_dec_ctrs t n C)"
proof
  assume "blocks_of (ccm_format t n a P) \<in> path_nodes (ccm_dec_ctrs t n C)"
  then obtain i where pre: "prefix (blocks_of (ccm_format t n a P)) [ccm_counter n i]"
    by (auto simp: path_nodes_def ccm_dec_ctrs_def ccm_ctrs_def)
  have nN: "length n \<le> 15" and NN: "length n \<in> {7..13}"
    using v by (simp_all add: ccm_valid_def)
  have "of_bytes (ccm_b0 t n a P) = ccm_counter n i"
    using pre by (simp add: blocks_ccm_format[OF nN] prefix_Cons)
  then show False
    using ccm_counter_ne_b0[OF v NN, of i] by simp
qed

lemma tree_walks_single:
    "tree_walks [x] Y f = map_spmf (\<lambda>(Y', f'). ([chain_val Y' x], Y', f')) (tree_walk [] x Y f)"
  by (simp add: map_spmf_conv_bind_spmf split_def)

text \<open>The next lemma combines two cases. If the formatted input is a node, the tag check fails
  (lemma @{text ccm_forge_known}). Otherwise the value at the end of the formatted input is fresh,
  and the tag check succeeds with probability at most @{text "1/2\<^sup>8\<^sup>t"}.\<close>

lemma ccm_tree_dec_forge:
  assumes inv: "ccm_ctxt_inv t len (U, L, Y, f)" and W: "ccm_valid_forgery t len n a c" and nL:
      "(n, a, c) \<notin> L"
  shows "spmf (map_spmf fst (ccm_tree_dec t n a c Y f)) True \<le> 1 / 2 ^ (8 * t)"
proof -
  have tc: "\<not> length c < t" and admD: "ccm_admissible t len n a (drop t c)"
    using W by (simp_all add: ccm_valid_forgery_def)
  have t16: "t \<le> 16"
    using admD by (auto simp: ccm_admissible_def ccm_valid_def)
  have closed: "tree_closed Y"
    using inv by (simp add: ccm_ctxt_inv_def ccm_tree_inv_def)
  let ?e = "\<lambda>vs. blocks_of (ccm_format t n a (ccm_dec_P t c vs))"
  have "map_spmf fst (ccm_tree_dec t n a c Y f) = bind_spmf (tree_walks (ccm_dec_ctrs t n c) Y f)
      (\<lambda>(vs, Y1, f1).
         map_spmf (\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs)))
           (tree_walk [] (?e vs) Y1 f1))"
    unfolding ccm_tree_dec_def if_not_P[OF tc] map_bind_spmf o_def tree_walks_single
    by (simp add: spmf.map_comp o_def split_def)
  also have "spmf \<dots> True \<le> 1 / 2 ^ (8 * t)"
  proof (rule spmf_bind_leI)
    fix w
    assume w: "w \<in> set_spmf (tree_walks (ccm_dec_ctrs t n c) Y f)"
    obtain vs Y1 f1 where wv: "w = (vs, Y1, f1)"
      by (cases w)
    note w' = w[unfolded wv]
    have V: "Y \<subseteq>\<^sub>m Y1" "vs = map (chain_val Y1) (ccm_dec_ctrs t n c)"
      using tree_walks_vals[OF w'] by simp_all
    have dom1: "dom Y1 \<subseteq> dom Y \<union> path_nodes (ccm_dec_ctrs t n c)"
      using tree_walks_nodes[OF w' closed] by blast
    have lvs: "length vs = Suc ((length c - t + 15) div 16)"
      using V(2) by (simp add: length_ccm_dec_ctrs)
    have admP': "ccm_admissible t len n a (ccm_dec_P t c vs)"
      by (rule ccm_admissible_length[OF admD]) (simp add: length_ccm_dec_P[OF lvs])
    have vP': "ccm_valid t n a (ccm_dec_P t c vs)"
      using admP' by (simp add: ccm_admissible_def)
    have nN: "length n \<le> 15"
      using vP' by (simp add: ccm_valid_def)
    have ne: "?e vs \<noteq> []"
      by (simp add: blocks_ccm_format[OF nN])
    have known: "spmf (map_spmf (\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs)))
        (tree_walk [] (?e vs) Y1 f1)) True \<le> 1 / 2 ^ (8 * t)"
      if eY1: "?e vs \<in> dom Y1"
    proof -
      have eY: "?e vs \<in> dom Y"
        using eY1 dom1 ccm_fmt_not_ctr_node[OF vP', of c] by blast
      have "map_spmf (\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs)))
          (tree_walk [] (?e vs) Y1 f1) = map_spmf (\<lambda>_. False) (tree_walk [] (?e vs) Y1 f1)"
      proof (rule map_spmf_cong[OF refl])
        fix z
        assume z: "z \<in> set_spmf (tree_walk [] (?e vs) Y1 f1)"
        obtain Y2 f2 where zv: "z = (Y2, f2)"
          by (cases z)
        have le2: "Y1 \<subseteq>\<^sub>m Y2"
          using tree_walk_le z[unfolded zv] by blast
        have cv: "chain_val Y2 (?e vs) = chain_val Y (?e vs)"
          using chain_val_le[OF map_le_trans[OF V(1) le2] eY] by simp
        show "(\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs))) z = False"
          using ccm_forge_known[OF inv W nL V(1) V(2) eY] zv cv by simp
      qed
      then show ?thesis
        by (simp add: spmf_map vimage_def)
    qed
    have fresh: "spmf (map_spmf (\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs)))
        (tree_walk [] (?e vs) Y1 f1)) True \<le> 1 / 2 ^ (8 * t)"
      if eY1: "?e vs \<notin> dom Y1"
    proof -
      let ?u = "xor_bytes (drop (length c - t) c) (bytes_of_block (last vs))"
      have U: "map_spmf (\<lambda>(Y2, f2). chain_val Y2 (?e vs)) (tree_walk [] (?e vs) Y1 f1) =
          spmf_of_set UNIV"
        using tree_walk_fresh_end[of "?e vs" "[]" Y1 f1] ne eY1 by simp
      have "map_spmf (\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs)))
          (tree_walk [] (?e vs) Y1 f1) = map_spmf (\<lambda>T. take t (bytes_of_block T) = ?u)
          (map_spmf (\<lambda>(Y2, f2). chain_val Y2 (?e vs)) (tree_walk [] (?e vs) Y1 f1))"
        by (simp add: spmf.map_comp o_def split_def ccm_dec_ok_def)
      also have "\<dots> = map_spmf (\<lambda>T. take t (bytes_of_block T) = ?u) (spmf_of_set UNIV)"
        unfolding U ..
      finally show ?thesis
        using uniform_tag_guess[OF t16, of ?u] by simp
    qed
    show "spmf
        ((\<lambda>(vs, Y1, f1).
           map_spmf (\<lambda>(Y2, f2). ccm_dec_ok t c vs (chain_val Y2 (?e vs)))
             (tree_walk [] (?e vs) Y1 f1)) w) True \<le> 1 / 2 ^ (8 * t)"
      unfolding wv prod.case using known fresh by blast
  qed simp
  finally show ?thesis .
qed

lemma ccm_ctxt_forge_bound:
  "spmf (map_spmf fst (ccm_ctxt_tree_game t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>))
      True \<le> 1 / 2 ^ (8 * t)"
proof -
  let ?G = "exec_gpv (ccm_ctxt_tree_oracle t (ccm_admissible t len)) \<A> ({}, {}, Map.empty, False)"
  have "map_spmf fst (ccm_ctxt_tree_game t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>) =
      bind_spmf ?G (\<lambda>((n, a, c), (U, L, Y, f)).
         if ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L then
           map_spmf fst (ccm_tree_dec t n a c Y f)
         else return_spmf False)"
    unfolding ccm_ctxt_tree_game_def map_bind_spmf o_def
    by (rule bind_spmf_cong[OF refl]) (auto simp: spmf.map_comp o_def split_def)
  also have "spmf \<dots> True \<le> 1 / 2 ^ (8 * t)"
  proof (rule spmf_bind_leI)
    fix x
    assume x: "x \<in> set_spmf ?G"
    obtain n a c U L Y f where xs: "x = ((n, a, c), (U, L, Y, f))"
      by (cases x) auto
    have inv: "ccm_ctxt_inv t len (U, L, Y, f)"
      using callee_invariant_on.exec_gpv_invariant[OF ccm_ctxt_inv_oracle x[unfolded xs]]
          ccm_ctxt_inv_init by simp
    show "spmf
        ((\<lambda>((n, a, c), (U, L, Y, f)).
           if ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L then
             map_spmf fst (ccm_tree_dec t n a c Y f)
           else return_spmf False) x) True \<le> 1 / 2 ^ (8 * t)"
      unfolding xs prod.case using ccm_tree_dec_forge[OF inv] by simp
  qed simp
  finally show ?thesis .
qed


subsubsection \<open>Collision in the INT-CTXT Tree World\<close>

lemma ccm_tree_dec_shift:
  assumes Wp: "\<And>P'. length P' = length C - t \<Longrightarrow> \<forall>x \<in> set (ccm_paths t n a P'). Wp x"
  shows "rel_spmf (\<lambda>(r1, Y1, f1) (r2, Y2, f2). r1 = r2 \<and> Y2 = tree_shift Wp d Y1)
      (ccm_tree_dec t n a C Y f) (ccm_tree_dec t n a C (tree_shift Wp d Y) f2)"
proof (cases "length C < t")
  case True
  then show ?thesis
    by (simp add: ccm_tree_dec_def)
next
  case False
  have ctrs: "\<forall>x \<in> set (ccm_dec_ctrs t n C). Wp x"
    using Wp[of "replicate (length C - t) 0"]
        ccm_dec_ctrs_paths[of "replicate (length C - t) 0" C t n a] by simp
  have R: "rel_spmf (\<lambda>(vs1, Y1, b1) (vs2, Y2, b2).
     vs1 = vs2 \<and> Y2 = tree_shift Wp d Y1 \<and> length vs1 = Suc ((length C - t + 15) div 16))
      (tree_walks (ccm_dec_ctrs t n C) Y f)
      (tree_walks (ccm_dec_ctrs t n C) (tree_shift Wp d Y) f2)"
  proof (rule rel_spmf_mono_strong[OF tree_walks_shift[OF ctrs]])
    fix x y :: "block list \<times> (block list \<rightharpoonup> block) \<times> bool"
    assume x: "x \<in> set_spmf (tree_walks (ccm_dec_ctrs t n C) Y f)" and r:
        "(\<lambda>(vs1, Y1, b1) (vs2, Y2, b2). vs1 = vs2 \<and> Y2 = tree_shift Wp d Y1) x y"
    obtain vs Y1 b1 where xv: "x = (vs, Y1, b1)"
      by (cases x)
    have "length vs = Suc ((length C - t + 15) div 16)"
      using tree_walks_vals[OF x[unfolded xv]] by (simp add: length_ccm_dec_ctrs)
    then show
        "(\<lambda>(vs1, Y1, b1) (vs2, Y2, b2).
           vs1 = vs2 \<and> Y2 = tree_shift Wp d Y1 \<and> length vs1 = Suc ((length C - t + 15) div 16)) x
        y"
      using r xv by (cases y) auto
  qed
  show ?thesis
    unfolding ccm_tree_dec_def if_not_P[OF False]
  proof (rule rel_spmf_bindI[OF R])
    fix p1 p2 :: "block list \<times> (block list \<rightharpoonup> block) \<times> bool"
    assume
        "(\<lambda>(vs1, Y1, b1) (vs2, Y2, b2).
           vs1 = vs2 \<and> Y2 = tree_shift Wp d Y1 \<and> length vs1 = Suc ((length C - t + 15) div 16)) p1
        p2"
    then obtain vs Y1 b1 b2 where p1: "p1 = (vs, Y1, b1)" and p2:
        "p2 = (vs, tree_shift Wp d Y1, b2)" and lvs:
        "length vs = Suc ((length C - t + 15) div 16)"
      by (cases p1; cases p2) auto
    have e: "\<forall>x \<in> set [blocks_of (ccm_format t n a (ccm_dec_P t C vs))]. Wp x"
      using Wp[OF length_ccm_dec_P[OF lvs]] by (simp add: ccm_paths_def)
    show "rel_spmf (\<lambda>(r1, Y1, f1) (r2, Y2, f2). r1 = r2 \<and> Y2 = tree_shift Wp d Y1)
        ((\<lambda>(vs, Y1, f1).
           map_spmf (\<lambda>(ws, Y2, f2). (ccm_dec_ok t C vs (hd ws), Y2, f2))
             (tree_walks [blocks_of (ccm_format t n a (ccm_dec_P t C vs))] Y1 f1)) p1)
        ((\<lambda>(vs, Y1, f1).
           map_spmf (\<lambda>(ws, Y2, f2). (ccm_dec_ok t C vs (hd ws), Y2, f2))
             (tree_walks [blocks_of (ccm_format t n a (ccm_dec_P t C vs))] Y1 f1)) p2)"
      unfolding p1 p2 prod.case spmf_rel_map
      by (rule rel_spmf_mono[OF tree_walks_shift[OF e]]) auto
  qed
qed

lemma ccm_tree_dec_nodes:
  assumes r: "(r, Y', f') \<in> set_spmf (ccm_tree_dec t n a C Y f)" and closed: "tree_closed Y"
  obtains P' where "length P' = length C - t" and "tree_closed Y'" and "dom Y \<subseteq> dom Y'"
    and "dom Y' \<subseteq> dom Y \<union> path_nodes (ccm_paths t n a P')" and
        "(f \<longrightarrow> tree_coll Y) \<longrightarrow> f' \<longrightarrow> tree_coll Y'"
proof (cases "length C < t")
  case True
  then have "Y' = Y" "f' = f"
    using r by (simp_all add: ccm_tree_dec_def)
  then show ?thesis
    using closed by (intro that[of "replicate (length C - t) 0"]) simp_all
next
  case False
  then obtain vs Y1 f1 ws where w1: "(vs, Y1, f1) \<in> set_spmf (tree_walks (ccm_dec_ctrs t n C) Y f)"
    and w2: "(ws, Y', f') \<in> set_spmf
        (tree_walks [blocks_of (ccm_format t n a (ccm_dec_P t C vs))] Y1 f1)"
    using r by (auto simp: ccm_tree_dec_def)
  note I1 = tree_walks_nodes[OF w1 closed]
  note I2 = tree_walks_nodes[OF w2 conjunct1[OF I1]]
  have lvs: "length vs = Suc ((length C - t + 15) div 16)"
    using I1 by (simp add: length_ccm_dec_ctrs)
  note lP = length_ccm_dec_P[OF lvs]
  have "path_nodes (ccm_paths t n a (ccm_dec_P t C vs)) = path_nodes
      [blocks_of (ccm_format t n a (ccm_dec_P t C vs))] \<union> path_nodes (ccm_dec_ctrs t n C)"
    unfolding ccm_dec_ctrs_paths[OF lP] by (rule path_nodes_Cons)
  then show ?thesis
    using I1 I2 lP by (intro that[of "ccm_dec_P t C vs"]) blast+
qed

text \<open>The game @{text ccm_ctxt_tree_full} is the game in the tree world that also returns its table
  at the end. This table has at most @{text "(q + 1) \<cdot> len"} nodes (lemma
  @{text ccm_ctxt_full_reach}). Therefore the shift argument of \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close> bounds
  the probability of the flag by @{text "((q + 1) \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"} (lemma
  @{text ccm_ctxt_flag_bound}).\<close>

definition ccm_ctxt_tree_full :: "nat \<Rightarrow> (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow>
    (byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool) \<Rightarrow> (byte list, byte list) aead_forger \<Rightarrow>
    (bool \<times> (block list \<rightharpoonup> block) \<times> bool) spmf" where
  "ccm_ctxt_tree_full t V W \<A> = do {
     ((n, a, c), (U, L, Y, f)) \<leftarrow> exec_gpv (ccm_ctxt_tree_oracle t V) \<A> ({}, {}, Map.empty, False);
     if W n a c \<and> (n, a, c) \<notin> L then
       ccm_tree_dec t n a c Y f
     else return_spmf (False, Y, f)
   }"

lemma ccm_ctxt_tree_game_full:
    "ccm_ctxt_tree_game t V W \<A> = map_spmf (\<lambda>(r, Y, f). (r, f)) (ccm_ctxt_tree_full t V W \<A>)"
  unfolding ccm_ctxt_tree_game_def ccm_ctxt_tree_full_def map_bind_spmf o_def
  by (rule bind_spmf_cong[OF refl]) (auto simp: split_def)

lemma ccm_ctxt_tree_oracle_shift:
  "rel_spmf (\<lambda>(a, s1) (a', s2).
     a = a' \<and> fst s1 = fst s2 \<and> fst (snd s1) = fst (snd s2) \<and> fst (snd (snd s2)) = tree_shift
       (ccm_W t len) d (fst (snd (snd s1))))
    (exec_gpv (ccm_ctxt_tree_oracle t (ccm_admissible t len)) \<A> ({}, {}, Map.empty, False))
        (exec_gpv (ccm_ctxt_tree_oracle t (ccm_admissible t len)) \<A> ({}, {}, Map.empty, False))"
  by (rule exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. fst s1 = fst s2 \<and> fst (snd s1) = fst (snd s2) \<and>
        fst (snd (snd s2)) = tree_shift (ccm_W t len) d (fst (snd (snd s1)))"])
    (simp add: node_shift_def,
      auto simp: split_paired_all ccm_ctxt_tree_oracle_def spmf_rel_map
        intro!: rel_spmf_mono[OF tree_walks_shift[OF ccm_paths_W]])

lemma ccm_ctxt_tree_full_shift:
  "rel_spmf (\<lambda>(r1, Y1, f1) (r2, Y2, f2). r1 = r2 \<and> Y2 = tree_shift (ccm_W t len) d Y1)
    (ccm_ctxt_tree_full t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>)
        (ccm_ctxt_tree_full t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>)"
  unfolding ccm_ctxt_tree_full_def
proof (rule rel_spmf_bindI[OF ccm_ctxt_tree_oracle_shift[of t len d \<A>]])
  fix p1 p2 :: "(byte list \<times> byte list \<times> byte list) \<times> byte list set \<times>
      (byte list \<times> byte list \<times> byte list) set \<times> (block list \<rightharpoonup> block) \<times> bool"
  assume
      "(\<lambda>(a, s1) (a', s2).
         a = a' \<and> fst s1 = fst s2 \<and> fst (snd s1) = fst (snd s2) \<and> fst (snd (snd s2)) = tree_shift
           (ccm_W t len) d (fst (snd (snd s1)))) p1 p2"
  then obtain n a c U L Y f f2 where p1: "p1 = ((n, a, c), U, L, Y, f)" and p2:
      "p2 = ((n, a, c), U, L, tree_shift (ccm_W t len) d Y, f2)"
    by (cases p1; cases p2) auto
  have Wp: "\<forall>x \<in> set (ccm_paths t n a P'). ccm_W t len x" if F: "ccm_valid_forgery t len n a c" and
      l: "length P' = length c - t" for P'
  proof -
    have l': "length P' = length (drop t c)"
      using l by simp
    have "ccm_admissible t len n a P'"
      using F by (intro ccm_admissible_length[OF _ l']) (simp add: ccm_valid_forgery_def)
    then show ?thesis
      by (rule ccm_paths_W)
  qed
  show "rel_spmf (\<lambda>(r1, Y1, f1) (r2, Y2, f2). r1 = r2 \<and> Y2 = tree_shift (ccm_W t len) d Y1)
      ((\<lambda>((n, a, c), U, L, Y, f).
         if ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L then
           ccm_tree_dec t n a c Y f
         else return_spmf (False, Y, f)) p1)
      ((\<lambda>((n, a, c), U, L, Y, f).
         if ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L then
           ccm_tree_dec t n a c Y f
         else return_spmf (False, Y, f)) p2)"
  proof (cases "ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L")
    case True
    then have F: "ccm_valid_forgery t len n a c"
      by simp
    show ?thesis
      unfolding p1 p2 prod.case if_P[OF True] by (rule ccm_tree_dec_shift[OF Wp[OF F]])
  next
    case False
    show ?thesis
      unfolding p1 p2 prod.case if_not_P[OF False] by simp
  qed
qed

lemma ccm_path_nodes_W:
  assumes "ccm_admissible t len N A P" and "Q \<in> path_nodes (ccm_paths t N A P)"
  shows "Q \<noteq> [] \<and> (\<exists>y. ccm_W t len y \<and> prefix Q y)"
  using ccm_paths_W[OF assms(1)] assms(2) by (auto simp: path_nodes_def)

lemma ccm_ctxt_exec_reach:
  assumes bound: "interaction_any_bounded_by \<A> q"
    and x: "((n, a, c), (U, L, Y, f)) \<in> set_spmf
        (exec_gpv (ccm_ctxt_tree_oracle t (ccm_admissible t len)) \<A> ({}, {}, Map.empty, False))"
  shows "ccm_tree_inv t len (U, Y, f) \<and> card U \<le> q"
proof -
  have "ccm_ctxt_inv t len (U, L, Y, f)"
    using callee_invariant_on.exec_gpv_invariant[OF ccm_ctxt_inv_oracle x] ccm_ctxt_inv_init by simp
  then have I: "ccm_tree_inv t len (U, Y, f)"
    by (simp add: ccm_ctxt_inv_def)
  have cnt: "card (fst s') \<le> Suc (card (fst s))" if
      "(y, s') \<in> set_spmf (ccm_ctxt_tree_oracle t (ccm_admissible t len) s x)" for s x y s'
    using that by (cases s; cases x)
        (auto simp: ccm_ctxt_tree_oracle_def card_insert_le_Suc split: if_splits)
  have "card (fst (U, L, Y, f)) \<le> q + card (fst ({} :: byte list set, {} ::
      (byte list \<times> byte list \<times> byte list) set, Map.empty :: block list \<rightharpoonup> block, False))"
    by (rule oi_True.interaction_bounded_by'_exec_gpv_count[OF bound x]) (auto intro: cnt)
  then show ?thesis
    using I by simp
qed

lemma ccm_ctxt_full_reach:
  assumes bound: "interaction_any_bounded_by \<A> q"
    and x: "(r, Y', f') \<in> set_spmf
        (ccm_ctxt_tree_full t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>)"
  shows "tree_closed Y' \<and> finite (dom Y') \<and> card (dom Y') \<le> (q + 1) * len \<and>
      (\<forall>Q \<in> dom Y'. Q \<noteq> [] \<and> (\<exists>y. ccm_W t len y \<and> prefix Q y)) \<and> (f' \<longrightarrow> tree_coll Y')"
proof -
  obtain n a c U L Y f where e: "((n, a, c), (U, L, Y, f)) \<in> set_spmf
      (exec_gpv (ccm_ctxt_tree_oracle t (ccm_admissible t len)) \<A> ({}, {}, Map.empty, False))"
    and d: "(r, Y', f') \<in> set_spmf (if ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L then
        ccm_tree_dec t n a c Y f
      else return_spmf (False, Y, f))"
    using x by (auto simp: ccm_ctxt_tree_full_def)
  note R = ccm_ctxt_exec_reach[OF bound e]
  have finU: "finite U" and closed: "tree_closed Y" and fin: "finite (dom Y)" and card:
      "card (dom Y) \<le> len * card U"
    and nodes: "\<forall>Q \<in> dom Y. \<exists>N A P. N \<in> U \<and> ccm_admissible t len N A P \<and> Q \<in> path_nodes
        (ccm_paths t N A P)"
    and coll: "f \<longrightarrow> tree_coll Y" and U: "card U \<le> q"
    using R by (simp_all add: ccm_tree_inv_def)
  have good: "Q \<noteq> [] \<and> (\<exists>y. ccm_W t len y \<and> prefix Q y)" if "Q \<in> dom Y" for Q
    using nodes that ccm_path_nodes_W by blast
  have "len * card U \<le> q * len"
    using U by simp
  then have cardY: "card (dom Y) \<le> q * len"
    using card by linarith
  show ?thesis
  proof (cases "ccm_valid_forgery t len n a c \<and> (n, a, c) \<notin> L")
    case False
    then have Yf: "Y' = Y" "f' = f"
      using d unfolding if_not_P[OF False] by simp_all
    have "card (dom Y) \<le> (q + 1) * len"
      using cardY by simp
    then show ?thesis
      unfolding Yf using closed fin good coll by blast
  next
    case True
    have d': "(r, Y', f') \<in> set_spmf (ccm_tree_dec t n a c Y f)"
      using d unfolding if_P[OF True] .
    obtain P' where lP: "length P' = length c - t" and closed': "tree_closed Y'"
      and dom': "dom Y' \<subseteq> dom Y \<union> path_nodes (ccm_paths t n a P')" and coll':
          "(f \<longrightarrow> tree_coll Y) \<longrightarrow> f' \<longrightarrow> tree_coll Y'"
      by (rule ccm_tree_dec_nodes[OF d' closed])
    have l': "length P' = length (drop t c)"
      using lP by simp
    have adm: "ccm_admissible t len n a P'"
      using True by (intro ccm_admissible_length[OF _ l']) (simp add: ccm_valid_forgery_def)
    note PN = finite_card_path_nodes[of "ccm_paths t n a P'"]
    have fin': "finite (dom Y')"
      using dom' fin PN by (meson finite_UnI finite_subset)
    have "card (dom Y') \<le> card (dom Y \<union> path_nodes (ccm_paths t n a P'))"
      using dom' fin PN by (intro card_mono) auto
    also have "\<dots> \<le> card (dom Y) + card (path_nodes (ccm_paths t n a P'))"
      by (rule card_Un_le)
    also have "\<dots> \<le> q * len + len"
      using cardY PN ccm_paths_cost[OF adm] by linarith
    finally have card': "card (dom Y') \<le> (q + 1) * len"
      by simp
    have good': "Q \<noteq> [] \<and> (\<exists>y. ccm_W t len y \<and> prefix Q y)" if "Q \<in> dom Y'" for Q
      using that dom' good ccm_path_nodes_W[OF adm] by blast
    show ?thesis
      using closed' fin' card' good' coll' coll by blast
  qed
qed

lemma ccm_ctxt_flag_bound:
  assumes bound: "interaction_any_bounded_by \<A> q"
  shows "spmf
      (map_spmf snd (ccm_ctxt_tree_game t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>))
      True \<le> real ((q + 1) * len) ^ 2 / 2 ^ 129"
proof -
  let ?G = "ccm_ctxt_tree_full t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>"
  let ?W = "ccm_W t len"
  have reach: "tree_closed (fst (snd x)) \<and> finite (dom (fst (snd x))) \<and> card (dom (fst (snd x))) \<le>
      (q + 1) * len \<and> (\<forall>Q \<in> dom (fst (snd x)). Q \<noteq> [] \<and> (\<exists>y. ?W y \<and> prefix Q y))"
    and flag: "snd (snd x) \<longrightarrow> tree_coll (fst (snd x))" if x: "x \<in> set_spmf ?G" for x
  proof -
    obtain r Y' f' where xs: "x = (r, Y', f')"
      by (cases x)
    note R = ccm_ctxt_full_reach[OF bound x[unfolded xs]]
    show "tree_closed (fst (snd x)) \<and> finite (dom (fst (snd x))) \<and> card (dom (fst (snd x))) \<le>
        (q + 1) * len \<and> (\<forall>Q \<in> dom (fst (snd x)). Q \<noteq> [] \<and> (\<exists>y. ?W y \<and> prefix Q y))"
      using R by (simp add: xs)
    show "snd (snd x) \<longrightarrow> tree_coll (fst (snd x))"
      using R by (simp add: xs)
  qed
  have shift: "map_spmf (\<lambda>x. tree_coll (tree_shift ?W d (fst (snd x)))) ?G = map_spmf
      (\<lambda>x. tree_coll (fst (snd x))) ?G" for d
    unfolding spmf_rel_eq[symmetric] spmf_rel_map by
        (rule rel_spmf_mono[OF ccm_ctxt_tree_full_shift[of t len d \<A>]]) auto
  have "spmf
      (map_spmf snd (ccm_ctxt_tree_game t (ccm_admissible t len) (ccm_valid_forgery t len) \<A>))
      True = measure (measure_spmf ?G) {x. snd (snd x)}"
    by (simp add: ccm_ctxt_tree_game_full spmf.map_comp o_def split_def spmf_conv_measure_spmf
        measure_map_spmf vimage_def)
  also have "\<dots> \<le> measure (measure_spmf ?G) {x. tree_coll (fst (snd x))}"
  by (rule measure_spmf_mono_support) (use flag in auto)
  also have "\<dots> = spmf (map_spmf (\<lambda>x. tree_coll (fst (snd x))) ?G) True"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  also have "\<dots> \<le> real ((q + 1) * len) ^ 2 / 2 ^ 129"
    by (rule coll_bound_shift[OF shift reach]) (use ccm_W_len ccm_W_prefix_free in blast)+
  finally show ?thesis .
qed


subsubsection \<open>CCM is INT-CTXT\<close>

text \<open>\<^latex>\<open>\label{sec:ccm-ctxt}\<close>With the cipher, the reduction plays the
  \<^latex>\<open>\texttt{INT-CTXT}\<close> game. For the next steps, the proof replaces the predicate of the
  forgery by @{text ccm_valid_forgery} (@{thm [source] ccm_ctxt_reduction_valid_forgery}). This
  predicate implies valid parameters.

  With a random function, the reduction plays the game that has the tree as ghost state
  (@{thm [source] ccm_ctxt_rf_ro}). Until a collision, that game agrees with the tree world
  (@{thm [source] ccm_ctxt_coupling}). In the
  tree world, a forgery passes the tag check with probability at most @{text "1/2\<^sup>8\<^sup>t"}
  (@{thm [source] ccm_ctxt_forge_bound}). A collision among the at most @{text "(q + 1) \<cdot> len"}
  nodes has probability at most \<^latex>\<open>\mbox{\<close>@{text "((q + 1) \<cdot> len)\<^sup>2/2\<^sup>1\<^sup>2\<^sup>9"}\<^latex>\<open>}\<close>
  (@{thm [source] ccm_ctxt_flag_bound}).\<close>

theorem ccm_int_ctxt:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "aead_int_ctxt_advantage (\<C>\<C>\<M> t) (ccm_admissible t len) (ccm_forgery_ok t len) \<A>
    \<le> cipher_prf.advantage (aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t)
        (ccm_admissible t len) (ccm_forgery_ok t len) \<A>)
      + ((q + 1) * len)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ (8 * t)"
proof -
  let ?V = "ccm_admissible t len"
  let ?W = "ccm_forgery_ok t len"
  let ?W' = "ccm_valid_forgery t len"
  let ?R = "aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) ?V ?W \<A>"
  let ?R' = "aead_ctxt_reduction (ccm_encrypt_gpv t) (ccm_decrypt_gpv t) ?V ?W' \<A>"
  let ?RO = "ccm_ctxt_ro_game t ?V ?W' \<A>"
  let ?TR = "ccm_ctxt_tree_game t ?V ?W' \<A>"
  note rel = ccm_ctxt_coupling[OF assms(2), of t ?V ?W']
  have red: "?R = ?R'"
    by (rule ccm_ctxt_reduction_valid_forgery)
  have valid: "\<And>n a c. ?W' n a c \<Longrightarrow> ccm_valid t n a (drop t c)"
    by (simp add: ccm_valid_forgery_def ccm_admissible_def)
  have g1: "spmf (cipher_prf.game_1 ?R) True = measure (measure_spmf ?RO) {x. fst x}"
    by (simp add: red aead_ctxt_game_1 ccm_ctxt_rf_ro[OF valid] spmf_conv_measure_spmf
        measure_map_spmf vimage_def)
  have trf: "measure (measure_spmf ?TR) {x. fst x} \<le> 1 / 2 ^ (8 * t)"
    using ccm_ctxt_forge_bound[of t len \<A>] by
        (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  have trs0: "measure (measure_spmf ?TR) {x. snd x} \<le> real ((q + 1) * len) ^ 2 / 2 ^ 129"
    using ccm_ctxt_flag_bound[OF assms(1), of t len] by
        (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def)
  have e: "real ((q + 1) * len) = (real q + 1) * real len"
    by (simp only: of_nat_mult of_nat_add of_nat_1)
  have trs: "measure (measure_spmf ?TR) {x. snd x} \<le> ((real q + 1) * real len) ^ 2 / 2 ^ 129"
    using trs0 unfolding e .
  have bad: "measure (measure_spmf ?RO) {x. snd x} \<le> ((real q + 1) * real len) ^ 2 / 2 ^ 129"
    using fundamental_lemma_bad[OF rel] trs by simp
  have gap: "measure (measure_spmf ?RO) {x. fst x} \<le>
      1 / 2 ^ (8 * t) + ((real q + 1) * real len) ^ 2 / 2 ^ 129"
    using fundamental_lemma[OF rel] bad trf by linarith
  have adv: "cipher_prf.advantage ?R =
      \<bar>aead_int_ctxt_advantage (\<C>\<C>\<M> t) ?V ?W \<A> - spmf (cipher_prf.game_1 ?R) True\<bar>"
    by (simp add: cipher_prf.advantage_def
        aead_ctxt_game_0[OF exec_prf_ccm_encrypt exec_prf_ccm_decrypt]
        aead_int_ctxt_advantage_def)
  show ?thesis
    using adv g1 gap by linarith
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_CCM_Security\<close>\<close>
