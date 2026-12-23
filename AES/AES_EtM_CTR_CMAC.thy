subsection \<open>Encrypt-then-MAC with CTR and CMAC\<close>

text \<open>\<^latex>\<open>\label{sec:etm-ctr-cmac}\<close>This subsection instantiates the Encrypt-then-MAC
  composition of \<^latex>\<open>Section~\ref{sec:etm}\<close> with two modes of this document. The
  confidentiality mode is \<^latex>\<open>\texttt{CTR}\<close> with a random counter block. The MAC is
  \<^latex>\<open>\texttt{CMAC}\<close>. The two modes have independent keys.

  The MAC of the composition takes a pair of an initial value and a ciphertext.
  \<^latex>\<open>\texttt{CMAC}\<close> takes a byte string. Therefore the composition applies
  \<^latex>\<open>\texttt{CMAC}\<close> to an encoding of the pair. The encoding is the bytes of the counter
  block, followed by the bytes of the ciphertext blocks. It is injective, because every block
  has 16 bytes. A MAC behind an injective encoding is as unforgeable as the MAC itself (lemma
  @{text upf_advantage_mac_encode} in \<^latex>\<open>Section~\ref{sec:mac-notions}\<close>).

  The theorem @{text ctr_cmac_ind_cca} bounds the \<^latex>\<open>\texttt{IND-CCA}\<close> advantage in the game
  of the library. It combines @{text etm_ind_cca_upf} with @{text ctr_ind_cpa} and
  @{text cmac_upf}. The challenge messages have @{text n} blocks. The encoding of a ciphertext
  of @{text n} blocks has @{text "n + 1"} blocks. Therefore the theorem for
  \<^latex>\<open>\texttt{CMAC}\<close> applies with the length @{text "n + 1"}.

  In @{text ctr_cmac_ind_cca}, the number @{text "q\<^sub>v"} of decryption queries multiplies the whole
  bound of @{text cmac_upf}. The theorem @{text ctr_cmac_ind_cca_direct} avoids this. It reduces
  the decryption queries to the game with several attempts of
  \<^latex>\<open>Section~\ref{sec:mac-attempts}\<close> and uses @{text cmac_upfs_direct}. In its bound,
  @{text "q\<^sub>v"} multiplies only the probability to guess a tag.\<close>

theory AES_EtM_CTR_CMAC
  imports AES_Library_Notions AES_CMAC_PRF AES_MAC_Attempts
begin \<comment> \<open>begin-theory \<open>AES_EtM_CTR_CMAC\<close>\<close>

definition etm_bytes :: "block \<times> block list \<Rightarrow> byte list" where
  "etm_bytes = (\<lambda>(iv, c). concat (map bytes_of_block (iv # c)))"

lemma length_etm_bytes: "length (etm_bytes (iv, c)) = 16 * (length c + 1)"
  unfolding etm_bytes_def prod.case length_concat_bytes by simp

lemma inj_etm_bytes: "inj etm_bytes"
proof (rule injI)
  have block: "a = b" if "bytes_of_block a = bytes_of_block b" for a b
    using arg_cong[OF that, of "of_bytes :: byte list \<Rightarrow> block"]
    by (simp add: of_bytes_bytes_of_block)
  have blocks: "xs = ys"
    if "concat (map bytes_of_block xs) = concat (map bytes_of_block ys)" for xs ys
    using that
  proof (induct xs arbitrary: ys)
    case Nil
    then show ?case
      using arg_cong[OF Nil, of length] by (simp add: length_concat_bytes)
  next
    case (Cons x xs)
    have "length (concat (map bytes_of_block (x # xs))) = length (concat (map bytes_of_block ys))"
      using Cons.prems by (rule arg_cong)
    then have "Suc (length xs) = length ys"
      unfolding length_concat_bytes by simp
    then obtain y ys' where ys: "ys = y # ys'"
      by (cases ys) simp_all
    with Cons.prems have "bytes_of_block x = bytes_of_block y"
      and "concat (map bytes_of_block xs) = concat (map bytes_of_block ys')"
      by simp_all
    then show ?case
      using ys block Cons.hyps by blast
  qed
  fix p p' :: "block \<times> block list"
  assume "etm_bytes p = etm_bytes p'"
  then have "fst p # snd p = fst p' # snd p'"
    by (intro blocks) (simp add: etm_bytes_def split_def)
  then show "p = p'"
    by (simp add: prod_eq_iff)
qed

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

text \<open>The adversary makes at most @{text q} encryption queries and at most @{text "q\<^sub>v"}
  decryption queries. The decryption of the composition rejects a ciphertext of more than
  @{text n} blocks. The first two terms of the bound are the terms of @{text ctr_ind_cpa}. The
  factor @{text "q\<^sub>v"} multiplies the terms of @{text cmac_upf} for @{text q} messages of at most
  @{text "n + 1"} blocks. The assumption @{text "n \<le> 2\<^sup>1\<^sup>2\<^sup>8"} is the assumption of
  @{text ctr_ind_cpa}.\<close>

theorem ctr_cmac_ind_cca:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "n \<le> 2 ^ 128"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen)
      (etm_rand_encrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>))
      (etm_checked_decrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (\<lambda>(iv, c). length c \<le> n))
      (\<lambda>m. length m = n) \<A>
    \<le> cipher_prf.advantage
          (cpa_reduction ctr_gpv n
            (etm_cpa_reduction (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (etm_cca_cpa_reduction n \<A>)))
      + n * q\<^sup>2 / 2 ^ 128
      + qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
            (upf_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
              (encode_forger etm_bytes
                (etm_upf_reduction \<C>\<T>\<R> n (etm_cca_ctxt_reduction n qv \<A>)))))
        + ((q + 1) * (n + 1) + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
proof -
  let ?T = "mac_encode etm_bytes \<C>\<M>\<A>\<C>"
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * (n + 1)"
  let ?A1 = "etm_cpa_reduction ?T (etm_cca_cpa_reduction n \<A>)"
  let ?R = "etm_upf_reduction \<C>\<T>\<R> n (etm_cca_ctxt_reduction n qv \<A>)"
  have len: "length (ctr_crypt E c0 xs) = length xs" for E :: "block \<Rightarrow> block" and c0 xs
    by (induct xs arbitrary: c0) simp_all
  have adm: "case (iv, mode_encrypt \<C>\<T>\<R> (cipher k) iv m) of (iv, c) \<Rightarrow> length c \<le> n"
    if "length m \<le> n" for k iv m
    using that by (simp add: ctr_def len)
  note cca = etm_ind_cca_upf[where M = "\<C>\<T>\<R>" and T = ?T and V = "\<lambda>(iv, c). length c \<le> n",
      OF adm assms(2,3)]
  note cpa = ctr_ind_cpa[OF etm_cpa_reduction_bounded[where T = ?T,
        OF interaction_bounded_by_etm_cca_cpa_reduction[OF assms(1)]]
      etm_cpa_reduction_lossless[OF lossless_etm_cca_cpa_reduction[where n = n,
          OF assms(3)]] assms(4)]
  have V: "(\<lambda>(iv, c). length c \<le> n) = (\<lambda>x. ?V (etm_bytes x))"
    by (auto simp: fun_eq_iff length_etm_bytes)
  have mac: "qv * upf_advantage ?T (\<lambda>(iv, c). length c \<le> n) ?R
      \<le> qv * (cipher_prf.advantage
            (cmac_reduction ?V (upf_reduction ?V (encode_forger etm_bytes ?R)))
          + ((real q + 1) * (real n + 1) + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128)"
  proof (rule mult_qv_le)
    assume qv: "0 < qv"
    note bounded = encode_forger_bounded[where f = etm_bytes, OF etm_upf_reduction_bounded[
          where M = "\<C>\<T>\<R>" and len = n, OF interaction_bounded_by_etm_cca_ctxt_reduction[
            where n = n and qv = qv, OF assms(1)]]]
    note lossless = encode_forger_lossless[where f = etm_bytes, OF etm_upf_reduction_lossless[
          where M = "\<C>\<T>\<R>" and len = n,
          OF lossless_etm_cca_ctxt_reduction[where n = n, OF assms(3) qv]]]
    have "0 < n + 1"
      by simp
    note cmac = cmac_upf[OF this bounded lossless]
    show "upf_advantage ?T (\<lambda>(iv, c). length c \<le> n) ?R
      \<le> cipher_prf.advantage
            (cmac_reduction ?V (upf_reduction ?V (encode_forger etm_bytes ?R)))
          + ((real q + 1) * (real n + 1) + 1)\<^sup>2 / 2 ^ 129 + 1 / 2 ^ 128"
      unfolding V upf_advantage_mac_encode[OF inj_etm_bytes, where T = "\<C>\<M>\<A>\<C>" and V = ?V]
      using cmac by (simp add: algebra_simps)
  qed
  show ?thesis
    by (rule order_trans[OF cca add_mono[OF cpa mac]])
qed

text \<open>The direct bound needs a reduction from the composition with several forgery attempts to
  the MAC with several attempts. The reduction @{text etm_upfs_reduction} encrypts with its own
  key of the mode, as @{text etm_upf_reduction} does. It asks its tag oracle for the tag of each
  ciphertext. It submits each decryption query of the adversary as a forgery attempt. The
  function @{text f} encodes the pair of an initial value and a ciphertext as an input of the
  MAC.\<close>

definition etm_upfs_callee :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow>
    ('iv \<times> block list \<Rightarrow> 'm) \<Rightarrow> 'key \<Rightarrow> unit \<Rightarrow> block list + 'iv \<times> block list \<times> 't \<Rightarrow>
    ((('iv \<times> block list \<times> 't) option + unit) \<times> unit, 'm + 'm \<times> 't, 't option + unit) gpv" where
  "etm_upfs_callee M len f ke = (\<lambda>s q. case q of
     Inl m \<Rightarrow> if length m \<le> len then do {
         iv \<leftarrow> lift_spmf (spmf_of_set UNIV);
         let c = mode_encrypt M (cipher ke) iv m;
         r \<leftarrow> Pause (Inl (f (iv, c))) Done;
         Done (Inl (case r of Inl t \<Rightarrow> map_option (\<lambda>tag. (iv, c, tag)) t | Inr _ \<Rightarrow> None), s)
       } else Done (Inl None, s)
   | Inr (iv, c, tag) \<Rightarrow> Pause (Inr (f (iv, c), tag)) (\<lambda>_. Done (Inr (), s)))"

definition etm_upfs_reduction :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow>
    ('iv \<times> block list \<Rightarrow> 'm) \<Rightarrow>
    (unit, block list + 'iv \<times> block list \<times> 't, ('iv \<times> block list \<times> 't) option + unit) gpv \<Rightarrow>
    ('m, 't) mac_multi_forger" where
  "etm_upfs_reduction M len f \<A> = do {
     ke \<leftarrow> lift_spmf key_gen;
     _ \<leftarrow> inline (etm_upfs_callee M len f ke) \<A> ();
     Done ()
   }"

text \<open>Each query of the adversary gives at most one query of the reduction, of the same kind.
  Therefore the reduction keeps both bounds of the adversary. It terminates if the adversary
  terminates.\<close>

lemma etm_upfs_reduction_bounded:
  assumes "interaction_bounded_by (Q \<circ> isl) \<A> q"
  shows "interaction_bounded_by (Q \<circ> isl) (etm_upfs_reduction M len f \<A>) q"
  unfolding etm_upfs_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix ke
  have inl: "interaction_bounded_by (Q \<circ> isl) (inline (etm_upfs_callee M len f ke) \<A> ()) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms])
      (auto simp add: etm_upfs_callee_def Let_def split: sum.split)
  show "interaction_bounded_by (Q \<circ> isl)
      (inline (etm_upfs_callee M len f ke) \<A> () \<bind> (\<lambda>_. Done ())) q"
    using bounded_bind_Done[OF inl] by simp
qed

lemma etm_upfs_reduction_lossless:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (etm_upfs_reduction M len f \<A>)"
  unfolding etm_upfs_reduction_def
proof (rule gen_lossless_bind_gpvI)
  show "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (lift_spmf key_gen)"
    by (simp add: lossless_key_gen)
next
  fix ke
  have inl: "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (inline (etm_upfs_callee M len f ke) \<A> ())"
    by (rule lossless_inline[where \<I> = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full" and \<I>' = "\<I>_full \<oplus>\<^sub>\<I> \<I>_full",
          OF assms])
      (auto simp add: etm_upfs_callee_def Let_def split: sum.split if_splits
        intro!: lossless_bind_gpvI)
  show "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full)
      (inline (etm_upfs_callee M len f ke) \<A> () \<bind> (\<lambda>_. Done ()))"
    by (rule gen_lossless_bind_gpvI[OF inl]) simp
qed

text \<open>The next lemmas compare the game of the composition with the game @{text upfs_game}
  against the reduction, for fixed keys. The state of the reduction holds the encodings of the
  pairs that it asked for. They are the encodings of the pairs of the answers of the encryption
  oracle. Each answer has the correct tag of its pair. For this, the mode must produce only
  ciphertexts whose encodings satisfy @{text V}.

  Let an attempt have the correct tag. If the reduction asked for its pair, then the attempt is an
  answer of the encryption oracle, because the encoding is injective. Then neither game counts the
  attempt. Thus an attempt is valid in the composition exactly if it is valid in
  @{text upfs_game}.\<close>

lemma etm_forgery_attempts: "forgery_attempts (etm_enc_oracle M T len)"
  by unfold_locales (simp add: etm_enc_oracle_def)

lemma etm_upfs_attempt:
  assumes inj: "inj f"
    and L': "L' = (\<lambda>(iv, c, t). f (iv, c)) ` L"
    and tags: "\<forall>(iv, c, t) \<in> L. t = mac_tag T (cipher km) (f (iv, c))"
  shows "(etm_open M (mac_encode f T) (\<lambda>x. V (f x)) (ke, km) L (iv, c, tag) \<noteq> None) =
    (V (f (iv, c)) \<and> f (iv, c) \<notin> L' \<and> mac_tag T (cipher km) (f (iv, c)) = tag)"
proof -
  have "f (iv, c) \<in> L' \<longleftrightarrow> (\<exists>t. (iv, c, t) \<in> L)"
    using inj unfolding L' by (auto simp: image_iff inj_eq split: prod.splits)
  moreover have "(iv, c, t) \<in> L \<Longrightarrow> t = mac_tag T (cipher km) (f (iv, c))" for t
    using tags by auto
  ultimately show ?thesis
    by (auto simp: etm_open_def etm_checked_decrypt_def etm_decrypt_def mac_encode_def)
qed

lemma etm_upfs_enc:
  assumes enc: "\<And>k iv m. length m \<le> len \<Longrightarrow> V (f (iv, mode_encrypt M (cipher k) iv m))"
    and L': "L' = (\<lambda>(iv, c, t). f (iv, c)) ` L"
    and tags: "\<forall>(iv, c, t) \<in> L. t = mac_tag T (cipher km) (f (iv, c))"
  shows "rel_spmf (\<lambda>(a, (w1, L1)) (b, (s, (w2, L2))). a = b \<and> w1 = w2 \<and>
        L2 = (\<lambda>(iv, c, t). f (iv, c)) ` L1 \<and>
        (\<forall>(iv, c, t) \<in> L1. t = mac_tag T (cipher km) (f (iv, c))))
      (forgery_attempts.verify_oracle (etm_enc_oracle M (mac_encode f T) len)
          (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) (ke, km) (w, L) (Inl m))
      (map_spmf (\<lambda>((x, s), s'). (x, s, s'))
          (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke () (Inl m)) (w, L')))"
  using tags
  by (auto simp: forgery_attempts.verify_oracle_def[OF etm_forgery_attempts] etm_upfs_callee_def
      upfs_oracle_def etm_enc_oracle_def etm_encrypt_def mac_encode_def Let_def exec_gpv_bind
      map_spmf_conv_bind_spmf L' enc intro!: rel_spmf_bind_reflI)

lemma etm_upfs_sim:
  assumes enc: "\<And>k iv m. length m \<le> len \<Longrightarrow> V (f (iv, mode_encrypt M (cipher k) iv m))"
    and inj: "inj f"
  shows "rel_spmf (\<lambda>(a, (w1, L1)) (b, (s, (w2, L2))). w1 = w2)
    (exec_gpv (forgery_attempts.verify_oracle (etm_enc_oracle M (mac_encode f T) len)
        (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) (ke, km)) \<A> (False, {}))
    (exec_gpv (\<lambda>(s, s') y. map_spmf (\<lambda>((x, s), s'). (x, s, s'))
        (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke s y) s')) \<A> ((), (False, {})))"
proof -
  let ?X = "\<lambda>(w1 :: bool, L1) (s :: unit, (w2, L2)). w1 = w2 \<and>
    L2 = (\<lambda>(iv, c, t). f (iv, c)) ` L1 \<and> (\<forall>(iv, c, t) \<in> L1. t = mac_tag T (cipher km) (f (iv, c)))"
  have "rel_spmf (\<lambda>(a, s1) (b, s2). a = b \<and> ?X s1 s2)
    (exec_gpv (forgery_attempts.verify_oracle (etm_enc_oracle M (mac_encode f T) len)
        (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) (ke, km)) \<A> (False, {}))
    (exec_gpv (\<lambda>(s, s') y. map_spmf (\<lambda>((x, s), s'). (x, s, s'))
        (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke s y) s')) \<A> ((), (False, {})))"
  proof (rule exec_gpv_oracle_bisim')
    show "?X (False, {}) ((), (False, {}))"
      by simp
    fix s1 s2 q
    assume X: "?X s1 s2"
    obtain w L where s1: "s1 = (w, L)"
      by (cases s1)
    obtain L' where s2: "s2 = ((), (w, L'))" and L': "L' = (\<lambda>(iv, c, t). f (iv, c)) ` L"
      and tags: "\<forall>(iv, c, t) \<in> L. t = mac_tag T (cipher km) (f (iv, c))"
      using X unfolding s1 by (cases s2) auto
    have "rel_spmf (\<lambda>(a, (w1, L1)) (b, (s, (w2, L2))). a = b \<and> w1 = w2 \<and>
        L2 = (\<lambda>(iv, c, t). f (iv, c)) ` L1 \<and>
        (\<forall>(iv, c, t) \<in> L1. t = mac_tag T (cipher km) (f (iv, c))))
      (forgery_attempts.verify_oracle (etm_enc_oracle M (mac_encode f T) len)
          (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) (ke, km) (w, L) q)
      (map_spmf (\<lambda>((x, s), s'). (x, s, s'))
          (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke () q) (w, L')))"
    proof (cases q)
      case (Inl m)
      show ?thesis
        unfolding Inl by (rule etm_upfs_enc[OF _ L' tags]) (use enc in blast)
    next
      case (Inr d)
      obtain iv c tag where d: "d = (iv, c, tag)"
        by (cases d)
      have eq: "(etm_open M (mac_encode f T) (\<lambda>x. V (f x)) (ke, km) L (iv, c, tag) \<noteq> None) =
          (V (f (iv, c)) \<and> f (iv, c) \<notin> L' \<and> mac_tag T (cipher km) (f (iv, c)) = tag)"
        by (rule etm_upfs_attempt[OF inj L' tags])
      show ?thesis
        using tags unfolding Inr d
        by (simp add: forgery_attempts.verify_oracle_def[OF etm_forgery_attempts]
            etm_upfs_callee_def upfs_oracle_def eq[unfolded L' not_None_eq] L')
    qed
    then show "rel_spmf (\<lambda>(a, s1) (b, s2). a = b \<and> ?X s1 s2)
        (forgery_attempts.verify_oracle (etm_enc_oracle M (mac_encode f T) len)
          (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) (ke, km) s1 q)
        ((\<lambda>(s, s') y. map_spmf (\<lambda>((x, s), s'). (x, s, s'))
          (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke s y) s')) s2 q)"
      unfolding s1 s2 case_prod_conv by (rule rel_spmf_mono) auto
  qed
  then show ?thesis
    by (rule rel_spmf_mono) auto
qed

text \<open>The game @{text upfs_game} against the reduction samples the key of the MAC first, and the
  reduction then samples the key of the mode. The next lemma states the two samplings in the
  order of the composition.\<close>

lemma etm_upfs_game_eq:
  "upfs_game T V (etm_upfs_reduction M len f \<A>) = bind_spmf key_gen (\<lambda>ke. bind_spmf key_gen (\<lambda>km.
     map_spmf (\<lambda>(_, (s, (w, _))). w)
       (exec_gpv (\<lambda>(s, s') y. map_spmf (\<lambda>((x, s), s'). (x, s, s'))
         (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke s y) s')) \<A>
         ((), (False, {})))))"
proof -
  have "upfs_game T V (etm_upfs_reduction M len f \<A>) = bind_spmf key_gen (\<lambda>km.
      bind_spmf key_gen (\<lambda>ke. map_spmf (\<lambda>(_, (s, (w, _))). w)
        (exec_gpv (\<lambda>(s, s') y. map_spmf (\<lambda>((x, s), s'). (x, s, s'))
          (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke s y) s')) \<A>
          ((), (False, {})))))"
    by (simp add: upfs_game_def etm_upfs_reduction_def exec_gpv_bind exec_gpv_inline split_def
        o_def map_spmf_conv_bind_spmf)
  then show ?thesis
    by (rule trans[OF _ bind_commute_spmf])
qed

text \<open>Let the encoding be injective, and let the mode produce only ciphertexts whose encodings
  satisfy @{text V}. Then the advantage of an adversary with several forgery attempts against the
  composition equals the advantage of the reduction against the MAC with several attempts. The
  theorem holds for every mode and every MAC.\<close>

theorem etm_int_ctxts:
  assumes enc: "\<And>k iv m. length m \<le> len \<Longrightarrow> V (f (iv, mode_encrypt M (cipher k) iv m))"
    and inj: "inj f"
  shows "etm_int_ctxts_advantage M (mac_encode f T) (\<lambda>x. V (f x)) len \<A>
    = upfs_advantage T V (etm_upfs_reduction M len f \<A>)"
proof -
  let ?O1 = "\<lambda>ke km. forgery_attempts.verify_oracle (etm_enc_oracle M (mac_encode f T) len)
    (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) (ke, km)"
  let ?O2 = "\<lambda>ke km. \<lambda>(s, s') y. map_spmf (\<lambda>((x, s), s'). (x, s, s'))
    (exec_gpv (upfs_oracle T V km) (etm_upfs_callee M len f ke s y) s')"
  have k: "rel_spmf (=) (map_spmf (\<lambda>(_, (w, _)). w) (exec_gpv (?O1 ke km) \<A> (False, {})))
      (map_spmf (\<lambda>(_, (s, (w, _))). w) (exec_gpv (?O2 ke km) \<A> ((), (False, {}))))" for ke km
    unfolding spmf_rel_map
    by (rule rel_spmf_mono[OF etm_upfs_sim[where M = M and V = V and f = f and len = len
          and T = T, OF enc inj]]) auto
  have g: "forgery_attempts.ctxts_game (pair_spmf key_gen key_gen)
      (etm_enc_oracle M (mac_encode f T) len) (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) {} \<A>
    = bind_spmf key_gen (\<lambda>ke. bind_spmf key_gen (\<lambda>km.
        map_spmf (\<lambda>(_, (w, _)). w) (exec_gpv (?O1 ke km) \<A> (False, {}))))"
    by (simp add: forgery_attempts.ctxts_game_def[OF etm_forgery_attempts] pair_spmf_alt_def
        map_spmf_conv_bind_spmf split_def)
  have "rel_spmf (=)
      (forgery_attempts.ctxts_game (pair_spmf key_gen key_gen)
        (etm_enc_oracle M (mac_encode f T) len) (etm_open M (mac_encode f T) (\<lambda>x. V (f x))) {} \<A>)
      (upfs_game T V (etm_upfs_reduction M len f \<A>))"
    unfolding g etm_upfs_game_eq by (intro rel_spmf_bind_reflI k)
  then show ?thesis
    by (simp add: etm_int_ctxts_advantage_def upfs_advantage_def spmf_rel_eq)
qed

text \<open>The direct bound for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> combines
  @{text etm_ind_cca_ctxts}, @{text etm_int_ctxts} and @{text cmac_upfs_direct}. The first two
  terms are the terms of @{text ctr_cmac_ind_cca}. The reduction against \<^latex>\<open>\texttt{CMAC}\<close>
  makes at most @{text "q + q\<^sub>v"} queries of at most @{text "n + 1"} blocks. The number
  @{text "q\<^sub>v"} multiplies only the term @{text "1 / 2 ^ 128"}.\<close>

theorem ctr_cmac_ind_cca_direct:
  assumes "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "n \<le> 2 ^ 128"
  shows "ind_cca.advantage (pair_spmf key_gen key_gen)
      (etm_rand_encrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>))
      (etm_checked_decrypt \<C>\<T>\<R> (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (\<lambda>(iv, c). length c \<le> n))
      (\<lambda>m. length m = n) \<A>
    \<le> cipher_prf.advantage
          (cpa_reduction ctr_gpv n
            (etm_cpa_reduction (mac_encode etm_bytes \<C>\<M>\<A>\<C>) (etm_cca_cpa_reduction n \<A>)))
      + n * q\<^sup>2 / 2 ^ 128
      + cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
            (upfs_prf_reduction (\<lambda>m. length m \<le> 16 * (n + 1))
              (etm_upfs_reduction \<C>\<T>\<R> n etm_bytes (etm_cca_ctxts_reduction n \<A>))))
      + ((q + qv) * (n + 1) + 1)\<^sup>2 / 2 ^ 129 + qv / 2 ^ 128"
proof -
  let ?T = "mac_encode etm_bytes \<C>\<M>\<A>\<C>"
  let ?V = "\<lambda>m :: byte list. length m \<le> 16 * (n + 1)"
  let ?R = "etm_upfs_reduction \<C>\<T>\<R> n etm_bytes (etm_cca_ctxts_reduction n \<A>)"
  have len: "length (ctr_crypt E c0 xs) = length xs" for E :: "block \<Rightarrow> block" and c0 xs
    by (induct xs arbitrary: c0) simp_all
  have adm: "?V (etm_bytes (iv, mode_encrypt \<C>\<T>\<R> (cipher k) iv m))" if "length m \<le> n"
    for k iv m
    using that by (simp add: length_etm_bytes ctr_def len)
  have V: "(\<lambda>(iv, c). length c \<le> n) = (\<lambda>x. ?V (etm_bytes x))"
    by (auto simp: fun_eq_iff length_etm_bytes)
  note cca = etm_ind_cca_ctxts[where M = "\<C>\<T>\<R>" and T = ?T and V = "\<lambda>(iv, c). length c \<le> n"
      and n = n, OF assms(3)]
  have ctxts: "etm_int_ctxts_advantage \<C>\<T>\<R> ?T (\<lambda>(iv, c). length c \<le> n) n
      (etm_cca_ctxts_reduction n \<A>) = upfs_advantage \<C>\<M>\<A>\<C> ?V ?R"
    unfolding V by (rule etm_int_ctxts[where V = ?V and f = etm_bytes and M = "\<C>\<T>\<R>" and len = n,
        OF adm inj_etm_bytes])
  have cpa: "etm_ind_cpa_advantage \<C>\<T>\<R> ?T n (etm_cca_cpa_reduction n \<A>)
    \<le> cipher_prf.advantage
        (cpa_reduction ctr_gpv n (etm_cpa_reduction ?T (etm_cca_cpa_reduction n \<A>)))
      + real n * real q ^ 2 / 2 ^ 128"
    unfolding etm_ind_cpa
    by (rule ctr_ind_cpa[OF etm_cpa_reduction_bounded[where T = ?T,
        OF interaction_bounded_by_etm_cca_cpa_reduction[OF assms(1)]]
      etm_cpa_reduction_lossless[OF lossless_etm_cca_cpa_reduction[where n = n, OF assms(3)]]
      assms(4)])
  have b1: "interaction_bounded_by isl ?R q"
    using etm_upfs_reduction_bounded[where Q = id, OF bounded_cca_ctxts_reduction[where Q = id]]
      assms(1) by (simp add: etm_cca_ctxts_reduction_def)
  have b2: "interaction_bounded_by (Not \<circ> isl) ?R qv"
    unfolding etm_cca_ctxts_reduction_def
    by (rule etm_upfs_reduction_bounded[OF bounded_cca_ctxts_reduction[OF assms(2)]])
  have l: "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) ?R"
    unfolding etm_cca_ctxts_reduction_def
    by (rule etm_upfs_reduction_lossless[OF lossless_gpv_full_plus[OF
          lossless_cca_ctxts[OF assms(3)]]])
  have "0 < n + 1"
    by simp
  have mac: "upfs_advantage \<C>\<M>\<A>\<C> ?V ?R
    \<le> cipher_prf.advantage (cmac_reduction ?V (upfs_prf_reduction ?V ?R))
      + ((real q + real qv) * (real n + 1) + 1)\<^sup>2 / 2 ^ 129 + real qv / 2 ^ 128"
    using cmac_upfs_direct[OF \<open>0 < n + 1\<close> b1 b2 l] by (simp add: ac_simps)
  show ?thesis
    using cca cpa mac unfolding ctxts by linarith
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_EtM_CTR_CMAC\<close>\<close>
