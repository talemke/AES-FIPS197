subsection \<open>Several Forgery Attempts against a MAC\<close>

text \<open>\<^latex>\<open>\label{sec:mac-attempts}\<close>The game @{text upf_game} of
  \<^latex>\<open>Section~\ref{sec:mac-notions}\<close> admits one forgery attempt. This subsection defines a game
  with several attempts and reduces them to one. The number @{text "q\<^sub>v"} bounds the number of
  attempts. It multiplies the bound for one attempt. The game is the game @{text ctxts_game} of an
  instance of the locale @{text forgery_attempts} of
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close>, and the reduction is the reduction of this locale. The
  bounds for \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> follow.\<close>

theory AES_MAC_Attempts
  imports AES_CMAC_PRF AES_CCA_Composition
begin \<comment> \<open>begin-theory \<open>AES_MAC_Attempts\<close>\<close>

text \<open>The adversary has two oracles, which are the two cases of a sum type. A query
  @{text "Inl m"} to the first oracle asks for the tag of @{text m}. The answer is the tag if
  @{text m} satisfies @{text V}, and @{text None} otherwise. A query @{text "Inr (m, t)"} to the
  second oracle is a forgery attempt. This oracle gives no answer to an attempt. A flag in the
  common state records whether an attempt was valid.

  An attempt is valid under the conditions of @{text upf_game}. The message satisfies @{text V},
  and the tag is correct. Also, the adversary did not ask for the tag of this message before the
  attempt. The game returns the flag.\<close>

type_synonym ('m, 't) mac_multi_forger = "(unit, 'm + 'm \<times> 't, 't option + unit) gpv"

context block_cipher
begin \<comment> \<open>begin-context \<open>block_cipher\<close>\<close>

definition upfs_oracle :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow>
    ('m + 'm \<times> 't, 't option + unit, bool \<times> 'm set) callee" where
  "upfs_oracle M V k = (\<lambda>(w, L) q. case q of
     Inl m \<Rightarrow>
       return_spmf (Inl (if V m then Some (mac_tag M (cipher k) m) else None), (w, insert m L))
   | Inr (m, t) \<Rightarrow> return_spmf (Inr (), (w \<or> (V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t), L)))"

definition upfs_game ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> bool spmf" where
  "upfs_game M V \<A> = do {
     k \<leftarrow> key_gen;
     (_, (w, _)) \<leftarrow> exec_gpv (upfs_oracle M V k) \<A> (False, {});
     return_spmf w
   }"

definition upfs_advantage ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> real" where
  "upfs_advantage M V \<A> = spmf (upfs_game M V \<A>) True"

text \<open>The reduction from several attempts to one chooses an index below @{text "q\<^sub>v"} uniformly at
  random. It forwards the queries for tags. It stops the adversary at the forgery attempt with
  this index. This attempt is the forgery of the reduction in @{text upf_game}.\<close>

definition upfs_reduction :: "nat \<Rightarrow> ('m, 't) mac_multi_forger \<Rightarrow> ('m, 't) forger" where
  "upfs_reduction qv \<A> = guessing_many_one.reduction qv (\<lambda>_ :: unit. \<A>) ()"

text \<open>In the instance of the locale, the tag oracle @{const tag_oracle} takes the place of the
  encryption oracle @{text enc}. Its state is the set of the messages whose tags the adversary
  asked for. The function @{text mac_check} takes the place of the function @{text dec} of the
  locale. It gives @{text "Some ()"} if the attempt is valid in this state, and @{text None}
  otherwise. Lemma @{text upfs_game_eq} shows that
  @{text upfs_game} is @{text ctxts_game}. Lemma @{text upf_game_eq} shows that @{text upf_game}
  is @{text ctxt_game}.\<close>

definition mac_check :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> 'm set \<Rightarrow>
    'm \<times> 't \<Rightarrow> unit option" where
  "mac_check M V k L = (\<lambda>(m, t).
     if V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t then Some () else None)"

interpretation mac_attempts: forgery_attempts key_gen "tag_oracle M V" "mac_check M V" "{}" for M V
  by unfold_locales (simp add: tag_oracle_def)

lemma upfs_game_eq: "upfs_game M V \<A> = mac_attempts.ctxts_game M V \<A>"
proof -
  have "upfs_oracle M V k = mac_attempts.verify_oracle M V k" for k
    by (auto simp add: fun_eq_iff upfs_oracle_def mac_attempts.verify_oracle_def tag_oracle_def
        mac_check_def split: sum.split)
  thus ?thesis
    by (simp add: upfs_game_def mac_attempts.ctxts_game_def map_spmf_conv_bind_spmf split_def)
qed

lemma upf_game_eq: "upf_game M V \<A> = mac_attempts.ctxt_game M V \<A>"
  unfolding upf_game_def mac_attempts.ctxt_game_def
  by (auto simp add: mac_check_def split_def intro!: bind_spmf_cong)

text \<open>Let the adversary make at most @{text "q\<^sub>v"} forgery attempts. Then its advantage is at
  most @{text "q\<^sub>v"} times the advantage of the reduction with one attempt. The theorem holds for
  every MAC and every predicate @{text V}.\<close>

theorem upfs_le_upf:
  assumes "interaction_bounded_by (Not \<circ> isl) \<A> qv"
  shows "upfs_advantage M V \<A> \<le> qv * upf_advantage M V (upfs_reduction qv \<A>)"
  unfolding upfs_advantage_def upf_advantage_def upfs_game_eq upf_game_eq upfs_reduction_def
  by (rule mac_attempts.ctxts_le_ctxt[OF assms])

text \<open>The reduction asks for at most as many tags as the adversary. It terminates if the adversary
  terminates and @{text "q\<^sub>v"} is positive.\<close>

lemma upfs_reduction_bounded:
  assumes "interaction_bounded_by isl \<A> q"
  shows "interaction_any_bounded_by (upfs_reduction qv \<A>) q"
  unfolding upfs_reduction_def by (rule interaction_bounded_by_many_one_reduction[OF assms])

lemma upfs_reduction_lossless:
  assumes "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>" and "0 < qv"
  shows "lossless_gpv \<I>_full (upfs_reduction qv \<A>)"
  unfolding upfs_reduction_def by (rule lossless_many_one_reduction[OF assms])

text \<open>Theorems @{text cbc_mac_upf} and @{text cmac_upf} bound the advantage of the reduction.
  Therefore \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> are unforgeable also with several
  attempts. Let the adversary ask for at most @{text q} tags. Then the bound is @{text "q\<^sub>v"} times
  the bound for one attempt with @{text q} queries. The corollaries do not assume
  @{text "0 < q\<^sub>v"}. For @{text "q\<^sub>v = 0"}, the adversary makes no attempt, and both sides of the
  inequality are 0.\<close>

corollary cbc_mac_upfs:
  assumes "\<And>x. V x \<Longrightarrow> x \<noteq> [] \<and> length x \<le> len"
    and "\<And>x y. V x \<Longrightarrow> V y \<Longrightarrow> prefix x y \<Longrightarrow> x = y"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<B>\<C>\<M>\<A>\<C> V \<A>
    \<le> qv * (cipher_prf.advantage
          (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv \<A>)))
        + ((q + 1) * len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
proof (rule order_trans[OF upfs_le_upf[OF assms(4)]])
  show "real qv * upf_advantage \<C>\<B>\<C>\<M>\<A>\<C> V (upfs_reduction qv \<A>)
    \<le> real qv * (cipher_prf.advantage
          (mac_reduction cbc_mac_gpv V (upf_reduction V (upfs_reduction qv \<A>)))
        + ((real q + 1) * real len)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
    by (rule mult_qv_le, rule cbc_mac_upf[OF _ _ upfs_reduction_bounded[OF assms(3)]
          upfs_reduction_lossless[OF assms(5)]]) (use assms(1,2) in auto)
qed

corollary cmac_upfs:
  assumes "0 < len"
    and "interaction_bounded_by isl \<A> q" and "interaction_bounded_by (Not \<circ> isl) \<A> qv"
    and "lossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "upfs_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) \<A>
    \<le> qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)))
        + ((q + 1) * len + 1)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
proof (rule order_trans[OF upfs_le_upf[OF assms(3)]])
  show "real qv * upf_advantage \<C>\<M>\<A>\<C> (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)
    \<le> real qv * (cipher_prf.advantage
          (cmac_reduction (\<lambda>m. length m \<le> 16 * len)
            (upf_reduction (\<lambda>m. length m \<le> 16 * len) (upfs_reduction qv \<A>)))
        + ((real q + 1) * real len + 1)\<^sup>2 / 2 ^ 128 + 1 / 2 ^ 128)"
    by (rule mult_qv_le, rule cmac_upf[OF assms(1) upfs_reduction_bounded[OF assms(2)]
          upfs_reduction_lossless[OF assms(4)]])
qed

end \<comment> \<open>end-context \<open>block_cipher\<close>\<close>

end \<comment> \<open>end-theory \<open>AES_MAC_Attempts\<close>\<close>
