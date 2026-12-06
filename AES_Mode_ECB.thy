theory AES_Mode_ECB
  imports AES_Modes
begin

subsection \<open>Electronic Codebook (ECB)\<close>

text \<open>\<^latex>\<open>\label{sec:mode-ecb}\<close>\<^latex>\<open>\texttt{ECB}\<close> \<^citep>\<open>\<open>Section 6.1\<close> in "SP800-38A"\<close> encrypts each block on
  its own: @{text "C\<^sub>j = E(P\<^sub>j)"}. It has no initial value, and equal plaintext blocks give equal
  ciphertext blocks \<^citep>\<open>\<open>Section 7.5.3\<close> in Eck18\<close>. It is deterministic and therefore not
  \<^latex>\<open>\texttt{IND-CPA}\<close>; a single query with two equal blocks distinguishes it
  (\<^latex>\<open>Section~\ref{sec:ecb}\<close>). It leaks which blocks are equal, within a message and across messages,
  and is useful only as a building block \<^citep>\<open>\<open>Chapter 3\<close> in Rog11\<close>. Accordingly, it is not among the
  modes that the \<^citet>\<open>\<open>Section 3.1.1\<close> in BSI26\<close> recommends.\<close>

definition ecb :: "(unit, 'b) block_mode" (\<open>\<E>\<C>\<B>\<close>) where
  "\<E>\<C>\<B> = Block_Mode (\<lambda>E _. map E) (\<lambda>E D _. map D)"

theorem mode_correct_ecb: "mode_correct \<E>\<C>\<B>"
  by (auto simp: mode_correct_def ecb_def intro: map_idI)

text \<open>Example: a message of two equal blocks encrypts to two equal blocks, under every key.
  This is the attack of theorem @{text ecb_not_ind_cpa} in
  \<^latex>\<open>Section~\ref{sec:ecb}\<close>.\<close>

lemma ecb_equal_blocks: "mode_encrypt \<E>\<C>\<B> E () [p, p] = [E p, E p]"
  by (simp add: ecb_def)

abbreviation aes_ecb_encrypt :: "'k::len word \<Rightarrow> block list \<Rightarrow> block list" where
  "aes_ecb_encrypt key \<equiv> aes_mode_encrypt \<E>\<C>\<B> key ()"

abbreviation aes_ecb_decrypt :: "'k::len word \<Rightarrow> block list \<Rightarrow> block list" where
  "aes_ecb_decrypt key \<equiv> aes_mode_decrypt \<E>\<C>\<B> key ()"

corollary aes_ecb_decrypt_encrypt [simp]: "aes_ecb_decrypt key (aes_ecb_encrypt key bs) = bs"
  by (rule aes_mode_decrypt_encrypt[OF mode_correct_ecb])

end
