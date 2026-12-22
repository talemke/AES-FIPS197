section \<open>Security of the Modes of Operation\<close>

text \<open>\<^latex>\<open>\label{sec:security}\<close>This section states and proves the security theorems of
  \<^latex>\<open>Table~\ref{tab:results}\<close>. It has four parts:
    \<^item> It introduces the security notions informally (\<^latex>\<open>Section~\ref{sec:notions}\<close>). It
      also describes the structure that the proofs for the modes share
      (\<^latex>\<open>Section~\ref{sec:method}\<close>) and the concepts of CryptHOL that the games use
      (\<^latex>\<open>Section~\ref{sec:crypthol}\<close>).
    \<^item> It defines the games, proves the generic results and instantiates the setting for AES
      (\<^latex>\<open>Sections~\ref{sec:conventions} to~\ref{sec:aes-inst}\<close>).
    \<^item> It gives the reductions and the proofs of the main theorems
      (\<^latex>\<open>Sections~\ref{sec:cpa-red} to~\ref{sec:etm-ctr-cmac}\<close>).
    \<^item> It states the main theorems relative to the cipher as a pseudo-random permutation
      (\<^latex>\<open>Section~\ref{sec:prp-bounds}\<close>).\<close>

theory AES_Security
  imports
    CryptHOL.CryptHOL
    Game_Based_Crypto.Pseudo_Random_Function
    Game_Based_Crypto.RP_RF
    AES_Mode_CBC AES_Mode_CBC_MAC AES_Mode_CCM
    AES_Mode_CMAC AES_Mode_CTR AES_Mode_ECB
begin \<comment> \<open>begin-theory \<open>AES_Security\<close>\<close>

unbundle bit_operations_syntax


subsection \<open>Security Notions\<close>

text \<open>\<^latex>\<open>\label{sec:notions}\<close>The security of a cryptographic scheme is defined relative to the
  capabilities of the adversary. By Kerckhoffs' principle, the adversary knows the scheme, and only
  the key is secret \<^citep>\<open>\<open>Section 7.3.2\<close> in Eck18\<close>. Attacks are classified by the data to which the
  adversary has access \<^citep>\<open>\<open>Section 7.8.1\<close> in Eck18\<close>:
    \<^item> In a ciphertext-only attack, the adversary sees ciphertexts.
    \<^item> In a known-plaintext attack, it also sees the plaintexts that belong to them.
    \<^item> In a chosen-plaintext attack (\<^latex>\<open>\texttt{CPA}\<close>), it obtains the ciphertexts of plaintexts of
      its choice.
    \<^item> In a chosen-ciphertext attack (\<^latex>\<open>\texttt{CCA}\<close>), it also obtains the plaintexts of
      ciphertexts of its choice.

  \<^citet>\<open>Eck18\<close> describes the last class for asymmetric encryption. \<^citet>\<open>BN00\<close> treat it for
  symmetric encryption.

  Modern definitions use a game to make both the capabilities and the goal of the adversary precise
  \<^citep>\<open>KL20\<close>. A challenger samples a key and answers the queries of the adversary through oracles. The
  oracles model the capabilities of the adversary. At the end, the adversary guesses a hidden bit
  or outputs a forgery, which models its goal.

  The \<^emph>\<open>advantage\<close> of the adversary measures how much better it does than trivial guessing. A
  scheme is secure if every adversary with feasible resources has a small advantage
  \<^citep>\<open>BDJR97 and BN00\<close>. The names of the notions combine the goal with the class of the attack, as in
  \<^latex>\<open>\texttt{IND-CPA}\<close>. In CryptHOL, games are probabilistic programs, adversaries are generative
  probabilistic values, and oracles are functions with a state \<^citep>\<open>BLS20\<close>. The remainder of this
  subsection introduces the notions that this document uses. For most notions, it also shows an
  attack.\<close>

paragraph \<open>Pseudo-random functions and permutations.\<close>

text \<open>A family of functions is a pseudo-random function (\<^latex>\<open>\texttt{PRF}\<close>) if no feasible adversary
  with oracle access can distinguish two cases. In the first case, the function is a member of the
  family under a uniformly random key. In the second case, the function is chosen uniformly at
  random \<^citep>\<open>GGM86\<close>. The adversary outputs a bit. Its advantage is the difference between the
  probabilities that it outputs @{const True} in the two worlds.

  A pseudo-random permutation (\<^latex>\<open>\texttt{PRP}\<close>) is defined in the same way, but with a random
  permutation in the ideal world \<^citep>\<open>LR88\<close>. This is the standard assumption on a block cipher such as
  AES. The proofs below use the \<^latex>\<open>\texttt{PRF}\<close> notion, because the values of a random function
  are independent. Every new input receives a fresh uniform value, but a new value of a random
  permutation must differ from all earlier values. The two notions differ only by the probability
  that a random function repeats a value (theorem @{text prf_le_prp}). The formal definitions are
  in \<^latex>\<open>Section~\ref{sec:prf}\<close>.

  This difference limits every theorem below. After @{text "2\<^sup>6\<^sup>4"} queries at distinct inputs, a
  random function on 128-bit blocks has repeated a value with probability about 0.39. A
  permutation never repeats a value. Therefore the adversary that reports a repetition has
  advantage about 0.39 against AES as a \<^latex>\<open>\texttt{PRF}\<close>. This holds irrespective of the quality
  of AES as a \<^latex>\<open>\texttt{PRP}\<close>. The collision terms of the theorems have a different cause: two
  cipher inputs of the mode are equal.\<close>

paragraph \<open>Indistinguishability under chosen-plaintext attack (\<^latex>\<open>\texttt{IND-CPA}\<close>).\<close>

text \<open>Indistinguishability of encryptions goes back to \<^citet>\<open>GM84\<close>. For symmetric encryption, \<^citet>\<open>BDJR97\<close>
  give several formulations with concrete bounds and relate them. This document uses their
  left-or-right game. The formal game is defined in \<^latex>\<open>Section~\ref{sec:ind-cpa}\<close>.

  The challenger flips a hidden bit @{text b}. The adversary submits pairs of messages
  @{text "(m\<^sub>0, m\<^sub>1)"} of equal length. It receives the encryption of @{text "m\<^sub>0"} if @{text b} is
  set, and of @{text "m\<^sub>1"} otherwise. Finally, it guesses @{text b}. Its advantage is
  \<^latex>\<open>\mbox{\<close>@{text "|Pr[guess = b] - 1/2|"}\<^latex>\<open>}\<close>, a number between 0 and 1/2.

  The advantage used here is one half of the advantage of \<^citet>\<open>BDJR97\<close>. They take the difference
  between the probabilities of the guess 1 for the two values of @{text b}. Therefore a bound of
  \<^citet>\<open>BDJR97\<close> corresponds to twice a bound of this document. The theorems assume that the
  adversary terminates. An adversary that never terminates never guesses @{text b}, so its
  advantage is 1/2.

  \<^latex>\<open>\texttt{IND-CPA}\<close> expresses that a ciphertext reveals nothing about the message except its
  length, even to an adversary that mounts a chosen-plaintext attack. Three observations
  illustrate the notion.
    \<^item> A deterministic and stateless scheme is never \<^latex>\<open>\texttt{IND-CPA}\<close>. The adversary submits
      @{text "(m, m)"} and then @{text "(m, m')"} with @{text "m \<noteq> m'"}. The two answers are equal
      exactly if @{text b} is set. For this reason \<^latex>\<open>\texttt{CBC}\<close> and \<^latex>\<open>\texttt{CTR}\<close> take a
      random IV, and \<^latex>\<open>\texttt{CCM}\<close> takes a nonce.
    \<^item> \<^latex>\<open>\texttt{ECB}\<close> fails with a single query of two messages of two blocks each, because
      equal blocks give equal ciphertext blocks (theorem @{text ecb_not_ind_cpa}).
    \<^item> \<^latex>\<open>\texttt{CTR}\<close> fails if two messages use the same counter blocks. Then the XOR of the two
      ciphertexts is the XOR of the two messages (lemma @{text ctr_crypt_keystream_reuse} in
      \<^latex>\<open>Section~\ref{sec:mode-ctr}\<close>).\<close>

paragraph \<open>Indistinguishability under chosen-ciphertext attack (\<^latex>\<open>\texttt{IND-CCA}\<close>).\<close>

text \<open>The \<^latex>\<open>\texttt{IND-CPA}\<close> game is extended by a decryption oracle. In the game of
  \<^citet>\<open>\<open>Section 2\<close> in BN00\<close>, this oracle refuses only the ciphertexts that the left-or-right
  oracle returned. The game of \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> refuses a second kind of query:
  a decryption query that a predicate @{text W} does not admit
  (\<^latex>\<open>Section~\ref{sec:conventions}\<close>). The \<^latex>\<open>\texttt{IND-CCA}\<close> notion models an
  adversary that can make the receiver decrypt ciphertexts of its choice. The adversary observes
  the result, or only whether decryption failed. Neither \<^latex>\<open>\texttt{CBC}\<close> nor \<^latex>\<open>\texttt{CTR}\<close> is
  \<^latex>\<open>\texttt{IND-CCA}\<close> \<^citep>\<open>\<open>Sections 4.8, 4.9 and 5.6.1\<close> in Rog11\<close>, because both are malleable:
    \<^item> \<^latex>\<open>\texttt{CTR}\<close>: If the adversary flips a bit of a challenge ciphertext, the same bit of the
      decrypted message flips (lemma @{text ctr_crypt_xor} in \<^latex>\<open>Section~\ref{sec:mode-ctr}\<close>). Then
      the decryption of the modified ciphertext reveals @{text b}.
    \<^item> \<^latex>\<open>\texttt{CBC}\<close>: A change of the IV changes the first block of the decrypted message by the
      same difference (lemma @{text cbc_decrypt_xor_iv} in \<^latex>\<open>Section~\ref{sec:mode-cbc}\<close>). The
      padding-oracle attack of \<^citet>\<open>Vau02\<close> uses this property. An oracle that only tells whether the
      padding of the decrypted message is valid is sufficient to decrypt any ciphertext
      \<^citep>\<open>\<open>Section 4.10\<close> in Rog11\<close>.

  For this reason, the \<^citet>\<open>\<open>Section 3.1.1, Remark 3.1\<close> in BSI26\<close> recommends that \<^latex>\<open>\texttt{CBC}\<close> and
  \<^latex>\<open>\texttt{CTR}\<close> be combined with a separate mechanism for data authentication. It also advises
  that unauthenticated ciphertexts are not decrypted. \<^latex>\<open>\texttt{IND-CCA}\<close> follows from
  \<^latex>\<open>\texttt{IND-CPA}\<close> together with \<^latex>\<open>\texttt{INT-CTXT}\<close>, as explained below and proved in
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close>.\<close>

paragraph \<open>Unforgeability of MACs.\<close>

text \<open>A MAC protects the integrity and the authenticity of a message under a key that sender and
  receiver share \<^citep>\<open>\<open>Section 8.1.4\<close> in Eck18\<close>. Its security goal is unforgeability under a
  chosen-message attack. After the adversary obtains the tags of messages of its choice, it cannot
  produce a valid tag for a new message \<^citep>\<open>BKR00\<close>. Here this is the game of an unpredictable
  function (\<^latex>\<open>\texttt{UPF}\<close>) with a single forgery attempt at the end.

  Unforgeability follows from the stronger requirement that the MAC is a \<^latex>\<open>\texttt{PRF}\<close> on the
  admissible messages \<^citep>\<open>\<open>Proposition 2.7\<close> in BKR00\<close>. These are the messages that the
  game admits (\<^latex>\<open>Section~\ref{sec:conventions}\<close>). The additional term is the probability
  to guess a uniformly random tag. This probability is @{text "1/2\<^sup>1\<^sup>2\<^sup>8"} for tags of one block
  (theorem @{text prf_imp_upf}).

  \<^latex>\<open>\texttt{CBC-MAC}\<close> is not unforgeable on messages of different lengths. Let @{text t} be the
  tag of the one-block message @{text M}. Then the two-block message @{text "M, M \<oplus> t"} has the
  same tag @{text t} \<^citep>\<open>\<open>Section 7.8\<close> in Rog11\<close>. Lemma @{text cbc_mac_splice} in
  \<^latex>\<open>Section~\ref{sec:mode-cbc-mac}\<close> verifies this forgery. Therefore the security theorems for
  \<^latex>\<open>\texttt{CBC-MAC}\<close> cover only prefix-free sets of nonempty messages \<^citep>\<open>PR00\<close>. The
  messages of one fixed positive length are such a set.

  \<^latex>\<open>\texttt{CMAC}\<close> masks its last block to remove this restriction \<^citep>\<open>IK03\<close>. The formal games for
  MACs are defined in \<^latex>\<open>Section~\ref{sec:mac-notions}\<close>.\<close>

paragraph \<open>Authenticated encryption with associated data (AEAD).\<close>

text \<open>An AEAD scheme \<^citep>\<open>Rog02\<close> such as \<^latex>\<open>\texttt{CCM}\<close> encrypts a message under a nonce. It also
  authenticates the message together with associated data, for example a packet header that is
  transmitted in the clear. The scheme is nonce-based in the sense of \<^citet>\<open>Rog04\<close>: it is
  deterministic, and its user must never repeat a nonce under one key
  \<^citep>\<open>\<open>Section 5.3\<close> in "SP800-38C"\<close>. A counter is a valid nonce, and nonces need not be random or
  secret.

  The games enforce the rule: the encryption oracle answers at most one query for each nonce, so
  every adversary is nonce-respecting. If a nonce is repeated, \<^latex>\<open>\texttt{CCM}\<close> reuses the
  counter blocks of \<^latex>\<open>\texttt{CTR}\<close>. Then the confidentiality of both messages is lost, as
  described for \<^latex>\<open>\texttt{CTR}\<close> above.\<close>

paragraph \<open>Integrity of plaintexts and of ciphertexts (\<^latex>\<open>\texttt{INT-PTXT}\<close>, \<^latex>\<open>\texttt{INT-CTXT}\<close>).\<close>

text \<open>\<^citet>\<open>BN00\<close> define two notions of integrity for an encryption scheme. In both games, the
  adversary obtains the encryptions of messages of its choice. It also submits ciphertexts to a
  verification oracle.
    \<^item> \<^latex>\<open>\texttt{INT-PTXT}\<close>: it wins if a submitted ciphertext decrypts to a message that was
      never encrypted.
    \<^item> \<^latex>\<open>\texttt{INT-CTXT}\<close>: it wins if decryption accepts a submitted ciphertext that the
      encryption oracle never returned.

  \<^latex>\<open>\texttt{INT-CTXT}\<close> implies \<^latex>\<open>\texttt{INT-PTXT}\<close>, but not conversely. To see this, take a scheme
  that is \<^latex>\<open>\texttt{INT-CTXT}\<close>. Append a byte to every ciphertext and ignore this byte on
  decryption. A change of the byte gives a new valid ciphertext of an old message. Therefore the
  modified scheme is still \<^latex>\<open>\texttt{INT-PTXT}\<close>, but neither \<^latex>\<open>\texttt{INT-CTXT}\<close> nor
  \<^latex>\<open>\texttt{IND-CCA}\<close>.

  For AEAD, a ciphertext comes with its nonce and associated data. A forgery can therefore also be
  a known ciphertext with different associated data, and decryption must reject it
  (@{text aead_int_ctxt_game} in \<^latex>\<open>Section~\ref{sec:aead-notions}\<close>).

  \<^latex>\<open>\texttt{INT-CTXT}\<close> makes the decryption oracle of the \<^latex>\<open>\texttt{IND-CCA}\<close> game useless. Every
  ciphertext that the adversary constructs is rejected, except with small probability. The
  adversary already knows the answers for the ciphertexts that it received. Therefore
  \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> together imply \<^latex>\<open>\texttt{IND-CCA}\<close>
  \<^citep>\<open>\<open>Theorem 3.1\<close> in BN00\<close>. \<^latex>\<open>\texttt{IND-CPA}\<close> together with \<^latex>\<open>\texttt{INT-PTXT}\<close> is
  not sufficient: MAC-then-encrypt can have both without being \<^latex>\<open>\texttt{IND-CCA}\<close>
  \<^citep>\<open>\<open>Section 4.2\<close> in BN00\<close>. For this reason, \<^latex>\<open>\texttt{CCM}\<close> and Encrypt-then-MAC are
  proved \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> here.

  The bound of \<^citet>\<open>BN00\<close> is
  \<^latex>\<open>\[\mathrm{Adv}(\texttt{IND-CCA}) \;\le\; 2 \cdot \mathrm{Adv}(\texttt{INT-CTXT})\<close>
  \<^latex>\<open>+ \mathrm{Adv}(\texttt{IND-CPA}) .\]\<close>
  It uses the conventions of these authors. Their \<^latex>\<open>\texttt{IND}\<close> advantages are twice as large
  as the advantages of this document, and their \<^latex>\<open>\texttt{INT-CTXT}\<close> adversary has several
  forgery attempts. The \<^latex>\<open>\texttt{UPF}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> games of
  \<^latex>\<open>Sections~\ref{sec:mac-notions} and~\ref{sec:aead-notions}\<close> admit one forgery attempt. An
  adversary with @{text "q\<^sub>v"} attempts succeeds with at most @{text "q\<^sub>v"} times the probability,
  because the successful attempt can be guessed in advance.

  For AEAD modes, \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> proves two statements. Lemma
  @{text aead_int_ctxts_le_ctxt} is the reduction from @{text "q\<^sub>v"} attempts to one attempt.
  Theorem @{text aead_ind_cca} is the \<^latex>\<open>\texttt{IND-CCA}\<close> bound. Both statements use the
  advantages of this document. The bound of @{text aead_ind_cca} is
  \<^latex>\<open>\[\mathrm{Adv}(\texttt{IND-CCA}) \;\le\; \mathrm{Adv}(\texttt{IND-CPA})\<close>
  \<^latex>\<open>+ q_v \cdot \mathrm{Adv}(\texttt{INT-CTXT}) ,\]\<close>
  where @{text "q\<^sub>v"} is the number of decryption queries and the \<^latex>\<open>\texttt{INT-CTXT}\<close> game
  admits one attempt.

  A locale holds the proofs of both statements (\<^latex>\<open>Section~\ref{sec:cca-composition}\<close>).
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> instantiates the locale for AEAD modes.
  \<^latex>\<open>Section~\ref{sec:library-notions}\<close> instantiates it for the Encrypt-then-MAC
  composition.\<close>

paragraph \<open>Relations between the notions.\<close>

text \<open>The results of this section relate the notions as follows.
    \<^item> A \<^latex>\<open>\texttt{PRP}\<close> is a \<^latex>\<open>\texttt{PRF}\<close> up to the birthday bound (@{text prf_le_prp}).
    \<^item> If the cipher is a \<^latex>\<open>\texttt{PRF}\<close>, then \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> with a random IV
      are \<^latex>\<open>\texttt{IND-CPA}\<close>. Also, \<^latex>\<open>\texttt{CBC-MAC}\<close> on a prefix-free set of nonempty
      messages and \<^latex>\<open>\texttt{CMAC}\<close> on messages of bounded length are \<^latex>\<open>\texttt{PRF}\<close>s.
      \<^latex>\<open>\texttt{CCM}\<close> is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close>. Each of these
      statements has the collision term of its theorem.
    \<^item> A MAC that is a \<^latex>\<open>\texttt{PRF}\<close> is unforgeable (@{text prf_imp_upf}).
    \<^item> Let an adversary against a MAC make at most @{text "q\<^sub>v"} forgery attempts. Then its
      advantage is at most @{text "q\<^sub>v"} times the advantage of a reduction with one attempt
      (@{text upfs_le_upf}). For \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close>, this gives
      @{text cbc_mac_upfs} and @{text cmac_upfs}. The direct bound @{text prf_imp_upfs} has the
      factor @{text "q\<^sub>v"} only on the probability to guess a tag, and it gives
      @{text cbc_mac_upfs_direct} and @{text cmac_upfs_direct}. For an adversary that terminates,
      the advantage does not change if the oracle answers each attempt with a verdict
      (@{text upfs_verdict}). Thus the direct bounds also hold in the game with verdicts
      (@{text cbc_mac_upfs_verdict_direct}, @{text cmac_upfs_verdict_direct}).
    \<^item> If a mode is \<^latex>\<open>\texttt{IND-CPA}\<close> and a MAC is unforgeable, then their Encrypt-then-MAC
      composition is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> (@{text etm_ind_cpa},
      @{text etm_int_ctxt}). Therefore it is \<^latex>\<open>\texttt{IND-CCA}\<close> in the game of the library by
      the theorem of \<^citet>\<open>BN00\<close> cited above (@{text etm_ind_cca} in
      \<^latex>\<open>Section~\ref{sec:library-notions}\<close>). For \<^latex>\<open>\texttt{CTR}\<close> with
      \<^latex>\<open>\texttt{CMAC}\<close>, this gives @{text ctr_cmac_ind_cca}
      (\<^latex>\<open>Section~\ref{sec:etm-ctr-cmac}\<close>). The direct bound
      @{text ctr_cmac_ind_cca_direct} uses @{text etm_ind_cca_ctxts} and @{text etm_int_ctxts}
      instead.
    \<^item> Let an adversary against an AEAD mode make at most @{text "q\<^sub>v"} forgery attempts. Then its
      \<^latex>\<open>\texttt{INT-CTXT}\<close> advantage is at most @{text "q\<^sub>v"} times the advantage of a
      reduction with one attempt (@{text aead_int_ctxts_le_ctxt}). For \<^latex>\<open>\texttt{CCM}\<close>,
      this gives @{text ccm_int_ctxts}. For an adversary that terminates, the advantage does
      not change if the oracle answers each attempt with a verdict
      (@{text aead_int_ctxts_verdict}).
    \<^item> If an AEAD mode is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close>, then it is
      \<^latex>\<open>\texttt{IND-CCA}\<close> (@{text aead_ind_cca}). In particular, \<^latex>\<open>\texttt{CCM}\<close> is
      \<^latex>\<open>\texttt{IND-CCA}\<close> (@{text ccm_ind_cca}).
    \<^item> In the find-then-guess \<^latex>\<open>\texttt{IND-CPA}\<close> game of the library, the adversary chooses
      two messages. It gets the encryption of one of them as its only challenge
      (\<^latex>\<open>Section~\ref{sec:library-notions}\<close>). The advantage in this game is equal to a
      left-or-right advantage (@{text ind_cpa_ftg_eq_lr_WT}, and the special case
      @{text ind_cpa_ftg_eq_lr}). Therefore the bounds for \<^latex>\<open>\texttt{CTR}\<close> and
      \<^latex>\<open>\texttt{CBC}\<close> also hold in that game (@{text ctr_ind_cpa_ftg_WT},
      @{text cbc_ind_cpa_ftg_WT}, @{text ctr_ind_cpa_ftg}, @{text cbc_ind_cpa_ftg}).\<close>


subsection \<open>Proof Method\<close>

text \<open>\<^latex>\<open>\label{sec:method}\<close>The security proofs for the modes are sequences of games
  \<^citep>\<open>Sho04 and BR06\<close> and share one structure. Let @{text \<A>} be an adversary against a mode. Let
  @{text \<B>} be the reduction, which runs @{text \<A>} and evaluates the mode with oracle access to the
  block cipher. The proofs have the following steps. The later subsections refer to the steps by
  the letters given here.
    \<^item> \<^emph>\<open>(R) Real world.\<close> With the cipher under a random key as oracle, @{text \<B>} plays the game of
      @{text \<A>} against the mode. A proof by induction on the input of the oracle version of the
      mode shows this.
    \<^item> \<^emph>\<open>(I) Ideal world.\<close> With a lazily sampled random function as oracle, @{text \<B>} plays
      a game in which the mode runs on the table of this function
      (\<^latex>\<open>Section~\ref{sec:crypthol}\<close>). By (R) and (I), the advantage of
      @{text \<A>} is at most the \<^latex>\<open>\texttt{PRF}\<close> advantage of @{text \<B>} plus a second term.
      This term is the distance of the game from the ideal behavior, which depends on the notion.
      For \<^latex>\<open>\texttt{IND-CPA}\<close>, the ideal behavior is a success probability of one half. For a
      MAC, it is a random function on the messages. For \<^latex>\<open>\texttt{INT-CTXT}\<close>, it is a game in
      which a forgery succeeds only by guessing the tag.
    \<^item> \<^emph>\<open>(B) Bad event.\<close> The game of (I) is compared with a game whose answers are fresh uniform
      values. Both oracles maintain a flag. The flag is set when two inputs of the random function
      coincide. The oracles behave identically until the flag is set. By the fundamental lemma of
      game playing \<^citep>\<open>BR06\<close>, the two games then differ by at most the probability that the flag is
      set.
    \<^item> \<^emph>\<open>(C) Counting.\<close> The probability of the flag is bounded. For \<^latex>\<open>\texttt{CTR}\<close> and
      \<^latex>\<open>\texttt{CBC}\<close>, every query sets the flag with probability at most @{text p} in every
      reachable state, for a fixed value @{text p}. Then a union bound over the @{text q} queries
      gives @{text "p \<cdot> q"}. For \<^latex>\<open>\texttt{CBC-MAC}\<close>, \<^latex>\<open>\texttt{CMAC}\<close> and \<^latex>\<open>\texttt{CCM}\<close>, such a
      bound holds only on average over the chaining values that the adversary has not seen.
      \<^latex>\<open>Section~\ref{sec:mode-cbc}\<close> introduces chaining values. These modes need a separate
      argument (\<^latex>\<open>Sections~\ref{sec:cbc-mac} to~\ref{sec:ccm}\<close>).
    \<^item> \<^emph>\<open>(H) One half.\<close> In the \<^latex>\<open>\texttt{IND-CPA}\<close> proofs, the answers of the last game do not
      depend on the hidden bit. Therefore every terminating adversary guesses the bit with
      probability one half.

  The steps (R) and (I) are the same for the modes of one kind.
  \<^latex>\<open>Section~\ref{sec:cpa-red}\<close> proves them for the \<^latex>\<open>\texttt{IND-CPA}\<close> notion of the
  confidentiality modes. \<^latex>\<open>Section~\ref{sec:mac-red}\<close> proves them for the
  \<^latex>\<open>\texttt{PRF}\<close> notion of a MAC whose reduction has no state. This MAC is
  \<^latex>\<open>\texttt{CBC-MAC}\<close>. The reduction for \<^latex>\<open>\texttt{CMAC}\<close> has a state, and
  \<^latex>\<open>Section~\ref{sec:cmac}\<close> proves the two steps for it.
  \<^latex>\<open>Section~\ref{sec:ccm}\<close> covers the two notions of \<^latex>\<open>\texttt{CCM}\<close>.

  The coupling of step (B) uses
  the rules of CryptHOL for oracles that are bisimilar until a flag is set (theory
  @{text GPV_Bisim}).\<close>


subsection \<open>CryptHOL in Brief\<close>

text \<open>\<^latex>\<open>\label{sec:crypthol}\<close>The games are written in CryptHOL \<^citep>\<open>Loc16 and BLS20\<close>, a framework for
  game-based proofs in Isabelle/HOL. This subsection introduces the concepts of CryptHOL that the
  definitions and theorem statements below use. The proofs use further lemmas about them, which are
  named where they occur.

  \<^emph>\<open>Probability distributions.\<close> CryptHOL builds on the formalization of discrete probability
  distributions by \<^citet>\<open>HLT15\<close>.
    \<^item> @{typ "'a spmf"} is the type of discrete subprobability distributions on @{typ 'a}. The total
      probability can be less than one. The missing part stands for failure or non-termination.
      @{text "spmf p x"} is the probability of the outcome @{text x} under @{text p}.
      @{text "set_spmf p"} is the support of @{text p}. @{const lossless_spmf} states that the
      total probability is one.
    \<^item> @{const return_spmf} gives the distribution that yields one value with certainty. The
      expression @{text "p \<bind> f"} samples @{text x} according to @{text p} and continues with the
      distribution @{text "f x"}. It is also written with @{text do}-notation.
      @{text "map_spmf f p"} is the image of @{text p} under @{text f}.
    \<^item> @{text "spmf_of_set A"} is the uniform distribution on a finite nonempty set @{text A}, and
      @{const coin_spmf} is the uniform distribution on the Booleans.
    \<^item> @{text "pair_spmf p q"} samples from @{text p} and from @{text q} independently and gives the
      pair of the two values.
    \<^item> @{text "rel_spmf R p q"} states that @{text p} and @{text q} can be coupled. This means that
      there is a joint distribution whose marginals are @{text p} and @{text q} and whose support
      satisfies the relation @{text R}. For the equality relation, this is the equality of the two
      distributions. Couplings relate the steps of two games.

  \<^emph>\<open>Adversaries and oracles.\<close>
    \<^item> A generative probabilistic value of type @{typ "('a, 'out, 'in) gpv"} is a probabilistic
      program. It sends queries of type @{typ 'out} to an oracle, receives answers of type
      @{typ 'in}, and ends with a result of type @{typ 'a}. Generative probabilistic values are
      also written in @{text do}-notation.
    \<^item> @{text "Done x"} ends with the result @{text x}. @{text "Pause y c"} sends the query
      @{text y} and continues with @{text "c z"} for the answer @{text z}. Thus
      @{text "Pause y Done"} sends the query @{text y} and ends with the answer.
      @{text "lift_spmf p"} samples from the distribution @{text p}.
    \<^item> Adversaries and reductions are generative probabilistic values. For example, an adversary
      against a confidentiality mode sends pairs of messages. It receives an IV and a ciphertext,
      or @{const None} for an inadmissible query. It ends with its guess of the hidden bit
      (@{text cpa_adversary} in \<^latex>\<open>Section~\ref{sec:adversaries}\<close>).
    \<^item> An oracle with a state of type @{typ 's} is a function of type
      @{typ "'s \<Rightarrow> 'out \<Rightarrow> ('in \<times> 's) spmf"}, called a callee. Given the current state and a query,
      it returns a distribution on pairs of an answer and a new state.
    \<^item> @{text "exec_gpv \<O> \<A> s"} runs @{text \<A>} with the oracle @{text \<O>} from the initial state
      @{text s}. It gives the distribution of the result of @{text \<A>} together with the final state
      of the oracle. @{text run_gpv} discards the final state. A game typically samples a key and
      possibly a hidden bit, runs the adversary with an oracle that uses them, and evaluates the
      result.
    \<^item> @{text "inline \<C> \<A> s"} replaces every query @{text y} of @{text \<A>} by the generative
      probabilistic value @{text "\<C> s y"}. This value can itself query another oracle and updates
      the state @{text s}. The reductions are built in this way: they answer the queries of the
      adversary by programs that query the cipher. Running @{text "inline \<C> \<A> s"} with an oracle
      @{text \<O>} is the same as running @{text \<A>} with the oracle that runs @{text \<C>} with @{text \<O>}
      (lemma @{text exec_gpv_inline}).
    \<^item> The statement @{text "interaction_any_bounded_by \<A> q"} says that @{text \<A>} sends at most
      @{text q} queries in every execution. @{text "interaction_bounded_by P \<A> q"} counts only
      the queries that satisfy @{text P}. The statement @{text "lossless_gpv \<I>_full \<A>"} says that
      @{text \<A>} terminates with probability one, whatever the answers of the oracle are. The
      interface @{const \<I>_full} admits every query and every answer.
    \<^item> An adversary with two oracles sends its queries as the two cases of a sum type. For such an
      adversary, the interface @{text "\<I>_full \<oplus>\<^sub>\<I> \<I>_full"} admits only the answers of the
      oracle that received the query. The theorems for such adversaries demand termination only
      for these answers. @{const isl} holds for the queries to the first oracle. Thus
      @{text "interaction_bounded_by isl \<A> q"} bounds the queries to the first oracle, and
      @{text "interaction_bounded_by (Not \<circ> isl) \<A> q\<^sub>v"} bounds the queries to the second oracle.
    \<^item> Some lemmas have conditions on an interface @{text \<I>}. @{text "\<I>_trivial \<I>"} states that
      @{text \<I>} admits every query. @{text "\<I> \<turnstile>c \<O> s \<surd>"} states that the oracle @{text \<O>} in
      the state @{text s} answers a query that @{text \<I>} admits only with answers that @{text \<I>}
      admits. @{text "outs_gpv \<I> \<A>"} is the set of the queries that @{text \<A>} can send if all
      answers are answers that @{text \<I>} admits.
    \<^item> @{text "\<I> \<turnstile>g \<A> \<surd>"} states that @{text \<A>} sends only queries that @{text \<I>} admits, if
      it gets only answers that @{text \<I>} admits. CryptHOL calls such an @{text \<A>} well-typed
      for @{text \<I>}. @{text "outs_\<I> \<I>"} is the set of the queries
      that @{text \<I>} admits. @{text "responses_\<I> \<I> x"} is the set of the answers that @{text \<I>}
      admits for the query @{text x}.

  \<^emph>\<open>Random functions and bad events.\<close>
    \<^item> @{text random_oracle} is a lazily sampled random function. Its state is the partial map
      @{typ "'a \<rightharpoonup> 'b"} of the values sampled so far. If the input is in the map, the oracle answers
      the stored value. If the input is new, it samples a fresh value, stores it and answers it.
      Started with the empty map, it is indistinguishable from a function that is chosen uniformly
      at random before the game starts.
    \<^item> The locale @{text prf} of \<^citet>\<open>LSB17\<close> defines the \<^latex>\<open>\texttt{PRF}\<close> game. In @{text game_0}, the
      adversary queries the keyed function under a key from the key generator. In @{text game_1},
      it queries @{text random_oracle}. The @{text advantage} is the absolute difference of the
      probabilities that the adversary outputs @{const True}. The definitions are displayed in
      \<^latex>\<open>Section~\ref{sec:prf}\<close>.
    \<^item> @{text "callee_invariant \<O> I"} states that the predicate @{text I} on the states of the
      oracle @{text \<O>} holds again after every answer. For the predicate that a flag is set, it
      states that the flag stays set. @{text "callee_invariant_on \<O> I \<I>"} states the same for
      the queries that an interface @{text \<I>} admits. It also states that the answers are
      admissible while @{text I} holds.
    \<^item> Step (B) of \<^latex>\<open>Section~\ref{sec:method}\<close> uses lemma
      @{text exec_gpv_oracle_bisim_bad_full} of CryptHOL. The lemma has two main conditions.
      First, two oracles give the same answers as long as a flag in their states is not set.
      Second, the flag stays set once it is set. If the conditions hold, the two executions of a
      terminating adversary can be coupled such that they agree until the flag is set.
    \<^item> Lemma @{text exec_gpv_oracle_bisim_bad_trivial} in
      \<^latex>\<open>Section~\ref{sec:adversaries}\<close> is a variant of this lemma for an interface that
      admits every query. The proofs for adversaries with two oracles use this variant.
    \<^item> The fundamental lemma of game playing (@{text fundamental_lemma}) compares two such
      games. The probabilities of an event in the two games differ by at most the probability of
      the flag.\<close>


subsection \<open>Conventions\<close>

text \<open>\<^latex>\<open>\label{sec:conventions}\<close>The games and the theorems of the following subsections use these
  conventions.
    \<^item> A game is a discrete subprobability distribution on the Booleans, and the probability of
      @{const True} is the probability that the adversary wins.
    \<^item> An adversary is a generative probabilistic value that queries an oracle
      (\<^latex>\<open>Section~\ref{sec:crypthol}\<close>). The predicate @{const interaction_any_bounded_by} bounds the
      number of its queries. The predicate @{const lossless_gpv} states that it terminates.
    \<^item> Oracles check their inputs and answer @{const None} to an input that is not admissible, such
      as a message that is too long.
    \<^item> The parameter @{text len} bounds the number of blocks, or of evaluations of the cipher, that
      one query may cause.
    \<^item> The bounds are stated relative to the cipher as a \<^latex>\<open>\texttt{PRF}\<close>.
      \<^latex>\<open>Section~\ref{sec:prp-bounds}\<close> restates them relative to the cipher as a \<^latex>\<open>\texttt{PRP}\<close>.
      For one forgery attempt, their collision terms have the same form as those of the cited
      papers.
      \<^latex>\<open>Sections~\ref{sec:mac-notions} and~\ref{sec:cmac}\<close> compare the constants for
      \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close>.
    \<^item> Symbols that follow a standard keep their names within the subsections on that mode. For
      \<^latex>\<open>\texttt{CCM}\<close>, @{text t}, @{text N}, @{text A} and @{text P} are the tag length in
      bytes, the nonce, the associated data and the payload of SP 800-38C. SP 800-38C names the
      size of the length field @{text q}. The definitions of \<^latex>\<open>Section~\ref{sec:mode-ccm}\<close>
      call it @{text w}, because @{text q} is the number of queries. For \<^latex>\<open>\texttt{CMAC}\<close>,
      @{text "K\<^sub>1"} and @{text "K\<^sub>2"} are the subkeys of SP 800-38B. The definitions write them
      as @{text k1} and @{text k2}.
    \<^item> In the games and theorems, @{text q} is the number of queries of the adversary @{text \<A>}.
      For an adversary with two oracles, @{text q} is the number of its encryption queries. The
      number of its decryption queries or forgery attempts is @{text "q\<^sub>v"}. @{text len}
      bounds the length of each query. @{text r} is the number of queries of a reduction.
      @{text b} is the hidden bit.
    \<^item> The predicate @{text V} selects the admissible queries of a game. In the games for MACs, it
      also selects the admissible forgeries (\<^latex>\<open>Section~\ref{sec:mac-notions}\<close>). In the games
      for AEAD modes, the predicate @{text W} selects the admissible forgeries and decryption
      queries (\<^latex>\<open>Sections~\ref{sec:aead-notions} and~\ref{sec:ind-cca}\<close>).
    \<^item> Some letters have a second meaning. @{text k} is a key of the cipher in the games. It is
      a number in the lemmas on reductions and in the proofs for \<^latex>\<open>\texttt{CBC}\<close> and the MACs.
      @{text t} is the tag length of \<^latex>\<open>\texttt{CCM}\<close> and a tag in the games for MACs. @{text n} is
      a nonce in the games for AEAD modes and a number of blocks or nodes elsewhere. A letter that
      the text of a proof introduces has its meaning only in that proof.\<close>


subsection \<open>Modes with Oracle Access to the Cipher\<close>

text \<open>A reduction to the block cipher runs a mode without the key. It asks an oracle for every
  value of the cipher. The functions below are the modes in that form. This document calls them
  the oracle versions of the modes. If they run with the oracle @{text "\<lambda>x. E x"}, they compute
  the functions of \<^latex>\<open>Section~\ref{sec:modes}\<close>.

  Three functions are parts of other functions. @{text cbc_chain_gpv} returns the last chaining
  value of a list of blocks. @{text query_all} asks one query for each block of a list.
  @{text cmac_keyed_gpv} computes \<^latex>\<open>\texttt{CMAC}\<close> from the value of the cipher at the
  block 0, which gives the subkeys. The first query of @{text cmac_gpv} is this block.
  \<^latex>\<open>\texttt{ECB}\<close> has no oracle version, because the result for it is an attack
  (\<^latex>\<open>Section~\ref{sec:ecb}\<close>).\<close>

type_synonym 'a bc_gpv = "('a, block, block) gpv"

primrec ctr_gpv :: "block \<Rightarrow> block list \<Rightarrow> block list bc_gpv" where
  "ctr_gpv c0 [] = Done []"
| "ctr_gpv c0 (x # xs) = do {
     y \<leftarrow> Pause c0 Done;
     ys \<leftarrow> ctr_gpv (c0 + 1) xs;
     Done ((x XOR y) # ys)
   }"

primrec cbc_gpv :: "block \<Rightarrow> block list \<Rightarrow> block list bc_gpv" where
  "cbc_gpv y [] = Done []"
| "cbc_gpv y (p # ps) = do {
     c \<leftarrow> Pause (p XOR y) Done;
     cs \<leftarrow> cbc_gpv c ps;
     Done (c # cs)
   }"

primrec cbc_chain_gpv :: "block \<Rightarrow> block list \<Rightarrow> block bc_gpv" where
  "cbc_chain_gpv y [] = Done y"
| "cbc_chain_gpv y (m # ms) = do {
     y' \<leftarrow> Pause (m XOR y) Done;
     cbc_chain_gpv y' ms
   }"

definition cbc_mac_gpv :: "block list \<Rightarrow> block bc_gpv" where
  "cbc_mac_gpv = cbc_chain_gpv 0"

definition cmac_keyed_gpv :: "block \<Rightarrow> byte list \<Rightarrow> block bc_gpv" where
  "cmac_keyed_gpv l m =
     (let k1 = dbl l; k2 = dbl k1;
          n = max 1 ((length m + 15) div 16);
          last_bytes = drop (16 * (n - 1)) m;
          last_block = (if length last_bytes = 16 then of_bytes last_bytes XOR k1
                        else of_bytes (cmac_pad last_bytes) XOR k2)
      in cbc_mac_gpv (blocks_of (take (16 * (n - 1)) m) @ [last_block]))"

definition cmac_gpv :: "byte list \<Rightarrow> block bc_gpv" where
  "cmac_gpv m = do { l \<leftarrow> Pause 0 Done; cmac_keyed_gpv l m }"

primrec query_all :: "block list \<Rightarrow> block list bc_gpv" where
  "query_all [] = Done []"
| "query_all (x # xs) = do {
     y \<leftarrow> Pause x Done;
     ys \<leftarrow> query_all xs;
     Done (y # ys)
   }"

definition ccm_encrypt_gpv :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list bc_gpv" where
  "ccm_encrypt_gpv t N A P = do {
     T \<leftarrow> cbc_mac_gpv (blocks_of (ccm_format t N A P));
     S \<leftarrow> query_all (map (ccm_counter N) [1..<(length P + 15) div 16 + 1]);
     S0 \<leftarrow> Pause (ccm_counter N 0) Done;
     Done (xor_bytes P (concat (map bytes_of_block S)) @
       xor_bytes (take t (bytes_of_block T)) (bytes_of_block S0))
   }"

text \<open>The oracle version of decryption checks @{const ccm_valid} before its first query. The
  check depends only on lengths, and @{text "drop t C"} has the length of the payload. Thus the
  result is the same as with the check of the recovered payload in @{const ccm_decrypt}.\<close>

definition ccm_decrypt_gpv ::
    "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list option bc_gpv" where
  "ccm_decrypt_gpv t N A C =
     (if length C < t \<or> \<not> ccm_valid t N A (drop t C) then Done None
      else do {
        let p = length C - t;
        S \<leftarrow> query_all (map (ccm_counter N) [1..<(p + 15) div 16 + 1]);
        S0 \<leftarrow> Pause (ccm_counter N 0) Done;
        let P = xor_bytes (take p C) (concat (map bytes_of_block S));
        T \<leftarrow> cbc_mac_gpv (blocks_of (ccm_format t N A P));
        Done (if take t (bytes_of_block T) = xor_bytes (drop p C) (bytes_of_block S0)
              then Some P else None)
      })"


subsection \<open>Adversaries and Reductions\<close>

text \<open>\<^latex>\<open>\label{sec:adversaries}\<close>The games of the modes have five kinds of adversaries, one for
  each type below.
    \<^item> @{text cpa_adversary} is an adversary against a confidentiality mode. Its queries are pairs
      of messages, and the answers are an IV and a ciphertext. Its result is a guess of the hidden
      bit.
    \<^item> @{text mac_adversary} is an adversary against a MAC as a pseudo-random function. Its
      queries are messages, the answers are tags, and its result is a bit.
    \<^item> @{text forger} is a forger against a MAC. Its queries are messages, the answers are tags,
      and its result is a message and a tag.
    \<^item> @{text aead_cpa_adversary} is an adversary against an AEAD mode in the
      \<^latex>\<open>\texttt{IND-CPA}\<close> game. Its queries are a nonce, associated data and two messages.
    \<^item> @{text aead_forger} is a forger against an AEAD mode. Its queries are a nonce, associated
      data and a message. Its result is a nonce, associated data and a ciphertext.

  In all cases, an inadmissible query is answered with @{const None}. Later subsections define
  seven more types. Two are for the adversaries against the Encrypt-then-MAC composition
  (\<^latex>\<open>Section~\ref{sec:etm}\<close>). Five are for the adversaries with two oracles
  (\<^latex>\<open>Sections~\ref{sec:mac-attempts} and~\ref{sec:ind-cca}\<close>).

  This subsection has three parts. The first part gives the types of the adversaries and the
  definitions of the reductions. The reductions do not depend on the games, so they come before
  the games. The second part gives the admissibility predicates of \<^latex>\<open>\texttt{CCM}\<close>. The third
  part bounds the number of queries of the reductions and proves that they terminate. Later
  proofs use it where they need a query bound or termination, and a first reading can skip it.\<close>

type_synonym 'iv cpa_adversary = "(bool, block list \<times> block list, ('iv \<times> block list) option) gpv"
type_synonym ('m, 't) mac_adversary = "(bool, 'm, 't option) gpv"
type_synonym ('m, 't) forger = "('m \<times> 't, 'm, 't option) gpv"
type_synonym ('n, 'm) aead_cpa_adversary = "(bool, 'n \<times> 'm \<times> 'm \<times> 'm, 'm option) gpv"
type_synonym ('n, 'm) aead_forger = "('n \<times> 'm \<times> 'm, 'n \<times> 'm \<times> 'm, 'm option) gpv"

text \<open>Each reduction runs the adversary and plays its game with the oracle version of the mode.
  The first argument is that oracle version.\<close>

definition cpa_reduction ::
    "('iv \<Rightarrow> block list \<Rightarrow> block list bc_gpv) \<Rightarrow> nat \<Rightarrow> 'iv::finite cpa_adversary \<Rightarrow> bool bc_gpv" where
  "cpa_reduction enc len \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     (b', _) \<leftarrow> inline (\<lambda>(s :: unit) (m0, m1).
       if length m0 = length m1 \<and> length m0 \<le> len then do {
         iv \<leftarrow> lift_spmf (spmf_of_set UNIV);
         c \<leftarrow> enc iv (if b then m0 else m1);
         Done (Some (iv, c), s)
       } else Done (None, s)) \<A> ();
     Done (b' = b)
   }"

definition mac_reduction ::
    "('m \<Rightarrow> 't bc_gpv) \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_adversary \<Rightarrow> bool bc_gpv" where
  "mac_reduction mac V \<A> = do {
     (b, _) \<leftarrow> inline (\<lambda>(s :: unit) m.
       if V m then do { t \<leftarrow> mac m; Done (Some t, s) } else Done (None, s)) \<A> ();
     Done b
   }"

text \<open>The reduction for \<^latex>\<open>\texttt{CMAC}\<close> has a state. The state is empty, or it holds the
  answer of the oracle to the block 0. The reduction asks for this answer at the first admissible
  message. Thus it asks for the subkeys only once. It has no argument for the oracle version,
  because it uses @{text cmac_keyed_gpv}.\<close>

definition cmac_callee :: "(byte list \<Rightarrow> bool) \<Rightarrow> block option \<Rightarrow> byte list \<Rightarrow>
    (block option \<times> block option, block, block) gpv" where
  "cmac_callee V s m =
     (if V m then do {
        l \<leftarrow> (case s of None \<Rightarrow> Pause 0 Done | Some l \<Rightarrow> Done l);
        t \<leftarrow> cmac_keyed_gpv l m;
        Done (Some t, Some l)
      } else Done (None, s))"

definition cmac_reduction ::
    "(byte list \<Rightarrow> bool) \<Rightarrow> (byte list, block) mac_adversary \<Rightarrow> bool bc_gpv" where
  "cmac_reduction V \<A> = do { (b, _) \<leftarrow> inline (cmac_callee V) \<A> None; Done b }"

text \<open>The next reduction turns a forger into an adversary against the MAC as a pseudo-random
  function. It checks the forgery with one more query.\<close>

definition upf_reduction :: "('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) forger \<Rightarrow> ('m, 't) mac_adversary" where
  "upf_reduction V \<A> = do {
     ((m, t), L) \<leftarrow> inline (\<lambda>L m. Pause m (\<lambda>r. Done (r, insert m L))) \<A> {};
     if V m \<and> m \<notin> L then do { r \<leftarrow> Pause m Done; Done (r = Some t) } else Done False
   }"

definition aead_cpa_reduction ::
    "('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> 'x list bc_gpv) \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
     ('n, 'x list) aead_cpa_adversary \<Rightarrow> bool bc_gpv" where
  "aead_cpa_reduction enc V \<A> = do {
     b \<leftarrow> lift_spmf coin_spmf;
     (b', _) \<leftarrow> inline (\<lambda>U (n, a, m0, m1).
       if n \<notin> U \<and> length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then do {
         c \<leftarrow> enc n a (if b then m0 else m1);
         Done (Some c, insert n U)
       } else Done (None, U)) \<A> {};
     Done (b' = b)
   }"

definition aead_ctxt_reduction ::
    "('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> 'm bc_gpv) \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> 'm option bc_gpv) \<Rightarrow>
     ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_forger \<Rightarrow> bool bc_gpv" where
  "aead_ctxt_reduction enc dec V W \<A> = do {
     ((n, a, c), (U, L)) \<leftarrow> inline (\<lambda>(U, L) (n, a, m).
       if n \<notin> U \<and> V n a m then do {
         c \<leftarrow> enc n a m;
         Done (Some c, (insert n U, insert (n, a, c) L))
       } else Done (None, (U, L))) \<A> ({}, {});
     if W n a c \<and> (n, a, c) \<notin> L then do { r \<leftarrow> dec n a c; Done (r \<noteq> None) } else Done False
   }"

text \<open>The oracle @{text rf_oracle} is a lazily sampled random function on the inputs that
  satisfy @{text V}.\<close>

definition rf_oracle :: "('m \<Rightarrow> bool) \<Rightarrow> ('m \<rightharpoonup> 't::finite) \<Rightarrow> 'm \<Rightarrow> ('t option \<times> ('m \<rightharpoonup> 't)) spmf" where
  "rf_oracle V \<sigma> m =
     (if V m then map_spmf (apfst Some) (random_function.random_oracle (spmf_of_set UNIV) \<sigma> m)
      else return_spmf (None, \<sigma>))"

text \<open>The number of calls of the cipher that \<^latex>\<open>\texttt{CCM}\<close> makes for one input is
  @{text ccm_cost}. The encryption queries that the games admit are those with valid parameters
  and at most @{text len} calls (@{text ccm_admissible}). Both depend only on the lengths of the
  nonce, the associated data and the payload.

  A forgery counts if the cost of its decryption is at most @{text len}
  (@{text ccm_forgery_ok}). The cost is that of the payload length that the ciphertext implies.
  For this purpose @{text "drop t C"} stands for the payload, because it has the length of the
  payload. Decryption rejects a forgery whose parameters are not valid or whose ciphertext is
  shorter than the tag. Such a forgery cannot win. Therefore the predicate does not exclude it
  and checks only the cost.\<close>

definition ccm_cost :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> nat" where
  "ccm_cost t N A P = length (ccm_format t N A P) div 16 + (length P + 15) div 16 + 1"

definition ccm_admissible :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_admissible t len N A P \<longleftrightarrow> ccm_valid t N A P \<and> ccm_cost t N A P \<le> len"

definition ccm_forgery_ok :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_forgery_ok t len N A C \<longleftrightarrow> ccm_cost t N A (drop t C) \<le> len"

text \<open>The switching lemma (@{text prf_le_prp} in \<^latex>\<open>Section~\ref{sec:prf}\<close>) needs the number of
  queries of a reduction and its termination. The following lemmas provide both. A reduction runs
  the adversary and answers each of its queries by a program that queries the cipher. Therefore it
  makes at most @{text "q \<cdot> k"} queries if the adversary makes at most @{text q} and every answer
  takes at most @{text k}. Counting is done in the natural numbers, embedded into @{typ enat}.\<close>

lemma any_bounded_mono:
  assumes "interaction_any_bounded_by g (enat n)" and "n \<le> m"
  shows "interaction_any_bounded_by g (enat m)"
  using assms interaction_bounded_by_mono by fastforce

lemma any_bounded_bind:
  assumes "interaction_any_bounded_by g (enat n)"
    and "\<And>x. interaction_any_bounded_by (f x) (enat m)"
  shows "interaction_any_bounded_by (g \<bind> f) (enat (n + m))"
proof -
  have "interaction_any_bounded_by (g \<bind> f) (enat n + (\<Squnion>x \<in> results'_gpv g. enat m))"
    by (rule interaction_bounded_by_bindI[OF assms(1)]) (rule assms(2))
  moreover have "(\<Squnion>x \<in> results'_gpv g. enat m) \<le> enat m"
    by (rule SUP_least) simp
  ultimately have "interaction_any_bounded_by (g \<bind> f) (enat n + enat m)"
    by (rule interaction_bounded_by_mono[OF _ add_left_mono])
  then show ?thesis by simp
qed

lemma any_bounded_bind_Done:
  assumes "interaction_any_bounded_by g (enat n)" and "\<And>x. \<exists>y. f x = Done y"
  shows "interaction_any_bounded_by (g \<bind> f) (enat n)"
proof -
  have "interaction_any_bounded_by (f x) (enat 0)" for x
    using assms(2)[of x] by auto
  then have "interaction_any_bounded_by (g \<bind> f) (enat (n + 0))"
    by (rule any_bounded_bind[OF assms(1)])
  then show ?thesis by simp
qed

lemma bounded_bind_Done:
  assumes "interaction_bounded_by P g n"
  shows "interaction_bounded_by P (g \<bind> (\<lambda>_. Done ())) n"
proof -
  have "interaction_bounded_by P (g \<bind> (\<lambda>_. Done ())) (n + (SUP x\<in>results'_gpv g. 0))"
    by (rule interaction_bounded_by_bindI[OF assms, where m = "\<lambda>_. 0"]) simp
  moreover have "(SUP x\<in>results'_gpv g. (0 :: enat)) = 0"
    by (rule antisym) (auto intro: SUP_least)
  ultimately show ?thesis by simp
qed

lemma any_bounded_Pause_bind:
  assumes "\<And>y. interaction_any_bounded_by (f y) (enat m)"
  shows "interaction_any_bounded_by (Pause x Done \<bind> f) (enat (Suc m))"
proof -
  have "interaction_any_bounded_by (Pause x Done) (enat 1)"
    by (simp add: one_enat_def)
  from any_bounded_bind[OF this assms] show ?thesis
    by (simp only: Suc_eq_plus1_left)
qed

lemma any_bounded_inline:
  assumes "interaction_any_bounded_by \<A> (enat q)"
    and "\<And>s x. interaction_any_bounded_by (callee s x) (enat k)"
  shows "interaction_any_bounded_by (inline callee \<A> s) (enat (q * k))"
proof -
  have "interaction_any_bounded_by (inline callee \<A> s) (enat q * enat k)"
    by (rule interaction_bounded_by_inline[OF assms(1)]) (simp_all add: assms(2))
  then show ?thesis by simp
qed

lemma lossless_inline_all:
  assumes "lossless_gpv \<I>_full \<A>" and "\<And>s x. lossless_gpv \<I>_full (callee s x)"
  shows "lossless_gpv \<I>_full (inline callee \<A> s)"
  by (rule lossless_inline[where \<I> = \<I>_full]) (simp_all add: assms)

text \<open>The next lemma is the coupling of step (B) for an interface that admits every query. It
  is lemma @{text exec_gpv_oracle_bisim_bad} of CryptHOL with the trivial invariant.
  \<^latex>\<open>Section~\ref{sec:cca-composition}\<close> uses it for adversaries with two
  oracles. For these adversaries, the interface is @{text "\<I>_full \<oplus>\<^sub>\<I> \<I>_full"}.\<close>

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

text \<open>The oracle versions of \<^latex>\<open>\texttt{CTR}\<close>, \<^latex>\<open>\texttt{CBC}\<close> and \<^latex>\<open>\texttt{CBC-MAC}\<close>
  make one query for each block, and so does @{text query_all}. These programs terminate.\<close>

lemma ctr_gpv_bounded: "interaction_any_bounded_by (ctr_gpv c0 xs) (enat (length xs))"
  by (induction xs arbitrary: c0) (auto simp: one_enat_def intro!: any_bounded_bind_Done)

lemma cbc_gpv_bounded: "interaction_any_bounded_by (cbc_gpv y xs) (enat (length xs))"
  by (induction xs arbitrary: y) (auto simp: one_enat_def intro!: any_bounded_bind_Done)

lemma cbc_chain_gpv_bounded: "interaction_any_bounded_by (cbc_chain_gpv y xs) (enat (length xs))"
  by (induction xs arbitrary: y) (auto simp: one_enat_def intro!: any_bounded_bind_Done)

lemma cbc_mac_gpv_bounded: "interaction_any_bounded_by (cbc_mac_gpv xs) (enat (length xs))"
  unfolding cbc_mac_gpv_def by (rule cbc_chain_gpv_bounded)

lemma query_all_bounded: "interaction_any_bounded_by (query_all xs) (enat (length xs))"
  by (induction xs) (auto simp: one_enat_def intro!: any_bounded_bind_Done)

lemma ctr_gpv_lossless: "lossless_gpv \<I>_full (ctr_gpv c0 xs)"
  by (induction xs arbitrary: c0) (auto intro!: lossless_bind_gpvI)

lemma cbc_gpv_lossless: "lossless_gpv \<I>_full (cbc_gpv y xs)"
  by (induction xs arbitrary: y) (auto intro!: lossless_bind_gpvI)

lemma cbc_chain_gpv_lossless: "lossless_gpv \<I>_full (cbc_chain_gpv y xs)"
  by (induction xs arbitrary: y) (auto intro!: lossless_bind_gpvI)

lemma cbc_mac_gpv_lossless: "lossless_gpv \<I>_full (cbc_mac_gpv xs)"
  unfolding cbc_mac_gpv_def by (rule cbc_chain_gpv_lossless)

lemma query_all_lossless: "lossless_gpv \<I>_full (query_all xs)"
  by (induction xs) (auto intro!: lossless_bind_gpvI)

text \<open>These lemmas bound the reductions. If the program for an admissible query makes at most
  @{text k} queries, the reduction makes at most @{text "q \<cdot> k"} queries. The reduction for
  forgeries of an AEAD mode adds one decryption.\<close>

lemma cpa_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
    and "\<And>iv m. length m \<le> len \<Longrightarrow> interaction_any_bounded_by (enc iv m) (enat k)"
  shows "interaction_any_bounded_by (cpa_reduction enc len \<A>) (enat (q * k))"
  unfolding cpa_reduction_def interaction_bounded_by_bind_lift_spmf
  by (intro ballI any_bounded_bind_Done any_bounded_inline[OF assms(1)])
    (auto split: prod.splits if_splits intro!: any_bounded_bind_Done assms(2))

lemma mac_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
    and "\<And>x. V x \<Longrightarrow> interaction_any_bounded_by (mac x) (enat k)"
  shows "interaction_any_bounded_by (mac_reduction mac V \<A>) (enat (q * k))"
  unfolding mac_reduction_def
  by (intro any_bounded_bind_Done any_bounded_inline[OF assms(1)])
    (auto split: prod.splits if_splits intro!: any_bounded_bind_Done assms(2))

lemma aead_cpa_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
    and "\<And>n a m. V n a m \<Longrightarrow> interaction_any_bounded_by (enc n a m) (enat k)"
  shows "interaction_any_bounded_by (aead_cpa_reduction enc V \<A>) (enat (q * k))"
  unfolding aead_cpa_reduction_def interaction_bounded_by_bind_lift_spmf
  by (intro ballI any_bounded_bind_Done any_bounded_inline[OF assms(1)])
    (auto split: prod.splits if_splits intro!: any_bounded_bind_Done assms(2))

lemma aead_ctxt_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
    and "\<And>n a m. V n a m \<Longrightarrow> interaction_any_bounded_by (enc n a m) (enat k)"
    and "\<And>n a c. W n a c \<Longrightarrow> interaction_any_bounded_by (dec n a c) (enat k)"
  shows "interaction_any_bounded_by (aead_ctxt_reduction enc dec V W \<A>) (enat ((q + 1) * k))"
  unfolding aead_ctxt_reduction_def add_mult_distrib mult_1_left
  by (intro any_bounded_bind any_bounded_inline[OF assms(1)])
    (auto split: prod.splits if_splits intro!: any_bounded_bind_Done assms(2,3))

lemma cpa_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>" and "\<And>iv m. lossless_gpv \<I>_full (enc iv m)"
  shows "lossless_gpv \<I>_full (cpa_reduction enc len \<A>)"
  unfolding cpa_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all[OF assms(1)])
    (auto simp: split_def split: if_splits intro!: lossless_bind_gpvI assms(2))

lemma mac_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>" and "\<And>x. lossless_gpv \<I>_full (mac x)"
  shows "lossless_gpv \<I>_full (mac_reduction mac V \<A>)"
  unfolding mac_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all[OF assms(1)])
    (auto simp: split_def split: if_splits intro!: lossless_bind_gpvI assms(2))

lemma aead_cpa_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>" and "\<And>n a m. lossless_gpv \<I>_full (enc n a m)"
  shows "lossless_gpv \<I>_full (aead_cpa_reduction enc V \<A>)"
  unfolding aead_cpa_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all[OF assms(1)])
    (auto simp: split_def split: if_splits intro!: lossless_bind_gpvI assms(2))

lemma aead_ctxt_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>" and "\<And>n a m. lossless_gpv \<I>_full (enc n a m)"
    and "\<And>n a c. lossless_gpv \<I>_full (dec n a c)"
  shows "lossless_gpv \<I>_full (aead_ctxt_reduction enc dec V W \<A>)"
  unfolding aead_ctxt_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all[OF assms(1)])
    (auto simp: split_def split: if_splits intro!: lossless_bind_gpvI assms(2,3))

text \<open>For the modes with one query per block, @{text k} is the maximal number of blocks.\<close>

lemma ctr_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
  shows "interaction_any_bounded_by (cpa_reduction ctr_gpv len \<A>) (enat (q * len))"
  by (rule cpa_reduction_bounded[OF assms]) (rule any_bounded_mono[OF ctr_gpv_bounded])

lemma cbc_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)"
  shows "interaction_any_bounded_by (cpa_reduction cbc_gpv len \<A>) (enat (q * len))"
  by (rule cpa_reduction_bounded[OF assms]) (rule any_bounded_mono[OF cbc_gpv_bounded])

lemma cbc_mac_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> (enat q)" and "\<And>x. V x \<Longrightarrow> length x \<le> len"
  shows "interaction_any_bounded_by (mac_reduction cbc_mac_gpv V \<A>) (enat (q * len))"
  by (rule mac_reduction_bounded[OF assms(1)])
    (rule any_bounded_mono[OF cbc_mac_gpv_bounded assms(2)])

lemma ctr_reduction_lossless:
  "lossless_gpv \<I>_full \<A> \<Longrightarrow> lossless_gpv \<I>_full (cpa_reduction ctr_gpv len \<A>)"
  by (rule cpa_reduction_lossless[OF _ ctr_gpv_lossless])

lemma cbc_reduction_lossless:
  "lossless_gpv \<I>_full \<A> \<Longrightarrow> lossless_gpv \<I>_full (cpa_reduction cbc_gpv len \<A>)"
  by (rule cpa_reduction_lossless[OF _ cbc_gpv_lossless])

lemma cbc_mac_reduction_lossless:
  "lossless_gpv \<I>_full \<A> \<Longrightarrow> lossless_gpv \<I>_full (mac_reduction cbc_mac_gpv V \<A>)"
  by (rule mac_reduction_lossless[OF _ cbc_mac_gpv_lossless])


subsection \<open>Auxiliary Lemmas\<close>

text \<open>The proofs of several modes use the lemmas of this subsection.\<close>

text \<open>The next lemmas are about XOR on blocks. XOR with a fixed block can be canceled. The
  one-time pad on one block maps the uniform distribution to itself.\<close>

lemma xor_left_cancel_block: "((x :: block) XOR a = x XOR b) \<longleftrightarrow> a = b"
  by (auto simp: bit_eq_iff bit_xor_iff)

lemma xor_right_cancel_block: "(a XOR (x :: block) = b XOR x) \<longleftrightarrow> a = b"
  by (auto simp: bit_eq_iff bit_xor_iff)

lemma xor_uniform_block:
    "map_spmf (\<lambda>y. x XOR y) (spmf_of_set UNIV) = spmf_of_set (UNIV :: block set)"
proof -
  have "inj (\<lambda>y :: block. x XOR y)"
    by (rule injI) (simp add: xor_left_cancel_block)
  moreover have "range (\<lambda>y :: block. x XOR y) = UNIV"
    by (auto intro: image_eqI[where x = "x XOR _"])
  ultimately show ?thesis
    by simp
qed

text \<open>If one event implies another event on the support of a distribution, then the first event
  is at most as probable as the second event.\<close>

lemma measure_spmf_mono_support:
  "(\<And>x. x \<in> set_spmf p \<Longrightarrow> P x \<Longrightarrow> Q x) \<Longrightarrow>
    measure (measure_spmf p) {x. P x} \<le> measure (measure_spmf p) {x. Q x}"
  by (rule measure_spmf.finite_measure_mono_AE) auto

text \<open>Two terminating distributions have a coupling for every relation that holds for all pairs
  of their outcomes.\<close>

lemma rel_spmf_lossless:
  assumes "lossless_spmf p" and "lossless_spmf q"
    and "\<And>x y. x \<in> set_spmf p \<Longrightarrow> y \<in> set_spmf q \<Longrightarrow> R x y"
  shows "rel_spmf R p q"
proof -
  have "rel_spmf R (map_spmf fst (pair_spmf p q)) (map_spmf snd (pair_spmf p q))"
    unfolding spmf_rel_map by (rule rel_spmf_reflI) (auto intro: assms(3))
  then show ?thesis
    using assms(1,2) by (simp add: lossless_weight_spmfD)
qed

subsection \<open>Block Ciphers\<close>

text \<open>The locale fixes a block cipher on 128-bit blocks together with a key generator. The
  cipher is injective for every key, and therefore a permutation of the blocks. The key generator
  always returns a key. The attack on \<^latex>\<open>\texttt{ECB}\<close> uses both assumptions. The termination
  of the reductions for Encrypt-then-MAC uses the second one. AES with each of its three key
  lengths is an instance (\<^latex>\<open>Section~\ref{sec:aes-inst}\<close>).\<close>

locale block_cipher =
  fixes key_gen :: "'key spmf"
    and cipher :: "'key \<Rightarrow> block \<Rightarrow> block"
  assumes lossless_key_gen: "lossless_spmf key_gen"
    and inj_cipher: "inj (cipher k)"
begin \<comment> \<open>begin-locale \<open>block_cipher\<close>\<close>

abbreviation inv_cipher :: "'key \<Rightarrow> block \<Rightarrow> block" where
  "inv_cipher k \<equiv> Hilbert_Choice.inv (cipher k)"


subsection \<open>Pseudo-Random Functions and Permutations\<close>

text \<open>\<^latex>\<open>\label{sec:prf}\<close>The advantage of an adversary against the cipher as a pseudo-random
  function is @{text cipher_prf.advantage}. It measures how well the adversary distinguishes the
  cipher under a random key from a random function. The advantage against the cipher as a
  pseudo-random permutation (@{text prp_advantage}) has a random permutation in the place of the
  random function. The second is the usual assumption on a block cipher. The proofs for the modes
  need the first. The switching lemma \<^citep>\<open>BR06\<close> bounds the first by the second.\<close>

sublocale cipher_prf: "prf" key_gen cipher "spmf_of_set (UNIV :: block set)" .

sublocale cipher_rp: rp_rf "UNIV :: block set"
  by unfold_locales simp_all

text \<open>The \<^latex>\<open>\texttt{PRF}\<close> game is that of \<^citet>\<open>LSB17\<close>, instantiated with the cipher, the key
  generator and the uniform distribution on blocks. The next lemmas restate the definitions of
  the library. They give the keyed oracle, the random function, the two games and the
  advantage.\<close>

lemma prf_oracle_eq: "cipher_prf.prf_oracle k \<sigma> x = return_spmf (cipher k x, ())"
  by (fact cipher_prf.prf_oracle_def)

lemma random_oracle_eq:
  "cipher_prf.random_oracle \<sigma> x =
     (case \<sigma> x of
        Some y \<Rightarrow> return_spmf (y, \<sigma>)
      | None \<Rightarrow> do {
          y \<leftarrow> spmf_of_set UNIV;
          return_spmf (y, \<sigma>(x \<mapsto> y))
        })"
  by (simp add: cipher_prf.random_oracle_def)

lemma prf_game_0_eq:
  "cipher_prf.game_0 \<A> = do {
     k \<leftarrow> key_gen;
     (b, _) \<leftarrow> exec_gpv (cipher_prf.prf_oracle k) \<A> ();
     return_spmf b
   }"
  by (fact cipher_prf.game_0_def)

lemma prf_game_1_eq:
  "cipher_prf.game_1 \<A> = do {
     (b, _) \<leftarrow> exec_gpv cipher_prf.random_oracle \<A> Map.empty;
     return_spmf b
   }"
  by (fact cipher_prf.game_1_def)

lemma prf_advantage_eq:
  "cipher_prf.advantage \<A> =
     \<bar>spmf (cipher_prf.game_0 \<A>) True - spmf (cipher_prf.game_1 \<A>) True\<bar>"
  by (fact cipher_prf.advantage_def)

text \<open>The game with a random permutation runs the adversary with a lazily sampled random
  permutation in the place of the random function. In the library, one definition with a flag
  gives both games (@{text "cipher_rp.game"}). The next lemmas state the two instances. The game
  with the random permutation is @{text "cipher_rp.prp_game"}, an abbreviation of
  @{text "cipher_rp.game True"}.\<close>

lemma rp_game_eq:
  "cipher_rp.prp_game \<A> = run_gpv cipher_rp.rp.random_permutation \<A> Map.empty"
  by (simp add: cipher_rp.game_def)

lemma rf_game_eq:
  "cipher_rp.prf_game \<A> = run_gpv cipher_prf.random_oracle \<A> Map.empty"
  by (simp add: cipher_rp.game_def)

definition prp_advantage :: "bool bc_gpv \<Rightarrow> real" where
  "prp_advantage \<A> = \<bar>spmf (cipher_prf.game_0 \<A>) True - spmf (cipher_rp.prp_game \<A>) True\<bar>"

text \<open>The term @{text "q\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"} is that of the formalization of the switching lemma
  by \<^citet>\<open>LSB17\<close>, which the proof uses. The lemma of \<^citet>\<open>BR06\<close> has the term
  @{text "q(q - 1)/2\<^sup>1\<^sup>2\<^sup>9"}, which is smaller by a factor of about two. In the theorem,
  @{text q} is the number of queries of an adversary against the cipher.
  \<^latex>\<open>Section~\ref{sec:prp-bounds}\<close> applies the theorem to reductions, where this number is
  @{text r}.\<close>

theorem prf_le_prp:
  assumes "interaction_any_bounded_by \<A> q" and "lossless_gpv \<I>_full \<A>"
  shows "cipher_prf.advantage \<A> \<le> prp_advantage \<A> + q * q / 2 ^ 128"
proof -
  have "cipher_rp.\<I> = \<I>_full"
    by (rule \<I>_eqI) simp_all
  then have rp: "cipher_rp.advantage \<A> \<le> real q * real q / 2 ^ 128"
    using cipher_rp.rp_rf[OF assms(1)] assms(2) by (simp add: card_word)
  have "cipher_rp.prf_game \<A> = cipher_prf.game_1 \<A>"
    by (simp add: cipher_rp.game_def cipher_prf.game_1_def map_spmf_conv_bind_spmf split_def)
  then have "cipher_prf.advantage \<A> \<le> prp_advantage \<A> + cipher_rp.advantage \<A>"
    unfolding cipher_prf.advantage_def prp_advantage_def cipher_rp.advantage_def
    by (intro order_trans[OF _ abs_triangle_ineq]) simp
  with rp show ?thesis
    by linarith
qed


subsection \<open>Indistinguishability under Chosen-Plaintext Attack\<close>

text \<open>\<^latex>\<open>\label{sec:ind-cpa}\<close>The game is the left-or-right game of \<^citet>\<open>BDJR97\<close> for a confidentiality
  mode with a uniformly random initial value. The adversary submits two messages of the same number
  of blocks, at most @{text len}. It receives the IV and the encryption of the first message if the
  hidden bit is set, and of the second otherwise. Its advantage is the distance of its success
  probability from one half. Therefore it lies between 0 and 1/2.\<close>

definition lr_oracle :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow> 'key \<Rightarrow> bool \<Rightarrow>
    (block list \<times> block list, ('iv \<times> block list) option, unit) callee" where
  "lr_oracle M len k b = (\<lambda>s (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then
       map_spmf (\<lambda>iv. (Some (iv, mode_encrypt M (cipher k) iv (if b then m0 else m1)), s))
         (spmf_of_set UNIV)
     else return_spmf (None, s))"

definition ind_cpa_game :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow> 'iv cpa_adversary \<Rightarrow> bool spmf"
  where
  "ind_cpa_game M len \<A> = do {
     k \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (lr_oracle M len k b) \<A> ();
     return_spmf (b' = b)
   }"

definition ind_cpa_advantage :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow> 'iv cpa_adversary \<Rightarrow> real"
  where
  "ind_cpa_advantage M len \<A> = \<bar>spmf (ind_cpa_game M len \<A>) True - 1 / 2\<bar>"


subsection \<open>ECB is not IND-CPA\<close>

text \<open>\<^latex>\<open>\label{sec:ecb}\<close>A single query is sufficient \<^citep>\<open>\<open>Chapter 3\<close> in Rog11\<close>. The
  adversary submits two messages.
  One message has two equal blocks, and the other has two different blocks. The ciphertext blocks
  are equal exactly in the first case, because the cipher is a permutation. For a length bound of
  at least two blocks, the adversary always wins. Therefore its advantage is 1/2, the largest
  possible value.\<close>

definition ecb_adversary :: "unit cpa_adversary" where
  "ecb_adversary = Pause ([0, 0], [0, 1])
     (\<lambda>r. Done (case r of Some (_, [c0, c1]) \<Rightarrow> c0 = c1 | _ \<Rightarrow> False))"

theorem ecb_not_ind_cpa:
  assumes "2 \<le> len"
  shows "ind_cpa_advantage \<E>\<C>\<B> len ecb_adversary = 1 / 2"
proof -
  have neq: "cipher k 0 \<noteq> cipher k 1" for k
    using inj_cipher[of k] by (simp add: inj_eq)
  have win: "(case map (cipher k) (if b then [0, 0] else [0, 1]) of
      [c0, c1] \<Rightarrow> c0 = c1 | _ \<Rightarrow> False) = b" for k b
    using neq[of k] by (cases b) simp_all
  have "ind_cpa_game \<E>\<C>\<B> len ecb_adversary = return_spmf True"
    using assms
    by (simp add: ind_cpa_game_def ecb_adversary_def lr_oracle_def ecb_def bind_spmf_const
        lossless_key_gen lossless_weight_spmfD map_spmf_conv_bind_spmf UNIV_unit
        spmf_of_set_singleton win)
  then show ?thesis
    by (simp add: ind_cpa_advantage_def)
qed


text \<open>In contrast, \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> with a random IV are \<^latex>\<open>\texttt{IND-CPA}\<close>:
  theorems @{text ctr_ind_cpa} and @{text cbc_ind_cpa} in
  \<^latex>\<open>Sections~\ref{sec:ctr} and~\ref{sec:cbc}\<close>. These theorems hold for adversaries that
  terminate and make at most @{text q} queries of at most @{text len} blocks each. The theorem
  for \<^latex>\<open>\texttt{CTR}\<close> also assumes that @{text len} is at most @{text "2\<^sup>1\<^sup>2\<^sup>8"}. Both proofs
  replace the cipher by a
  random function, at the cost of its \<^latex>\<open>\texttt{PRF}\<close> advantage. With a random function, the
  answers are uniform blocks, independent of the hidden bit, as long as no input of the random
  function repeats. The collision terms bound the probability of a repetition:
    \<^item> @{text "len \<cdot> q\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"} for \<^latex>\<open>\texttt{CTR}\<close>, where only the runs of counter blocks
      of two queries can overlap.
    \<^item> @{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9"} for \<^latex>\<open>\texttt{CBC}\<close>, where any two cipher inputs can collide.

  The bounds of \<^citet>\<open>BDJR97\<close> have the same form. Their Theorem 11 is for counter mode with a
  random start value, which is \<^latex>\<open>\texttt{CTR}\<close> as defined here. Their Lemma 16 and Theorem 17
  are for \<^latex>\<open>\texttt{CBC}\<close>. In the advantage convention of this document, the collision term for
  \<^latex>\<open>\texttt{CTR}\<close> is about two times their term. The term for \<^latex>\<open>\texttt{CBC}\<close> is about
  the same as their term. Therefore the constant for \<^latex>\<open>\texttt{CTR}\<close> is not the best possible.\<close>



subsection \<open>Security of Message Authentication Codes\<close>

text \<open>\<^latex>\<open>\label{sec:mac-notions}\<close>Two notions are defined for a MAC whose inputs are
  restricted to those that satisfy @{text V}:
    \<^item> pseudo-random function: the adversary cannot tell the MAC under a random key from a random
      function on the admissible inputs;
    \<^item> unpredictable function: after seeing tags of its choice, the adversary cannot produce the
      tag of an admissible message that it has not asked for. This is the unforgeability of
      \<^citet>\<open>BKR00\<close>, with one forgery at the end.\<close>

definition mac_oracle ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> ('m, 't option, unit) callee"
  where
  "mac_oracle M V k = (\<lambda>s m. return_spmf (if V m then Some (mac_tag M (cipher k) m) else None, s))"

definition mac_prf_advantage ::
    "(block, 'm, 't::finite) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) mac_adversary \<Rightarrow> real" where
  "mac_prf_advantage M V \<A> =
     \<bar>spmf (bind_spmf key_gen (\<lambda>k. run_gpv (mac_oracle M V k) \<A> ())) True
      - spmf (run_gpv (rf_oracle V) \<A> Map.empty) True\<bar>"

definition tag_oracle ::
    "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow> ('m, 't option, 'm set) callee"
  where
  "tag_oracle M V k = (\<lambda>L m.
     return_spmf (if V m then Some (mac_tag M (cipher k) m) else None, insert m L))"

definition upf_game :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) forger \<Rightarrow> bool spmf" where
  "upf_game M V \<A> = do {
     k \<leftarrow> key_gen;
     ((m, t), L) \<leftarrow> exec_gpv (tag_oracle M V k) \<A> {};
     return_spmf (V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t)
   }"

definition upf_advantage :: "(block, 'm, 't) mac_mode \<Rightarrow> ('m \<Rightarrow> bool) \<Rightarrow> ('m, 't) forger \<Rightarrow> real" where
  "upf_advantage M V \<A> = spmf (upf_game M V \<A>) True"

text \<open>A MAC that is a pseudo-random function is unforgeable
  \<^citep>\<open>\<open>Proposition 2.7\<close> in BKR00\<close>. The value of a random function at a new input is
  guessed with probability one over the number of tags. This holds for every MAC and every forger.\<close>

theorem prf_imp_upf:
  fixes M :: "(block, 'm, 't::finite) mac_mode"
  shows "upf_advantage M V \<A>
    \<le> mac_prf_advantage M V (upf_reduction V \<A>) + 1 / card (UNIV :: 't set)"
proof -
  let ?B = "upf_reduction V \<A>"
  txt \<open>Real world: if the MAC is the oracle, the reduction plays the forgery game.\<close>
  have real_k: "run_gpv (mac_oracle M V k) ?B () = exec_gpv (tag_oracle M V k) \<A> {} \<bind>
      (\<lambda>((m, t), L). return_spmf (V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t))" for k
  proof -
    have "rel_spmf (\<lambda>(a, s1) (b, s2). a = b \<and> fst s1 = s2)
        (exec_gpv (\<lambda>p y. return_spmf (if V y then Some (mac_tag M (cipher k) y) else None,
          insert y (fst p), ())) \<A> ({}, ()))
        (exec_gpv (tag_oracle M V k) \<A> {})"
      by (rule exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. fst s1 = s2"]) (auto simp: tag_oracle_def)
    then have "rel_spmf (=) (run_gpv (mac_oracle M V k) ?B ())
        (exec_gpv (tag_oracle M V k) \<A> {} \<bind>
          (\<lambda>((m, t), L). return_spmf (V m \<and> m \<notin> L \<and> mac_tag M (cipher k) m = t)))"
      by (simp add: upf_reduction_def exec_gpv_bind exec_gpv_inline split_def o_def mac_oracle_def
          map_spmf_conv_bind_spmf if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] cong: if_cong)
        (rule rel_spmf_bindI, assumption, auto)
    then show ?thesis by (simp only: spmf_rel_eq)
  qed
  txt \<open>Ideal world: the reduction keeps the set @{text L} of its queries next to the table of
    the random function. The domain of the table stays inside @{text L}. Therefore the final
    query is new to the table, and its value is a uniform guess.\<close>
  let ?O = "\<lambda>p y. rf_oracle V (snd p) y \<bind> (\<lambda>r. return_spmf (fst r, insert y (fst p), snd r))"
  let ?F = "\<lambda>y. if V (fst (fst y)) \<and> fst (fst y) \<notin> fst (snd y)
    then map_spmf (\<lambda>p. fst p = Some (snd (fst y))) (rf_oracle V (snd (snd y)) (fst (fst y)))
    else return_spmf False"
  have ideal_eq: "run_gpv (rf_oracle V) ?B Map.empty = exec_gpv ?O \<A> ({}, Map.empty) \<bind> ?F"
    by (simp add: upf_reduction_def exec_gpv_bind exec_gpv_inline split_def o_def
        map_spmf_conv_bind_spmf if_distrib[where f = "\<lambda>g. exec_gpv _ g _"] cong: if_cong)
      (intro bind_spmf_cong refl, simp)
  have inv: "callee_invariant_on ?O (\<lambda>(L, \<sigma>). dom \<sigma> \<subseteq> L) \<I>_full"
    by unfold_locales
      (auto simp: rf_oracle_def random_function.random_oracle_def subset_iff domIff
        split: option.splits if_splits)
  have guess:
      "spmf (map_spmf (\<lambda>p. fst p = Some t) (rf_oracle V \<sigma> m)) True = 1 / card (UNIV :: 't set)"
    if "V m" and "m \<notin> dom \<sigma>" for t m and \<sigma> :: "'m \<rightharpoonup> 't"
  proof -
    have "map_spmf (\<lambda>p. fst p = Some t) (rf_oracle V \<sigma> m) = map_spmf (\<lambda>y. y = t) (spmf_of_set UNIV)"
      using that by (simp add: rf_oracle_def random_function.random_oracle_def domIff
          map_spmf_conv_bind_spmf)
    then show ?thesis
      by (simp add: spmf_map measure_spmf_of_set vimage_def)
  qed
  have ideal: "spmf (run_gpv (rf_oracle V) ?B Map.empty) True \<le> 1 / card (UNIV :: 't set)"
    unfolding ideal_eq
  proof (rule spmf_bind_leI)
    fix y
    assume "y \<in> set_spmf (exec_gpv ?O \<A> ({}, Map.empty))"
    then have "dom (snd (snd y)) \<subseteq> fst (snd y)"
      using callee_invariant_on.exec_gpv_invariant[OF inv, of "fst y" "snd y"] by
          (simp add: split_def)
    then show "spmf (?F y) True \<le> 1 / card (UNIV :: 't set)"
      by (auto intro: guess[THEN eq_refl])
  qed simp
  have "upf_advantage M V \<A> = spmf (key_gen \<bind> (\<lambda>k. run_gpv (mac_oracle M V k) ?B ())) True"
    by (simp add: upf_advantage_def upf_game_def real_k split_def)
  with ideal show ?thesis
    unfolding mac_prf_advantage_def by linarith
qed

text \<open>The game admits a single forgery attempt. \<^latex>\<open>Section~\ref{sec:mac-attempts}\<close> gives
  two bounds for @{text "q\<^sub>v"} attempts. The first bound follows from the theorem above:
  @{text "q\<^sub>v"} attempts succeed with at most @{text "q\<^sub>v"} times the probability of one attempt.
  Lemma @{text upf.advantage_advantage1} of \<^citet>\<open>LSB17\<close> proves this for their game, which has no
  predicate @{text V}. Theorem @{text upfs_le_upf} proves it for a game with several attempts and
  the predicate @{text V}. Both proofs use the theory @{text Guessing_Many_One} of the library.

  The second bound is direct (theorem @{text prf_imp_upfs}). It is the \<^latex>\<open>\texttt{PRF}\<close>
  advantage of a reduction plus @{text "q\<^sub>v"} divided by the number of tags. Its proof needs a
  potential on the attempts that the reduction records.\<close>

text \<open>\<^latex>\<open>\texttt{CBC-MAC}\<close> is a pseudo-random function on every prefix-free set of nonempty
  messages of at most @{text len} blocks (theorem @{text cbc_mac_prf} in
  \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>). Therefore it is unforgeable on every such set (theorem
  @{text cbc_mac_upf}). The messages of one fixed positive length are such a set
  (@{text cbc_mac_prf_fixed}, @{text cbc_mac_upf_fixed}).

  The collision term @{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9"} of @{text cbc_mac_prf} is relative to a random
  function in the place of the cipher. In this setting and for one fixed length,
  \<^citet>\<open>\<open>Theorem 3.1\<close> in BKR00\<close> prove the term @{text "1.5 \<cdot> (q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"}. This
  term is three times the term here.
  \<^citet>\<open>\<open>Theorem 9\<close> in BR04\<close> prove @{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"} relative to a random
  permutation. The theorem relative to a pseudo-random permutation in
  \<^latex>\<open>Section~\ref{sec:prp-bounds}\<close> has 1.5 times this term, because it adds the term of the
  switching lemma.

  \<^citet>\<open>\<open>Theorem 3\<close> in BPR05\<close> prove a term that is roughly linear in @{text len}, also relative to
  a random permutation. Their bound does not hold relative to a random function. Therefore it does
  not improve the statement of @{text cbc_mac_prf}.\<close>


text \<open>The forger reduction asks one query more than the forger and stays lossless.\<close>

lemma upf_reduction_bounded:
  fixes q :: nat
  assumes "interaction_any_bounded_by \<A> q"
  shows "interaction_any_bounded_by (upf_reduction V \<A>) (q + 1)"
proof -
  have b1: "\<And>m L. interaction_any_bounded_by (Pause m (\<lambda>r. Done (r, insert m L))) 1"
    by (simp add: one_enat_def)
  have b0: "interaction_any_bounded_by
      (inline (\<lambda>L m. Pause m (\<lambda>r. Done (r, insert m L))) \<A> L0) (enat q * 1)" for L0
    by (rule interaction_bounded_by_inline[OF assms b1]) simp
  have "interaction_any_bounded_by (upf_reduction V \<A>) (enat q * 1 + (\<Squnion>x \<in> results'_gpv
      (inline (\<lambda>L m. Pause m (\<lambda>r. Done (r, insert m L))) \<A> {}). 1))"
    unfolding upf_reduction_def
    by (rule interaction_bounded_by_bindI[OF b0]) (auto simp: split_def one_enat_def)
  moreover have "(\<Squnion>x \<in> results'_gpv
      (inline (\<lambda>L m. Pause m (\<lambda>r. Done (r, insert m L))) \<A> {}). 1) \<le> (1 :: enat)"
    by (rule SUP_least) simp
  ultimately have "interaction_any_bounded_by (upf_reduction V \<A>) (enat q * 1 + 1)"
    by (rule interaction_bounded_by_mono[OF _ add_left_mono])
  then show ?thesis by (simp add: one_enat_def)
qed

lemma upf_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "lossless_gpv \<I>_full (upf_reduction V \<A>)"
proof -
  have "lossless_gpv \<I>_full (inline (\<lambda>L m. Pause m (\<lambda>r. Done (r, insert m L))) \<A> L0)" for L0
    by (rule lossless_inline[where \<I> = \<I>_full]) (simp_all add: assms)
  then show ?thesis
    unfolding upf_reduction_def by (auto simp: split_def intro!: lossless_bind_gpvI)
qed

text \<open>A MAC can take its message through an encoding. The MAC @{text "mac_encode f T"} applies
  the MAC @{text T} to the encoding @{text "f x"} of a message @{text x}. Let the encoding be
  injective. Then a forger against @{text "mac_encode f T"} is a forger against @{text T} that
  encodes its queries and its forgery. The two forgers have the same advantage.\<close>

definition mac_encode :: "('a \<Rightarrow> 'm) \<Rightarrow> ('b, 'm, 't) mac_mode \<Rightarrow> ('b, 'a, 't) mac_mode" where
  "mac_encode f T = MAC_Mode (\<lambda>E x. mac_tag T E (f x))"

definition encode_forger :: "('a \<Rightarrow> 'm) \<Rightarrow> ('a, 't) forger \<Rightarrow> ('m, 't) forger" where
  "encode_forger f \<A> = map_gpv' (map_prod f id) f id \<A>"

lemma encode_forger_bounded:
  assumes "interaction_any_bounded_by \<A> q"
  shows "interaction_any_bounded_by (encode_forger f \<A>) q"
  unfolding encode_forger_def by (rule interaction_any_bounded_by_map_gpv'[OF assms surj_id])

lemma encode_forger_lossless:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "lossless_gpv \<I>_full (encode_forger f \<A>)"
  using assms by (simp add: encode_forger_def map_gpv_conv_map_gpv'[symmetric])

lemma upf_advantage_mac_encode:
  assumes "inj f"
  shows "upf_advantage (mac_encode f T) (\<lambda>x. V (f x)) \<A> = upf_advantage T V (encode_forger f \<A>)"
proof -
  have run: "rel_spmf (rel_prod (\<lambda>x y. y = map_prod f id x) (\<lambda>L M. M = f ` L))
      (exec_gpv (tag_oracle (mac_encode f T) (\<lambda>x. V (f x)) k) \<A> {})
      (exec_gpv (tag_oracle T V k) (encode_forger f \<A>) {})" for k
  proof (rule exec_gpv_parametric'[where CALL = "\<lambda>x y. y = f x" and R = "(=)",
        THEN rel_funD, THEN rel_funD, THEN rel_funD])
    show "rel_fun (\<lambda>L M. M = f ` L) (rel_fun (\<lambda>x y. y = f x)
        (rel_spmf (rel_prod (=) (\<lambda>L M. M = f ` L))))
        (tag_oracle (mac_encode f T) (\<lambda>x. V (f x)) k) (tag_oracle T V k)"
      by (auto simp: rel_fun_def tag_oracle_def mac_encode_def)
    have "rel_gpv'' (\<lambda>x y. map_prod f id y = map_prod f id x) (\<lambda>c d. f d = f c) (=) \<A> \<A>"
      unfolding rel_gpv_conv_rel_gpv''[symmetric] by (rule gpv.rel_refl) simp_all
    then show "rel_gpv'' (\<lambda>x y. y = map_prod f id x) (\<lambda>x y. y = f x) (=) \<A> (encode_forger f \<A>)"
      by (simp add: encode_forger_def map_gpv'_id)
  qed simp
  have "rel_spmf (=) (upf_game (mac_encode f T) (\<lambda>x. V (f x)) \<A>)
      (upf_game T V (encode_forger f \<A>))"
    unfolding upf_game_def
  proof (intro rel_spmf_bind_reflI)
    fix k
    show "rel_spmf (=)
        (exec_gpv (tag_oracle (mac_encode f T) (\<lambda>x. V (f x)) k) \<A> {} \<bind> (\<lambda>((m, t), L).
          return_spmf (V (f m) \<and> m \<notin> L \<and> mac_tag (mac_encode f T) (cipher k) m = t)))
        (exec_gpv (tag_oracle T V k) (encode_forger f \<A>) {} \<bind> (\<lambda>((m, t), L).
          return_spmf (V m \<and> m \<notin> L \<and> mac_tag T (cipher k) m = t)))"
      by (rule rel_spmf_bindI[OF run])
        (auto simp: mac_encode_def inj_image_mem_iff[OF assms])
  qed
  then show ?thesis
    by (simp add: upf_advantage_def spmf_rel_eq)
qed



text \<open>\<^latex>\<open>\texttt{CMAC}\<close> is a pseudo-random function on messages of any byte length. Let the
  adversary ask for the tags of at most @{text q} messages of at most @{text len} blocks each.
  Then its advantage exceeds that of the reduction against the cipher by at most
  @{text "(q \<cdot> len + 1)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9"} (theorem @{text cmac_prf} in
  \<^latex>\<open>Section~\ref{sec:cmac}\<close>). The masking of the last block with a subkey replaces the
  restriction to prefix-free messages \<^citep>\<open>IK03\<close>. Therefore \<^latex>\<open>\texttt{CMAC}\<close> is also
  unforgeable on these messages (theorem @{text cmac_upf}).\<close>


subsection \<open>Security of Authenticated Encryption\<close>

text \<open>\<^latex>\<open>\label{sec:aead-notions}\<close>Two games are defined for an AEAD mode whose inputs are restricted
  by @{text V} (nonce, associated data, message). The encryption oracle answers at most one query
  for each nonce. After it has answered a query, it refuses every later query with the same
  nonce. Therefore every adversary is nonce-respecting.
    \<^item> \<^latex>\<open>\texttt{IND-CPA}\<close>: left-or-right as for the confidentiality modes.
    \<^item> \<^latex>\<open>\texttt{INT-CTXT}\<close>: after seeing ciphertexts of its choice, the adversary outputs a nonce,
      associated data and a ciphertext. It wins if three conditions hold: the oracle did not return
      this ciphertext for this nonce and data; @{text W} admits the forgery; and decryption accepts
      it. This is the authenticity of \<^citet>\<open>Jon02\<close> with one forgery attempt.\<close>

definition aead_lr_oracle :: "(block, 'n, 'x list) aead_mode \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    'key \<Rightarrow> bool \<Rightarrow> ('n \<times> 'x list \<times> 'x list \<times> 'x list, 'x list option, 'n set) callee" where
  "aead_lr_oracle M V k b = (\<lambda>U (n, a, m0, m1).
     if n \<notin> U \<and> length m0 = length m1 \<and> V n a m0 \<and> V n a m1 then
       return_spmf (Some (aead_encrypt M (cipher k) n a (if b then m0 else m1)), insert n U)
     else return_spmf (None, U))"

definition aead_ind_cpa_game :: "(block, 'n, 'x list) aead_mode \<Rightarrow> ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow>
    ('n, 'x list) aead_cpa_adversary \<Rightarrow> bool spmf" where
  "aead_ind_cpa_game M V \<A> = do {
     k \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (aead_lr_oracle M V k b) \<A> {};
     return_spmf (b' = b)
   }"

definition aead_ind_cpa_advantage :: "(block, 'n, 'x list) aead_mode \<Rightarrow>
    ('n \<Rightarrow> 'x list \<Rightarrow> 'x list \<Rightarrow> bool) \<Rightarrow> ('n, 'x list) aead_cpa_adversary \<Rightarrow> real" where
  "aead_ind_cpa_advantage M V \<A> = \<bar>spmf (aead_ind_cpa_game M V \<A>) True - 1 / 2\<bar>"

definition aead_enc_oracle :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> 'key \<Rightarrow>
    ('n \<times> 'm \<times> 'm, 'm option, 'n set \<times> ('n \<times> 'm \<times> 'm) set) callee" where
  "aead_enc_oracle M V k = (\<lambda>(U, L) (n, a, m).
     if n \<notin> U \<and> V n a m then
       let c = aead_encrypt M (cipher k) n a m
       in return_spmf (Some c, (insert n U, insert (n, a, c) L))
     else return_spmf (None, (U, L)))"

definition aead_int_ctxt_game :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_forger \<Rightarrow> bool spmf" where
  "aead_int_ctxt_game M V W \<A> = do {
     k \<leftarrow> key_gen;
     ((n, a, c), (U, L)) \<leftarrow> exec_gpv (aead_enc_oracle M V k) \<A> ({}, {});
     return_spmf (W n a c \<and> (n, a, c) \<notin> L \<and>
       aead_decrypt M (cipher k) (inv_cipher k) n a c \<noteq> None)
   }"

definition aead_int_ctxt_advantage :: "(block, 'n, 'm) aead_mode \<Rightarrow> ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow>
    ('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('n, 'm) aead_forger \<Rightarrow> real" where
  "aead_int_ctxt_advantage M V W \<A> = spmf (aead_int_ctxt_game M V W \<A>) True"

text \<open>Assume at most @{text q} encryptions that evaluate the cipher at most @{text len} times each.
  Then \<^latex>\<open>\texttt{CCM}\<close> with tags of @{text t} bytes is \<^latex>\<open>\texttt{IND-CPA}\<close> with the collision term
  @{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9"}. It is also \<^latex>\<open>\texttt{INT-CTXT}\<close> with the terms
  \<^latex>\<open>\mbox{\<close>@{text "((q + 1) \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>9 + 1 / 2\<^sup>8\<^sup>t"}\<^latex>\<open>}\<close>. The theorems are
  @{text ccm_ind_cpa} and @{text ccm_int_ctxt} in \<^latex>\<open>Section~\ref{sec:ccm}\<close>.

  \<^citet>\<open>\<open>Theorems 1 and 2\<close> in Jon02\<close> proves bounds of the same form. The notion of privacy in
  that paper is stronger than \<^latex>\<open>\texttt{IND-CPA}\<close>: the adversary cannot tell the ciphertexts
  from random strings. The left-or-right notion of this document follows from that notion, but
  not conversely. The notion of authenticity in that paper admits several forgery attempts
  (\<^latex>\<open>Section~\ref{sec:ind-cca}\<close>).\<close>


subsection \<open>Encrypt-then-MAC\<close>

text \<open>\<^latex>\<open>\label{sec:etm}\<close>Encrypt-then-MAC \<^citep>\<open>BN00\<close> composes a confidentiality mode with a MAC under
  two independent keys. The tag is computed on the IV and the ciphertext, and decryption checks it
  first. The MAC is any deterministic MAC on pairs of an IV and a list of blocks. In the games
  below, the MAC is a mode of the same block cipher, and its key comes from the same key
  generator.

  The generic compositions are Encrypt-then-MAC, Encrypt-and-MAC and MAC-then-encrypt. Only the
  first one is \<^latex>\<open>\texttt{IND-CCA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> for every
  \<^latex>\<open>\texttt{IND-CPA}\<close> mode and every strongly unforgeable MAC \<^citep>\<open>\<open>Section 4\<close> in BN00\<close>.
  For a strongly unforgeable MAC, the adversary also cannot produce a new tag for a message that
  it asked. For a deterministic MAC that is verified by recomputing the tag, as all MACs of this
  document are, every message has exactly one valid tag. Therefore unforgeability implies strong
  unforgeability.

  Encrypt-and-MAC tags the message. A deterministic tag reveals whether two messages are equal.
  Therefore this composition is not even \<^latex>\<open>\texttt{IND-CPA}\<close>. MAC-then-encrypt encrypts the tag
  with the message. Its decryption runs on unauthenticated ciphertexts.

  For some \<^latex>\<open>\texttt{IND-CPA}\<close> modes, the result of MAC-then-encrypt is not \<^latex>\<open>\texttt{IND-CCA}\<close>
  \<^citep>\<open>\<open>Section 4.2\<close> in BN00\<close>. With Encrypt-then-MAC, decryption rejects a modified
  ciphertext before it decrypts it, unless the adversary forges a tag. Therefore a decryption
  oracle tells the adversary nothing new, except with the probability of a forgery.

  The theorems below give \<^latex>\<open>\texttt{IND-CPA}\<close> from the mode and \<^latex>\<open>\texttt{INT-CTXT}\<close> from the MAC.
  From these, \<^latex>\<open>\texttt{IND-CCA}\<close> follows \<^citep>\<open>\<open>Theorem 3.1\<close> in BN00\<close>.
  \<^latex>\<open>Section~\ref{sec:library-notions}\<close> proves this in the \<^latex>\<open>\texttt{IND-CCA}\<close> game of \<^citet>\<open>LSB17\<close>
  (@{text etm_ind_cca}, @{text etm_ind_cca_upf}, @{text etm_ind_cca_ctxts}).
  \<^citet>\<open>Kra01\<close> obtains the corresponding result
  for secure channels. This order
  of encryption and authentication is also the one recommended for practice \<^citep>\<open>\<open>Section 7.5.3\<close> in
  Eck18\<close>.\<close>

definition etm_encrypt :: "('iv, block) block_mode \<Rightarrow> (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow>
    'key \<times> 'key \<Rightarrow> 'iv \<Rightarrow> block list \<Rightarrow> 'iv \<times> block list \<times> 't" where
  "etm_encrypt M T = (\<lambda>(ke, km) iv m.
     let c = mode_encrypt M (cipher ke) iv m in (iv, c, mac_tag T (cipher km) (iv, c)))"

definition etm_decrypt :: "('iv, block) block_mode \<Rightarrow> (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow>
    'key \<times> 'key \<Rightarrow> 'iv \<times> block list \<times> 't \<Rightarrow> block list option" where
  "etm_decrypt M T = (\<lambda>(ke, km) (iv, c, tag).
     if mac_tag T (cipher km) (iv, c) = tag
     then Some (mode_decrypt M (cipher ke) (inv_cipher ke) iv c) else None)"

lemma etm_decrypt_encrypt:
  "mode_correct M \<Longrightarrow> etm_decrypt M T ks (etm_encrypt M T ks iv m) = Some m"
  by (cases ks) (simp add: etm_decrypt_def etm_encrypt_def Let_def mode_correct_def inj_cipher)

type_synonym ('iv, 't) etm_cpa_adversary =
  "(bool, block list \<times> block list, ('iv \<times> block list \<times> 't) option) gpv"
type_synonym ('iv, 't) etm_forger =
  "('iv \<times> block list \<times> 't, block list, ('iv \<times> block list \<times> 't) option) gpv"

text \<open>The \<^latex>\<open>\texttt{IND-CPA}\<close> game of the composition is the game of the mode with the tag
  added to every answer. The reduction chooses the MAC key and adds the tags. Therefore the
  advantage against the composition equals the advantage of the reduction against the mode
  (theorem @{text etm_ind_cpa}).\<close>

definition etm_lr_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> nat \<Rightarrow> 'key \<times> 'key \<Rightarrow> bool \<Rightarrow>
    (block list \<times> block list, ('iv \<times> block list \<times> 't) option, unit) callee" where
  "etm_lr_oracle M T len ks b = (\<lambda>s (m0, m1).
     if length m0 = length m1 \<and> length m0 \<le> len then
       map_spmf (\<lambda>iv. (Some (etm_encrypt M T ks iv (if b then m0 else m1)), s)) (spmf_of_set UNIV)
     else return_spmf (None, s))"

definition etm_ind_cpa_advantage :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> nat \<Rightarrow> ('iv, 't) etm_cpa_adversary \<Rightarrow> real" where
  "etm_ind_cpa_advantage M T len \<A> =
     \<bar>spmf (do {
        ks \<leftarrow> pair_spmf key_gen key_gen;
        b \<leftarrow> coin_spmf;
        (b', _) \<leftarrow> exec_gpv (etm_lr_oracle M T len ks b) \<A> ();
        return_spmf (b' = b)
      }) True - 1 / 2\<bar>"

definition etm_cpa_reduction :: "(block, 'iv \<times> block list, 't) mac_mode \<Rightarrow>
    ('iv, 't) etm_cpa_adversary \<Rightarrow> 'iv cpa_adversary" where
  "etm_cpa_reduction T \<A> = do {
     km \<leftarrow> lift_spmf key_gen;
     (b', _) \<leftarrow> inline (\<lambda>(s :: unit) mm. Pause mm (\<lambda>r.
       Done (map_option (\<lambda>(iv, c). (iv, c, mac_tag T (cipher km) (iv, c))) r, s))) \<A> ();
     Done b'
   }"

text \<open>The reduction answers each query of the adversary with the oracle of the mode and adds the
  tag. Let both keys and the hidden bit be fixed. Then the bit that the adversary outputs has the
  same distribution as against the oracle of the composition.\<close>

definition etm_red_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> nat \<Rightarrow> 'key \<Rightarrow> 'key \<Rightarrow> bool \<Rightarrow>
    unit \<times> unit \<Rightarrow> block list \<times> block list \<Rightarrow>
    (('iv \<times> block list \<times> 't) option \<times> unit \<times> unit) spmf" where
  "etm_red_oracle M T len ke km b = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s))
     (exec_gpv (lr_oracle M len ke b) (Pause y (\<lambda>r.
       Done (map_option (\<lambda>(iv, c). (iv, c, mac_tag T (cipher km) (iv, c))) r, s'))) s))"

lemma etm_red_oracle_eq:
  "map_spmf (\<lambda>x. fst x = b) (exec_gpv (etm_red_oracle M T len ke km b) \<A> ((), ())) =
   map_spmf (\<lambda>x. fst x = b) (exec_gpv (etm_lr_oracle M T len (ke, km) b) \<A> ())"
proof -
  have r: "map_spmf fst (exec_gpv (etm_red_oracle M T len ke km b) \<A> ((), ())) =
      map_spmf fst (exec_gpv (etm_lr_oracle M T len (ke, km) b) \<A> ())"
  proof (rule run_gpv_oracle_bisim[where X = "\<lambda>_ _. True"])
    fix s1 :: "unit \<times> unit" and s2 :: unit and y :: "block list \<times> block list"
    show "rel_spmf (\<lambda>(a, s1) (a', s2). a = a' \<and> True)
        (etm_red_oracle M T len ke km b s1 y) (etm_lr_oracle M T len (ke, km) b s2 y)"
      by (cases s1; cases y) (auto simp: etm_red_oracle_def lr_oracle_def etm_lr_oracle_def
          etm_encrypt_def Let_def map_spmf_conv_bind_spmf split_def
          intro!: rel_spmf_bind_reflI)
  qed simp
  show ?thesis
    using arg_cong[where f = "map_spmf (\<lambda>a. a = b)", OF r]
    by (simp add: spmf.map_comp o_def)
qed

text \<open>The game of the mode against the reduction is the game of the composition, with the bit
  of the adversary as result.\<close>

lemma etm_cpa_game_eq:
  "ind_cpa_game M len (etm_cpa_reduction T \<A>) = bind_spmf (pair_spmf key_gen key_gen) (\<lambda>ks.
     bind_spmf coin_spmf (\<lambda>b.
       map_spmf (\<lambda>x. fst x = b) (exec_gpv (etm_lr_oracle M T len ks b) \<A> ())))"
proof -
  have "ind_cpa_game M len (etm_cpa_reduction T \<A>) = bind_spmf key_gen (\<lambda>ke.
      bind_spmf coin_spmf (\<lambda>b. bind_spmf key_gen (\<lambda>km. map_spmf (\<lambda>x. fst x = b)
        (exec_gpv (etm_red_oracle M T len ke km b) \<A> ((), ())))))"
    by (simp add: ind_cpa_game_def etm_cpa_reduction_def exec_gpv_bind exec_gpv_inline
        etm_red_oracle_def split_def o_def map_spmf_conv_bind_spmf)
  also have "\<dots> = bind_spmf key_gen (\<lambda>ke. bind_spmf key_gen (\<lambda>km. bind_spmf coin_spmf
      (\<lambda>b. map_spmf (\<lambda>x. fst x = b)
        (exec_gpv (etm_red_oracle M T len ke km b) \<A> ((), ())))))"
    by (simp add: bind_commute_spmf[of coin_spmf])
  finally show ?thesis
    by (simp add: etm_red_oracle_eq pair_spmf_alt_def)
qed

theorem etm_ind_cpa:
  "etm_ind_cpa_advantage M T len \<A> = ind_cpa_advantage M len (etm_cpa_reduction T \<A>)"
  by (simp add: ind_cpa_advantage_def etm_cpa_game_eq etm_ind_cpa_advantage_def
      map_spmf_conv_bind_spmf split_def)

text \<open>The \<^latex>\<open>\texttt{INT-CTXT}\<close> game of the composition admits one forgery attempt. The
  adversary wins with a new triple of IV, ciphertext and tag. Decryption accepts this triple, and
  its MAC input satisfies @{text V}.
  The MAC is deterministic and decryption recomputes the tag. Therefore an accepted triple that the
  oracle did not return has an IV and a ciphertext that the MAC has not tagged. Thus a forgery
  against the composition is a forgery against the MAC.

  The MAC must be defined on all ciphertexts that the mode produces. Forgeries outside @{text V}
  are not counted. Therefore a decryptor that uses the composition must reject them.
  \<^latex>\<open>Section~\ref{sec:library-notions}\<close> defines this decryptor
  (@{text etm_checked_decrypt}).\<close>

definition etm_enc_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> nat \<Rightarrow> 'key \<times> 'key \<Rightarrow>
    (block list, ('iv \<times> block list \<times> 't) option, ('iv \<times> block list \<times> 't) set) callee" where
  "etm_enc_oracle M T len ks = (\<lambda>L m.
     if length m \<le> len then
       map_spmf (\<lambda>iv. let c = etm_encrypt M T ks iv m in (Some c, insert c L)) (spmf_of_set UNIV)
     else return_spmf (None, L))"

definition etm_int_ctxt_advantage :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    ('iv, 't) etm_forger \<Rightarrow> real" where
  "etm_int_ctxt_advantage M T V len \<A> =
     spmf (do {
       ks \<leftarrow> pair_spmf key_gen key_gen;
       ((iv, c, tag), L) \<leftarrow> exec_gpv (etm_enc_oracle M T len ks) \<A> {};
       return_spmf (V (iv, c) \<and> (iv, c, tag) \<notin> L \<and> etm_decrypt M T ks (iv, c, tag) \<noteq> None)
     }) True"

definition etm_upf_reduction :: "('iv::finite, block) block_mode \<Rightarrow> nat \<Rightarrow> ('iv, 't) etm_forger \<Rightarrow>
    ('iv \<times> block list, 't) forger" where
  "etm_upf_reduction M len \<A> = do {
     ke \<leftarrow> lift_spmf key_gen;
     ((iv, c, tag), _) \<leftarrow> inline (\<lambda>(s :: unit) m.
       if length m \<le> len then do {
         iv \<leftarrow> lift_spmf (spmf_of_set UNIV);
         let c = mode_encrypt M (cipher ke) iv m;
         r \<leftarrow> Pause (iv, c) Done;
         Done (map_option (\<lambda>tag. (iv, c, tag)) r, s)
       } else Done (None, s)) \<A> ();
     Done ((iv, c), tag)
   }"

text \<open>This is the oracle that the reduction presents to the adversary. It encrypts under the first
  key and asks the tag oracle for the tag. The state is the unit state of the inlined callee and
  the set of MAC inputs asked so far.\<close>

definition etm_upf_red_oracle :: "('iv::finite, block) block_mode \<Rightarrow>
    (block, 'iv \<times> block list, 't) mac_mode \<Rightarrow> ('iv \<times> block list \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    'key \<Rightarrow> 'key \<Rightarrow> unit \<times> ('iv \<times> block list) set \<Rightarrow> block list \<Rightarrow>
    (('iv \<times> block list \<times> 't) option \<times> unit \<times> ('iv \<times> block list) set) spmf" where
  "etm_upf_red_oracle M T V len ke km = (\<lambda>(s', L') m. map_spmf (\<lambda>((x, s'), L'). (x, s', L'))
     (exec_gpv (tag_oracle T V km) ((\<lambda>(s :: unit) m.
       if length m \<le> len then lift_spmf (spmf_of_set UNIV) \<bind> (\<lambda>iv.
         let c = mode_encrypt M (cipher ke) iv m in
         Pause (iv, c) Done \<bind> (\<lambda>r. Done (map_option (\<lambda>tag. (iv, c, tag)) r, s)))
       else Done (None, s)) s' m) L'))"

text \<open>If both keys are fixed, the oracle of the composition and the oracle of the reduction give
  the same answers. The set of MAC inputs of the reduction is the set of pairs of IV and ciphertext
  of the triples that the composition has returned. Each returned tag is the tag of its pair. For
  this, the mode must produce only ciphertexts that satisfy @{text V}.\<close>

lemma etm_upf_sim:
  assumes "\<And>k iv m. length m \<le> len \<Longrightarrow> V (iv, mode_encrypt M (cipher k) iv m)"
  shows "rel_spmf (\<lambda>(a, L) (b, s, L'). a = b \<and> L' = (\<lambda>(iv, c, tag). (iv, c)) ` L \<and>
      (\<forall>(iv, c, tag) \<in> L. tag = mac_tag T (cipher km) (iv, c)))
    (exec_gpv (etm_enc_oracle M T len (ke, km)) \<A> {})
    (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {}))"
proof -
  let ?X = "\<lambda>L (s2 :: unit \<times> _). snd s2 = (\<lambda>(iv, c, tag). (iv, c)) ` L \<and>
    (\<forall>(iv, c, tag) \<in> L. tag = mac_tag T (cipher km) (iv, c))"
  have "rel_spmf (\<lambda>(a, L) (b, s2). a = b \<and> ?X L s2)
      (exec_gpv (etm_enc_oracle M T len (ke, km)) \<A> {})
      (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {}))"
  proof (rule exec_gpv_oracle_bisim')
    show "?X {} ((), {})" by simp
    fix L s2 m
    assume "?X L s2"
    then show "rel_spmf (\<lambda>(a, L) (b, s2). a = b \<and> ?X L s2)
        (etm_enc_oracle M T len (ke, km) L m) (etm_upf_red_oracle M T V len ke km s2 m)"
      by (cases s2) (auto simp: etm_enc_oracle_def etm_upf_red_oracle_def tag_oracle_def
          etm_encrypt_def Let_def exec_gpv_bind map_spmf_conv_bind_spmf split_def assms
          intro!: rel_spmf_bind_reflI)
  qed
  then show ?thesis
    by (rule rel_spmf_mono) (force split: prod.splits)
qed


text \<open>The game of the MAC against the reduction samples both keys. It runs the adversary against
  the oracle of the reduction and checks the forgery. The game samples the key of the MAC first,
  and the reduction then samples the key of the mode. The lemma states the two samplings in the
  order of the composition.\<close>

lemma etm_upf_game_eq:
  "upf_game T V (etm_upf_reduction M len \<A>) = bind_spmf key_gen (\<lambda>ke. bind_spmf key_gen (\<lambda>km.
     map_spmf (\<lambda>((iv, c, tag), s, L'). V (iv, c) \<and> (iv, c) \<notin> L' \<and>
         mac_tag T (cipher km) (iv, c) = tag)
       (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {}))))"
proof -
  have "upf_game T V (etm_upf_reduction M len \<A>) = bind_spmf key_gen (\<lambda>km.
      bind_spmf key_gen (\<lambda>ke. map_spmf (\<lambda>((iv, c, tag), s, L'). V (iv, c) \<and>
          (iv, c) \<notin> L' \<and> mac_tag T (cipher km) (iv, c) = tag)
        (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {}))))"
    by (simp add: upf_game_def etm_upf_reduction_def exec_gpv_bind exec_gpv_inline
        etm_upf_red_oracle_def split_def o_def map_spmf_conv_bind_spmf) (simp only: fst_conv)
  then show ?thesis by (rule trans[OF _ bind_commute_spmf])
qed

theorem etm_int_ctxt:
  assumes "\<And>k iv m. length m \<le> len \<Longrightarrow> V (iv, mode_encrypt M (cipher k) iv m)"
  shows "etm_int_ctxt_advantage M T V len \<A> \<le> upf_advantage T V (etm_upf_reduction M len \<A>)"
proof -
  have win: "rel_spmf (\<longrightarrow>)
      (exec_gpv (etm_enc_oracle M T len (ke, km)) \<A> {} \<bind>
        (\<lambda>((iv, c, tag), L). return_spmf (V (iv, c) \<and> (iv, c, tag) \<notin> L \<and>
          etm_decrypt M T (ke, km) (iv, c, tag) \<noteq> None)))
      (map_spmf (\<lambda>((iv, c, tag), s, L'). V (iv, c) \<and> (iv, c) \<notin> L' \<and>
          mac_tag T (cipher km) (iv, c) = tag)
        (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {})))" for ke km
  proof -
    have "rel_spmf (\<lambda>(a, L) (b, s, L'). a = b \<and> L' = (\<lambda>(iv, c, tag). (iv, c)) ` L \<and>
          (\<forall>(iv, c, tag) \<in> L. tag = mac_tag T (cipher km) (iv, c)))
        (exec_gpv (etm_enc_oracle M T len (ke, km)) \<A> {})
        (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {}))"
      using assms by (rule etm_upf_sim)
    then show ?thesis
      unfolding map_spmf_conv_bind_spmf
      by (rule rel_spmf_bindI) (auto simp: etm_decrypt_def image_iff split: prod.splits)
  qed
  have "rel_spmf (\<longrightarrow>)
      (pair_spmf key_gen key_gen \<bind> (\<lambda>ks. exec_gpv (etm_enc_oracle M T len ks) \<A> {} \<bind>
        (\<lambda>((iv, c, tag), L). return_spmf (V (iv, c) \<and> (iv, c, tag) \<notin> L \<and>
          etm_decrypt M T ks (iv, c, tag) \<noteq> None))))
      (key_gen \<bind> (\<lambda>ke. key_gen \<bind> (\<lambda>km.
        map_spmf (\<lambda>((iv, c, tag), s, L'). V (iv, c) \<and> (iv, c) \<notin> L' \<and>
          mac_tag T (cipher km) (iv, c) = tag)
        (exec_gpv (etm_upf_red_oracle M T V len ke km) \<A> ((), {})))))"
    (is "rel_spmf _ ?game ?red")
    unfolding pair_spmf_alt_def bind_spmf_assoc
    by (intro rel_spmf_bind_reflI) (simp only: return_bind_spmf win)
  then have "spmf ?game True \<le> spmf ?red True"
    unfolding spmf_conv_measure_spmf
    by (rule rel_spmf_measureD[THEN ord_le_eq_trans]) (auto intro: arg_cong2[where f = measure])
  then show ?thesis
    unfolding etm_int_ctxt_advantage_def upf_advantage_def etm_upf_game_eq .
qed

text \<open>The theorems of this document for a mode and for a MAC have two assumptions on the
  adversary. The first assumption bounds the number of its queries. The second assumption is that
  it terminates. The next lemmas show that both reductions keep these properties. Each reduction
  makes at most one query for each query of the adversary. Therefore a theorem for the mode
  applies to @{text etm_cpa_reduction}, and a theorem for the MAC applies to
  @{text etm_upf_reduction}.\<close>

text \<open>The first lemma is auxiliary. A callee that makes at most one query for each query of the
  adversary keeps the bound. This also holds if a computation without queries follows.\<close>

lemma any_bounded_inline_bind_Done:
  assumes "interaction_any_bounded_by \<A> q"
    and "\<And>s x. interaction_any_bounded_by (callee s x) 1"
    and "\<And>r. \<exists>y. f r = Done y"
  shows "interaction_any_bounded_by (inline callee \<A> s \<bind> f) q"
proof -
  have inl: "interaction_any_bounded_by (inline callee \<A> s) (q * 1)"
    by (rule interaction_bounded_by_inline[OF assms(1)]) (simp_all add: assms(2))
  have "interaction_any_bounded_by (f x) 0" for x
    using assms(3)[of x] by auto
  then have "interaction_any_bounded_by (inline callee \<A> s \<bind> f)
      (q * 1 + (SUP x\<in>results'_gpv (inline callee \<A> s). 0))"
    by (intro interaction_bounded_by_bindI[OF inl]) simp
  moreover have "(SUP x\<in>results'_gpv (inline callee \<A> s). (0 :: enat)) = 0"
    by (rule antisym) (auto intro: SUP_least)
  ultimately show ?thesis by simp
qed

lemma etm_cpa_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> q"
  shows "interaction_any_bounded_by (etm_cpa_reduction T \<A>) q"
  unfolding etm_cpa_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix km
  show "interaction_any_bounded_by (inline (\<lambda>(s :: unit) mm. Pause mm (\<lambda>r. Done (map_option
      (\<lambda>(iv, c). (iv, c, mac_tag T (cipher km) (iv, c))) r, s))) \<A> () \<bind> (\<lambda>(b', _). Done b')) q"
    by (rule any_bounded_inline_bind_Done[OF assms])
      (auto simp: one_enat_def split: prod.split)
qed

lemma etm_cpa_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "lossless_gpv \<I>_full (etm_cpa_reduction T \<A>)"
  unfolding etm_cpa_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all[OF assms])
    (auto simp: split_def lossless_key_gen intro!: lossless_bind_gpvI)

lemma etm_upf_reduction_bounded:
  assumes "interaction_any_bounded_by \<A> q"
  shows "interaction_any_bounded_by (etm_upf_reduction M len \<A>) q"
  unfolding etm_upf_reduction_def
proof (subst interaction_bounded_by_bind_lift_spmf, intro ballI)
  fix ke
  show "interaction_any_bounded_by (inline (\<lambda>(s :: unit) m.
      if length m \<le> len then do {
        iv \<leftarrow> lift_spmf (spmf_of_set UNIV);
        let c = mode_encrypt M (cipher ke) iv m;
        r \<leftarrow> Pause (iv, c) Done;
        Done (map_option (\<lambda>tag. (iv, c, tag)) r, s)
      } else Done (None, s)) \<A> () \<bind> (\<lambda>((iv, c, tag), _). Done ((iv, c), tag))) q"
    by (rule any_bounded_inline_bind_Done[OF assms])
      (auto simp: one_enat_def Let_def split: prod.split)
qed

lemma etm_upf_reduction_lossless:
  assumes "lossless_gpv \<I>_full \<A>"
  shows "lossless_gpv \<I>_full (etm_upf_reduction M len \<A>)"
  unfolding etm_upf_reduction_def
  by (intro lossless_bind_gpvI lossless_inline_all[OF assms])
    (auto simp: split_def lossless_key_gen Let_def split: if_splits intro!: lossless_bind_gpvI)

end \<comment> \<open>end-locale \<open>block_cipher\<close>\<close>


subsection \<open>Instantiation for AES\<close>

text \<open>\<^latex>\<open>\label{sec:aes-inst}\<close>AES with a uniformly random key of each length is a block cipher in
  the sense of the locale @{locale block_cipher}. Therefore every theorem of the locale holds for
  AES-128, AES-192 and AES-256. This includes the theorems that the following subsections add to
  the locale. The name of a theorem for AES is its name in the locale with the prefix
  @{text aes128}, @{text aes192} or @{text aes256}. For example, @{text "aes256.ctr_ind_cpa"} is the
  theorem @{text ctr_ind_cpa} for AES-256 with a uniformly random key.\<close>

interpretation aes128: block_cipher "spmf_of_set (UNIV :: 128 word set)" aes_encrypt
  by unfold_locales (simp_all add: inj_aes_encrypt)

interpretation aes192: block_cipher "spmf_of_set (UNIV :: 192 word set)" aes_encrypt
  by unfold_locales (simp_all add: inj_aes_encrypt)

interpretation aes256: block_cipher "spmf_of_set (UNIV :: 256 word set)" aes_encrypt
  by unfold_locales (simp_all add: inj_aes_encrypt)

text \<open>The games apply a mode to the cipher under the key of the game. For AES, the result is the
  function of \<^latex>\<open>Section~\ref{sec:aes-modes}\<close> for this kind of mode. For example, the oracle
  of the \<^latex>\<open>\texttt{IND-CPA}\<close> game for \<^latex>\<open>\texttt{CTR}\<close> encrypts with
  @{text aes_ctr_encrypt}.

  Decryption in the games uses the inverse of the cipher, which the locale defines as the inverse
  function of encryption. For AES, this inverse is @{const aes_decrypt}
  (@{thm [source] inv_aes_encrypt}). Therefore decryption in the games is also the function of
  \<^latex>\<open>Section~\ref{sec:aes-modes}\<close>.\<close>

lemma aes_modes_in_games:
  "mode_encrypt M (aes_encrypt key) = aes_mode_encrypt M key"
  and "mode_decrypt M (aes_encrypt key) (Hilbert_Choice.inv (aes_encrypt key)) =
    aes_mode_decrypt M key"
  and "mac_tag T (aes_encrypt key) = aes_mac T key"
  and "aead_encrypt M' (aes_encrypt key) = aes_aead_encrypt M' key"
  and "aead_decrypt M' (aes_encrypt key) (Hilbert_Choice.inv (aes_encrypt key)) =
    aes_aead_decrypt M' key"
  by (simp_all add: inv_aes_encrypt aes_mode_encrypt_def aes_mode_decrypt_def aes_mac_def
      aes_aead_encrypt_def aes_aead_decrypt_def)

end \<comment> \<open>end-theory \<open>AES_Security\<close>\<close>
