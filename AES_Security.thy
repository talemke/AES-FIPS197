section \<open>Security of the Modes of Operation\<close>

theory AES_Security
  imports
    CryptHOL.CryptHOL
    Game_Based_Crypto.Pseudo_Random_Function
    Game_Based_Crypto.RP_RF
    AES_Mode_CBC AES_Mode_CBC_MAC AES_Mode_CCM
    AES_Mode_CMAC AES_Mode_CTR AES_Mode_ECB
begin

unbundle bit_operations_syntax

text \<open>\<^latex>\<open>\label{sec:security}\<close>This section states and proves the security theorems of
  \<^latex>\<open>Table~\ref{tab:results}\<close>. It first introduces the security notions informally
  (\<^latex>\<open>Section~\ref{sec:notions}\<close>) and describes the structure that all proofs share
  (\<^latex>\<open>Section~\ref{sec:method}\<close>). It then defines the games, proves the generic results and
  instantiates the setting for AES
  (\<^latex>\<open>Sections~\ref{sec:conventions} to~\ref{sec:aes-inst}\<close>). The remaining subsections
  contain the reductions and the proofs of the main theorems, their instances for AES
  (\<^latex>\<open>Section~\ref{sec:aes-thms}\<close>) and their versions relative to the cipher as a
  pseudo-random permutation (\<^latex>\<open>Section~\ref{sec:prp-bounds}\<close>).\<close>


subsection \<open>Security Notions\<close>

text \<open>\<^latex>\<open>\label{sec:notions}\<close>The security of a cryptographic scheme is defined relative to the
  capabilities of the adversary. By Kerckhoffs' principle, the adversary knows the scheme, and
  only the key is secret \<^citep>\<open>\<open>Section 7.3.2\<close> in Eck18\<close>. Attacks are classified by the data that the
  adversary has access to \<^citep>\<open>\<open>Section 7.8.1\<close> in Eck18\<close>: in a ciphertext-only attack it sees
  ciphertexts, in a known-plaintext attack also the plaintexts that belong to them, in a
  chosen-plaintext attack (\<^latex>\<open>\texttt{CPA}\<close>) it obtains the ciphertexts of plaintexts of its
  choice, and in a chosen-ciphertext attack (\<^latex>\<open>\texttt{CCA}\<close>) also the plaintexts of ciphertexts
  of its choice. For symmetric encryption, the last class is treated by \<^citet>\<open>BN00\<close>.

  Modern definitions make both the capabilities and the goal of the adversary precise by a game
  \<^citep>\<open>KL20\<close>. A challenger samples a key and answers the queries of the adversary through oracles,
  which model its capabilities. At the end, the adversary either guesses a hidden bit or outputs a
  forgery, which models its goal. Its \<^emph>\<open>advantage\<close> measures how much better it does than trivial
  guessing, and a scheme is secure if every adversary with feasible resources has a small advantage
  \<^citep>\<open>BDJR97 and BN00\<close>. The names of the notions combine the goal with the class of the attack, as in
  \<^latex>\<open>\texttt{IND-CPA}\<close>. In CryptHOL, games are probabilistic programs, adversaries are generative
  probabilistic values, and oracles are functions with a state \<^citep>\<open>BLS20\<close>. The remainder of this
  subsection introduces the notions that are used in this document and illustrates each of them by
  an attack.\<close>

paragraph \<open>Pseudo-random functions and permutations.\<close>

text \<open>A family of functions is a pseudo-random function (\<^latex>\<open>\texttt{PRF}\<close>) if no feasible
  adversary with oracle access can distinguish a member of the family under a uniformly random
  key from a function chosen uniformly at random \<^citep>\<open>GGM86\<close>. The adversary outputs a bit, and its
  advantage is the difference between the probabilities that it outputs @{const True} in the two
  worlds. A pseudo-random permutation (\<^latex>\<open>\texttt{PRP}\<close>) is defined in the same way with a random
  permutation in the ideal world \<^citep>\<open>LR88\<close>; this is the standard assumption on a block cipher such
  as AES. The proofs below use the \<^latex>\<open>\texttt{PRF}\<close> notion, since a random function can be sampled
  lazily: every new input receives a fresh uniform value that is independent of all others. The
  two notions differ only by the probability that a random function repeats a value, which a
  permutation never does (theorem @{text prf_le_prp}). The formal definitions are given in
  \<^latex>\<open>Section~\ref{sec:prf}\<close>.

  This difference is the origin of the birthday bound in every theorem below. After
  @{text "2\<^sup>6\<^sup>4"} queries at distinct inputs, a random function on 128-bit blocks has
  repeated a value with probability about 0.39, whereas a permutation never repeats one. The
  adversary that reports whether it has seen a repetition therefore has advantage about 0.39
  against AES as a \<^latex>\<open>\texttt{PRF}\<close>, irrespective of the quality of AES as a \<^latex>\<open>\texttt{PRP}\<close>.\<close>

paragraph \<open>Indistinguishability under chosen-plaintext attack (\<^latex>\<open>\texttt{IND-CPA}\<close>).\<close>

text \<open>Indistinguishability of encryptions goes back to \<^citet>\<open>GM84\<close>. For symmetric
  encryption, \<^citet>\<open>BDJR97\<close> give several formulations with concrete bounds and relate
  them; the one used here is their left-or-right game. The challenger flips a hidden bit
  @{text b}. The adversary submits pairs of messages @{text "(m\<^sub>0, m\<^sub>1)"} of equal length
  and receives the encryption of @{text "m\<^sub>0"} if @{text b} is set, and of @{text "m\<^sub>1"}
  otherwise. Finally it guesses @{text b}. Its advantage is @{text "|Pr[guess = b] - 1/2|"}, a
  number between 0 and 1/2. This is one half of the advantage of \<^citet>\<open>BDJR97\<close>, who take
  the difference between the probabilities of the guess 1 for the two values of @{text b}, so
  the bounds given here have to be doubled for a comparison. \<^latex>\<open>\texttt{IND-CPA}\<close> expresses that a
  ciphertext reveals nothing about the message except its length, even to an adversary that
  mounts a chosen-plaintext attack. The formal game is defined in
  \<^latex>\<open>Section~\ref{sec:ind-cpa}\<close>. Three observations illustrate the notion.
    \<^item> A deterministic and stateless scheme is never \<^latex>\<open>\texttt{IND-CPA}\<close>: the adversary submits
      @{text "(m, m)"} and then @{text "(m, m')"} with @{text "m \<noteq> m'"}, and the two answers are
      equal exactly if @{text b} is set. For this reason \<^latex>\<open>\texttt{CBC}\<close> and \<^latex>\<open>\texttt{CTR}\<close> take
      a random IV, and \<^latex>\<open>\texttt{CCM}\<close> a nonce.
    \<^item> \<^latex>\<open>\texttt{ECB}\<close> fails with a single query of two blocks, since equal blocks give equal
      ciphertext blocks (theorem @{text ecb_not_ind_cpa}).
    \<^item> \<^latex>\<open>\texttt{CTR}\<close> fails if a counter block is used twice: the XOR of the two ciphertexts is
      the XOR of the two messages
      (lemma @{text ctr_crypt_keystream_reuse} in \<^latex>\<open>Section~\ref{sec:mode-ctr}\<close>).\<close>

paragraph \<open>Indistinguishability under chosen-ciphertext attack (\<^latex>\<open>\texttt{IND-CCA}\<close>).\<close>

text \<open>The \<^latex>\<open>\texttt{IND-CPA}\<close> game is extended by a decryption oracle, which refuses only the
  ciphertexts that the left-or-right oracle returned \<^citep>\<open>\<open>Section 2\<close> in BN00\<close>. The notion models an
  adversary that can make the receiver decrypt ciphertexts of its choice and observe the result,
  or merely whether decryption failed. Neither \<^latex>\<open>\texttt{CBC}\<close> nor \<^latex>\<open>\texttt{CTR}\<close> is
  \<^latex>\<open>\texttt{IND-CCA}\<close> \<^citep>\<open>\<open>Sections 4.8, 4.9 and 5.6.1\<close> in Rog11\<close>, since both are malleable:
    \<^item> \<^latex>\<open>\texttt{CTR}\<close>: flipping a bit of a challenge ciphertext flips the same bit of the
      decrypted message (lemma @{text ctr_crypt_xor} in \<^latex>\<open>Section~\ref{sec:mode-ctr}\<close>), so the
      decryption of the modified ciphertext reveals @{text b}.
    \<^item> \<^latex>\<open>\texttt{CBC}\<close>: a change of the IV changes the first block of the decrypted message by the
      same difference (lemma @{text cbc_decrypt_xor_iv} in \<^latex>\<open>Section~\ref{sec:mode-cbc}\<close>). The
      padding-oracle attack of \<^citet>\<open>Vau02\<close> builds on this property: an oracle that only tells
      whether the padding of the decrypted message is valid suffices to decrypt any ciphertext
      \<^citep>\<open>\<open>Section 4.10\<close> in Rog11\<close>.

  For this reason, the \<^citet>\<open>\<open>Section 3.1.1, Remark 3.1\<close> in BSI26\<close> recommends combining \<^latex>\<open>\texttt{CBC}\<close>
  and \<^latex>\<open>\texttt{CTR}\<close> with a separate mechanism for data authentication, and advises against
  decrypting unauthenticated ciphertexts. \<^latex>\<open>\texttt{IND-CCA}\<close> follows from
  \<^latex>\<open>\texttt{IND-CPA}\<close> together with \<^latex>\<open>\texttt{INT-CTXT}\<close>, as explained below and proved in
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close>.\<close>

paragraph \<open>Unforgeability of MACs.\<close>

text \<open>A MAC protects the integrity and the authenticity of a message under a key that sender and
  receiver share \<^citep>\<open>\<open>Section 8.1.4\<close> in Eck18\<close>. Its security goal is unforgeability under a
  chosen-message attack: after obtaining the tags of messages of its choice, the adversary cannot
  produce a valid tag for a new message \<^citep>\<open>BKR00\<close>. Here this is the game of an unpredictable
  function (\<^latex>\<open>\texttt{UPF}\<close>) with a single forgery attempt at the end. Unforgeability follows
  from the stronger requirement that the MAC is a \<^latex>\<open>\texttt{PRF}\<close> on the admissible messages. The
  additional term is the probability of guessing a uniformly random tag, which is
  @{text "1/2\<^sup>1\<^sup>2\<^sup>8"} for tags of one block (theorem @{text prf_imp_upf}).

  \<^latex>\<open>\texttt{CBC-MAC}\<close> is not unforgeable on messages of different lengths. From the tag
  @{text \<tau>} of the one-block message @{text x}, the two-block message @{text "x, x \<oplus> \<tau>"} has
  the same tag @{text \<tau>} \<^citep>\<open>\<open>Section 7.8\<close> in Rog11\<close>; lemma @{text cbc_mac_splice} in
  \<^latex>\<open>Section~\ref{sec:mode-cbc-mac}\<close> verifies this forgery. Hence \<^latex>\<open>\texttt{CBC-MAC}\<close> is proved
  secure only on messages of one fixed length, or on a prefix-free set of messages \<^citep>\<open>PR00\<close>, whereas
  \<^latex>\<open>\texttt{CMAC}\<close> masks its last block to remove the restriction \<^citep>\<open>IK03\<close>. The
  formal games for MACs are defined in \<^latex>\<open>Section~\ref{sec:mac-notions}\<close>.\<close>

paragraph \<open>Authenticated encryption with associated data (AEAD).\<close>

text \<open>An AEAD scheme \<^citep>\<open>Rog02\<close> such as \<^latex>\<open>\texttt{CCM}\<close> encrypts a message under a nonce and
  authenticates it together with associated data, for example a packet header that is transmitted
  in the clear. The scheme is nonce-based in the sense of \<^citet>\<open>Rog04\<close>: it is deterministic, and its
  user must never repeat a nonce under one key \<^citep>\<open>\<open>Section 5.3\<close> in "SP800-38C"\<close>. A counter is a
  valid nonce, and nonces need not be random or secret. The games enforce the rule by answering
  only the first query for each nonce, so every adversary is nonce-respecting. If a nonce is
  repeated nevertheless, \<^latex>\<open>\texttt{CCM}\<close> reuses the counter blocks of \<^latex>\<open>\texttt{CTR}\<close>, and the
  confidentiality of both messages is lost as described for \<^latex>\<open>\texttt{CTR}\<close> above.\<close>

paragraph \<open>Integrity of plaintexts and of ciphertexts (\<^latex>\<open>\texttt{INT-PTXT}\<close>, \<^latex>\<open>\texttt{INT-CTXT}\<close>).\<close>

text \<open>\<^citet>\<open>BN00\<close> define two notions of integrity for an encryption scheme. In both games,
  the adversary obtains the encryptions of messages of its choice and then submits a
  ciphertext.
    \<^item> \<^latex>\<open>\texttt{INT-PTXT}\<close>: it wins if the ciphertext decrypts to a message that was never
      encrypted.
    \<^item> \<^latex>\<open>\texttt{INT-CTXT}\<close>: it wins if the oracle never returned the ciphertext and decryption
      accepts it.

  \<^latex>\<open>\texttt{INT-CTXT}\<close> implies \<^latex>\<open>\texttt{INT-PTXT}\<close>, but not conversely. To see this, take a scheme
  that is \<^latex>\<open>\texttt{INT-CTXT}\<close>, append a byte to every ciphertext and ignore this byte on
  decryption. Changing the byte yields a new valid ciphertext of an old message, so the modified
  scheme is still \<^latex>\<open>\texttt{INT-PTXT}\<close>, but neither \<^latex>\<open>\texttt{INT-CTXT}\<close> nor \<^latex>\<open>\texttt{IND-CCA}\<close>.
  For AEAD, a ciphertext comes with its nonce and associated data. A forgery may therefore also be a
  known ciphertext with different associated data, and decryption must reject it
  (@{text aead_int_ctxt_game} in \<^latex>\<open>Section~\ref{sec:aead-notions}\<close>).

  \<^latex>\<open>\texttt{INT-CTXT}\<close> renders the decryption oracle of the \<^latex>\<open>\texttt{IND-CCA}\<close> game useless: every
  ciphertext that the adversary constructs is rejected, except with small probability, and it
  already knows the answers for the ciphertexts that it received. Consequently, \<^latex>\<open>\texttt{IND-CPA}\<close>
  and \<^latex>\<open>\texttt{INT-CTXT}\<close> together imply \<^latex>\<open>\texttt{IND-CCA}\<close>, with
  @{text "Adv(IND-CCA) \<le> 2 \<cdot> Adv(INT-CTXT) + Adv(IND-CPA)"} \<^citep>\<open>\<open>Theorem 3.1\<close> in BN00\<close>.
  \<^latex>\<open>\texttt{IND-CPA}\<close> together with \<^latex>\<open>\texttt{INT-PTXT}\<close> does not suffice: MAC-then-encrypt can have
  both without being \<^latex>\<open>\texttt{IND-CCA}\<close> \<^citep>\<open>\<open>Section 4.2\<close> in BN00\<close>. For this reason, \<^latex>\<open>\texttt{CCM}\<close>
  and Encrypt-then-MAC are proved \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close> here. The games of
  this document admit one forgery attempt. An adversary with @{text q} attempts succeeds with at
  most @{text q} times the probability, since the successful attempt can be guessed in advance.
  \<^latex>\<open>Section~\ref{sec:ind-cca}\<close> proves both statements for AEAD modes. There the advantages
  are distances from one half and the \<^latex>\<open>\texttt{INT-CTXT}\<close> game admits one attempt, so the
  bound reads @{text "Adv(IND-CCA) \<le> Adv(IND-CPA) + q\<^sub>d \<cdot> Adv(INT-CTXT)"}, where
  @{text "q\<^sub>d"} is the number of decryption queries.\<close>

paragraph \<open>Relations between the notions.\<close>

text \<open>The results of this section relate the notions as follows.
    \<^item> A \<^latex>\<open>\texttt{PRP}\<close> is a \<^latex>\<open>\texttt{PRF}\<close> up to the birthday bound (@{text prf_le_prp}).
    \<^item> If the cipher is a \<^latex>\<open>\texttt{PRF}\<close>, then \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close> with a random
      IV are \<^latex>\<open>\texttt{IND-CPA}\<close>, \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> are \<^latex>\<open>\texttt{PRF}\<close>s,
      and \<^latex>\<open>\texttt{CCM}\<close> is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close>.
    \<^item> A MAC that is a \<^latex>\<open>\texttt{PRF}\<close> is unforgeable (@{text prf_imp_upf}).
    \<^item> If a mode is \<^latex>\<open>\texttt{IND-CPA}\<close> and a MAC is unforgeable, then their Encrypt-then-MAC
      composition is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close>
      (@{text etm_ind_cpa}, @{text etm_int_ctxt}), and hence \<^latex>\<open>\texttt{IND-CCA}\<close> by the theorem
      of \<^citet>\<open>BN00\<close> cited above (@{text etm_ind_cca}).
    \<^item> If an AEAD mode is \<^latex>\<open>\texttt{IND-CPA}\<close> and \<^latex>\<open>\texttt{INT-CTXT}\<close>, then it is
      \<^latex>\<open>\texttt{IND-CCA}\<close> (@{text aead_ind_cca}); in particular, \<^latex>\<open>\texttt{CCM}\<close> is
      \<^latex>\<open>\texttt{IND-CCA}\<close> (@{text ccm_ind_cca}).\<close>


subsection \<open>Proof Method\<close>

text \<open>\<^latex>\<open>\label{sec:method}\<close>All security proofs of this section are sequences of games
  \<^citep>\<open>Sho04 and BR06\<close> and share one structure. Let @{text \<A>} be an adversary against a
  mode, and let @{text \<B>} be the reduction, which runs @{text \<A>} and evaluates the mode with
  oracle access to the block cipher. The proofs proceed in the following steps, to which the
  later subsections refer by the letters given here.
    \<^item> \<^emph>\<open>(R) Real world.\<close> With the cipher under a random key as oracle, @{text \<B>} plays
      the game of @{text \<A>} against the mode. This is shown by induction on the input of the
      mode in its oracle form.
    \<^item> \<^emph>\<open>(I) Ideal world.\<close> With a lazily sampled random function as oracle, @{text \<B>} plays a game
      in which the mode runs on the table of the random function. By (R) and (I), the advantage
      of @{text \<A>} is at most the \<^latex>\<open>\texttt{PRF}\<close> advantage of @{text \<B>} plus the distance of
      this game from the ideal behaviour: a success probability of one half for
      \<^latex>\<open>\texttt{IND-CPA}\<close>, a random function on the messages for a MAC, and a game in which a
      forgery succeeds only by guessing the tag for \<^latex>\<open>\texttt{INT-CTXT}\<close>.
    \<^item> \<^emph>\<open>(B) Bad event.\<close> The game of (I) is compared with a game whose answers are fresh
      uniform values. Both oracles maintain a flag, which is set when two inputs of the random
      function coincide, and they behave identically until the flag is set. By the fundamental
      lemma of game playing \<^citep>\<open>BR06\<close>, the two games then differ by at most the
      probability that the flag is set.
    \<^item> \<^emph>\<open>(C) Counting.\<close> The probability of the flag is bounded. If every query sets it with
      probability at most @{text p} in every reachable state, a union bound over the @{text q}
      queries gives @{text "p \<cdot> q"}; this is the case for \<^latex>\<open>\texttt{CTR}\<close> and \<^latex>\<open>\texttt{CBC}\<close>.
      For \<^latex>\<open>\texttt{CBC-MAC}\<close>, \<^latex>\<open>\texttt{CMAC}\<close> and \<^latex>\<open>\texttt{CCM}\<close>, such a bound holds only on
      average over the chaining values that the adversary has not seen, and a separate argument
      is required (\<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>).
    \<^item> \<^emph>\<open>(H) One half.\<close> In the \<^latex>\<open>\texttt{IND-CPA}\<close> proofs, the answers of the last game do not depend
      on the hidden bit, so every terminating adversary guesses the bit with probability one
      half.

  The steps (R) and (I) are the same for all modes of one kind and are proved once: in
  \<^latex>\<open>Section~\ref{sec:cpa-red}\<close> for the \<^latex>\<open>\texttt{IND-CPA}\<close> notion of the confidentiality modes, in
  \<^latex>\<open>Section~\ref{sec:mac-red}\<close> for the \<^latex>\<open>\texttt{PRF}\<close> notion of the MACs, and in
  \<^latex>\<open>Section~\ref{sec:ccm}\<close> for the two notions of \<^latex>\<open>\texttt{CCM}\<close>. The coupling of step (B) uses the
  rules of CryptHOL for oracles that are bisimilar until a flag is set (theory
  @{text GPV_Bisim}).\<close>


subsection \<open>CryptHOL in Brief\<close>

text \<open>\<^latex>\<open>\label{sec:crypthol}\<close>The games are written in CryptHOL \<^citep>\<open>Loc16 and BLS20\<close>, a
  framework for game-based proofs in Isabelle/HOL. This subsection introduces the concepts of
  CryptHOL that the definitions and theorem statements below use. The proofs use further lemmas
  about them, which are named where they occur.

  \<^emph>\<open>Probability distributions.\<close> CryptHOL builds on the formalization of discrete
  probability distributions by \<^citet>\<open>HLT15\<close>.
    \<^item> @{typ "'a spmf"} is the type of discrete subprobability distributions on @{typ 'a}. The
      total probability may be less than one; the missing part stands for failure or
      non-termination. @{text "spmf p x"} is the probability of the outcome @{text x} under
      @{text p}, @{text "set_spmf p"} is the support of @{text p}, and @{const lossless_spmf}
      states that the total probability is one.
    \<^item> @{const return_spmf} gives the distribution that yields one value with certainty. The
      expression @{text "p \<bind> f"}, also written with @{text do}-notation, samples @{text x}
      according to @{text p} and continues with the distribution @{text "f x"}, and
      @{text "map_spmf f p"} is the image of @{text p} under @{text f}.
    \<^item> @{text "spmf_of_set A"} is the uniform distribution on a finite non-empty set @{text A},
      and @{const coin_spmf} is the uniform distribution on the Booleans.
    \<^item> @{text "rel_spmf R p q"} states that @{text p} and @{text q} can be coupled: there is a
      joint distribution whose marginals are @{text p} and @{text q} and whose support satisfies
      the relation @{text R}. For the equality relation, this is the equality of the two
      distributions. Couplings relate the steps of two games.

  \<^emph>\<open>Adversaries and oracles.\<close>
    \<^item> A generative probabilistic value of type @{typ "('a, 'out, 'in) gpv"} is a probabilistic
      program that sends queries of type @{typ 'out} to an oracle, receives answers of type
      @{typ 'in}, and ends with a result of type @{typ 'a}. @{text "Done x"} ends with the result
      @{text x}, @{text "Pause y c"} sends the query @{text y} and continues with @{text "c z"} for
      the answer @{text z}, and @{text "lift_spmf p"} samples from the distribution @{text p}.
      Generative probabilistic values are also written in @{text do}-notation. Adversaries and
      reductions are generative probabilistic values; for example, an adversary against a
      confidentiality mode sends pairs of messages, receives an IV and a ciphertext, or
      @{const None} for an inadmissible query, and ends with its guess of the hidden bit
      (@{text cpa_adversary} in \<^latex>\<open>Section~\ref{sec:adversaries}\<close>).
    \<^item> An oracle with a state of type @{typ 's} is a function of type
      @{typ "'s \<Rightarrow> 'out \<Rightarrow> ('in \<times> 's) spmf"}, called a callee: given the current state and a
      query, it returns a distribution on pairs of an answer and a new state.
    \<^item> @{text "exec_gpv \<O> \<A> s"} runs @{text \<A>} with the oracle @{text \<O>} from the initial state
      @{text s} and yields the distribution of the result of @{text \<A>} together with the final
      state of the oracle; @{text run_gpv} discards the final state. A game typically samples a
      key and possibly a hidden bit, runs the adversary with an oracle that uses them, and
      evaluates the result.
    \<^item> @{text "inline \<C> \<A> s"} replaces every query @{text y} of @{text \<A>} by the generative
      probabilistic value @{text "\<C> s y"}, which may itself query another oracle and updates
      the state @{text s}. The reductions are built in this way: they answer the queries of the
      adversary by programs that query the cipher. Running @{text "inline \<C> \<A> s"} with an oracle
      @{text \<O>} is the same as running @{text \<A>} with the oracle that runs @{text \<C>} with
      @{text \<O>} (lemma @{text exec_gpv_inline}).
    \<^item> The statement that @{text \<A>} sends at most @{text q} queries in every execution is
      written @{text "interaction_any_bounded_by \<A> q"}, and
      @{text "interaction_bounded_by P \<A> q"} counts only the queries that satisfy @{text P}.
      The statement @{text "lossless_gpv \<I>_full \<A>"} says that @{text \<A>} terminates with
      probability one whatever the answers of the oracle are; the interface @{const \<I>_full}
      admits every query and every answer.

  \<^emph>\<open>Random functions and bad events.\<close>
    \<^item> @{text random_oracle} is a lazily sampled random function. Its state is the partial map
      @{typ "'a \<rightharpoonup> 'b"} of the values sampled so far. On an input that is in the map, it
      answers the stored value; on a new input, it samples a fresh value, stores it and answers
      it. Started with the empty map, it is indistinguishable from a function that is chosen
      uniformly at random before the game starts.
    \<^item> The locale @{text prf} of \<^citet>\<open>LSB17\<close> defines the \<^latex>\<open>\texttt{PRF}\<close> game. In
      @{text game_0}, the adversary queries the keyed function under a key from the key
      generator; in @{text game_1}, it queries @{text random_oracle}; the @{text advantage} is the
      absolute difference of the probabilities that the adversary outputs @{const True}. The
      definitions are displayed in \<^latex>\<open>Section~\ref{sec:prf}\<close>.
    \<^item> Step (B) of \<^latex>\<open>Section~\ref{sec:method}\<close> uses two results. Lemma
      @{text exec_gpv_oracle_bisim_bad_full} of CryptHOL: if two oracles give the same answers as
      long as a flag in their states is not set, and the flag stays set once it is set, then
      the two executions of a terminating adversary can be coupled such that they agree until
      the flag is set. The fundamental lemma of game playing (@{text fundamental_lemma}): the
      probabilities of an event in two such games differ by at most the probability of the
      flag.\<close>


subsection \<open>Conventions\<close>

text \<open>\<^latex>\<open>\label{sec:conventions}\<close>The games are stated in CryptHOL \<^citep>\<open>BLS20\<close>, which
  builds on the formalization of discrete probability distributions by \<^citet>\<open>HLT15\<close>. The
  following conventions apply.
    \<^item> A game is a discrete subprobability distribution on the Booleans, and the probability of
      @{const True} is the probability that the adversary wins.
    \<^item> An adversary is a generative probabilistic value that queries an oracle
      (\<^latex>\<open>Section~\ref{sec:crypthol}\<close>). The predicate
      @{const interaction_any_bounded_by} bounds the number of its queries, and
      @{const lossless_gpv} states that it terminates.
    \<^item> Oracles check their inputs and answer @{const None} to an input that is not admissible,
      such as a message that is too long.
    \<^item> The parameter @{text len} bounds the number of blocks, or of evaluations of the cipher,
      that one query may cause.
    \<^item> The bounds are stated relative to the cipher as a \<^latex>\<open>\texttt{PRF}\<close>;
      \<^latex>\<open>Section~\ref{sec:prp-bounds}\<close> restates them relative to the cipher as a
      \<^latex>\<open>\texttt{PRP}\<close>. Their collision terms have the same form as those of the cited
      papers; the subsections on \<^latex>\<open>\texttt{CBC-MAC}\<close> and \<^latex>\<open>\texttt{CMAC}\<close> compare
      the constants.
    \<^item> Symbols that follow a standard keep its names within the subsections on that mode: for
      \<^latex>\<open>\texttt{CCM}\<close>, @{text t}, @{text N}, @{text A}, @{text P} and @{text q} are the tag length,
      the nonce, the associated data, the payload and the length in bytes of the length field of SP
      800-38C, and for \<^latex>\<open>\texttt{CMAC}\<close>, @{text "K\<^sub>1"} and @{text "K\<^sub>2"} are the subkeys of SP
      800-38B. Elsewhere, @{text q} is the number of queries of the adversary @{text \<A>}, @{text len}
      or @{text m} bounds their length, @{text r} is the number of queries of a reduction, and
      @{text b} is the hidden bit.\<close>


subsection \<open>Modes with Oracle Access to the Cipher\<close>

text \<open>A reduction to the block cipher runs a mode without the key: it asks an oracle for every
  value of the cipher. These are the modes in that form. Run with the oracle
  @{text "\<lambda>x. E x"}, they compute the functions of \<^latex>\<open>Section~\ref{sec:modes}\<close>.\<close>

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

definition cmac_gpv :: "byte list \<Rightarrow> block bc_gpv" where
  "cmac_gpv m = do {
     l \<leftarrow> Pause 0 Done;
     let k1 = dbl l;
     let k2 = dbl k1;
     let n = max 1 ((length m + 15) div 16);
     let last_bytes = drop (16 * (n - 1)) m;
     let last_block = (if length last_bytes = 16 then of_bytes last_bytes XOR k1
                       else of_bytes (cmac_pad last_bytes) XOR k2);
     cbc_mac_gpv (blocks_of (take (16 * (n - 1)) m) @ [last_block])
   }"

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

definition ccm_decrypt_gpv ::
    "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list option bc_gpv" where
  "ccm_decrypt_gpv t N A C =
     (if length C < t then Done None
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

text \<open>\<^latex>\<open>\label{sec:adversaries}\<close>There are five kinds of adversaries, one for each
  type below:
    \<^item> against a confidentiality mode (@{text cpa_adversary}): queries are pairs of messages,
      answers are an IV and a ciphertext, and the result is a guess of the hidden bit;
    \<^item> against a MAC as a pseudo-random function (@{text mac_adversary}): queries are
      messages, answers are tags, and the result is a bit;
    \<^item> a forger against a MAC (@{text forger}): queries are messages, answers are tags, and the
      result is a message and a tag;
    \<^item> against an AEAD mode in the \<^latex>\<open>\texttt{IND-CPA}\<close> game (@{text aead_cpa_adversary}):
      queries are a nonce, associated data and two messages;
    \<^item> a forger against an AEAD mode (@{text aead_forger}): queries are a nonce, associated data
      and a message, and the result is a nonce, associated data and a ciphertext.

  In all cases, an inadmissible query is answered with @{const None}.\<close>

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

text \<open>The reduction from a forger to a distinguisher checks the forgery with one more
  query.\<close>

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

text \<open>A random function on the inputs that satisfy @{text V}, sampled lazily.\<close>

definition rf_oracle :: "('m \<Rightarrow> bool) \<Rightarrow> ('m \<rightharpoonup> 't::finite) \<Rightarrow> 'm \<Rightarrow> ('t option \<times> ('m \<rightharpoonup> 't)) spmf" where
  "rf_oracle V \<sigma> m =
     (if V m then map_spmf (apfst Some) (random_function.random_oracle (spmf_of_set UNIV) \<sigma> m)
      else return_spmf (None, \<sigma>))"

text \<open>The number of calls of the cipher that \<^latex>\<open>\texttt{CCM}\<close> makes for one input, and the inputs
  that the games allow: valid parameters and at most @{text len} calls. Both depend only on the
  lengths of the nonce, the associated data and the payload. A forgery is judged by the payload
  length that its ciphertext implies.\<close>

definition ccm_cost :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> nat" where
  "ccm_cost t N A P = length (ccm_format t N A P) div 16 + (length P + 15) div 16 + 1"

definition ccm_admissible :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_admissible t len N A P \<longleftrightarrow> ccm_valid t N A P \<and> ccm_cost t N A P \<le> len"

definition ccm_forgery_ok :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> bool" where
  "ccm_forgery_ok t len N A C \<longleftrightarrow> t \<le> length C \<and> ccm_admissible t len N A (drop t C)"

text \<open>The switching lemma (@{text prf_le_prp} in \<^latex>\<open>Section~\ref{sec:prf}\<close>) needs the number
  of queries of a reduction and its termination. The following lemmas provide both. A reduction
  runs the adversary and answers each of its queries by a program that queries the cipher, so
  it makes at most @{text "q \<cdot> k"} queries if the adversary makes at most @{text q} and every
  answer takes at most @{text k}. Counting is done in the natural numbers, embedded into
  @{typ enat}.\<close>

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

text \<open>The programs of the modes make one query for each block, and they terminate.\<close>

lemma ctr_gpv_bounded: "interaction_any_bounded_by (ctr_gpv c0 xs) (enat (length xs))"
proof (induction xs arbitrary: c0)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
    unfolding ctr_gpv.simps(2) length_Cons
    by (rule any_bounded_Pause_bind) (rule any_bounded_bind_Done[OF Cons.IH]; blast)
qed

lemma cbc_gpv_bounded: "interaction_any_bounded_by (cbc_gpv y xs) (enat (length xs))"
proof (induction xs arbitrary: y)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
    unfolding cbc_gpv.simps(2) length_Cons
    by (rule any_bounded_Pause_bind) (rule any_bounded_bind_Done[OF Cons.IH]; blast)
qed

lemma cbc_chain_gpv_bounded: "interaction_any_bounded_by (cbc_chain_gpv y xs) (enat (length xs))"
proof (induction xs arbitrary: y)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
    unfolding cbc_chain_gpv.simps(2) length_Cons
    by (rule any_bounded_Pause_bind) (rule Cons.IH)
qed

lemma cbc_mac_gpv_bounded: "interaction_any_bounded_by (cbc_mac_gpv xs) (enat (length xs))"
  unfolding cbc_mac_gpv_def by (rule cbc_chain_gpv_bounded)

lemma query_all_bounded: "interaction_any_bounded_by (query_all xs) (enat (length xs))"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
    unfolding query_all.simps(2) length_Cons
    by (rule any_bounded_Pause_bind) (rule any_bounded_bind_Done[OF Cons.IH]; blast)
qed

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

text \<open>The reductions. If the program for an admissible query makes at most @{text k} queries,
  the reduction makes at most @{text "q \<cdot> k"}; the reduction for forgeries of an AEAD mode
  adds one decryption.\<close>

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
  assumes "interaction_any_bounded_by \<A> (enat q)" and "\<And>x. V x \<Longrightarrow> length x \<le> m"
  shows "interaction_any_bounded_by (mac_reduction cbc_mac_gpv V \<A>) (enat (q * m))"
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


subsection \<open>Block Ciphers\<close>

text \<open>The locale fixes a block cipher on 128-bit blocks together with a key generator. The
  cipher is a permutation for every key. AES with each of its three key lengths is an instance
  (\<^latex>\<open>Section~\ref{sec:aes-inst}\<close>).\<close>

locale block_cipher =
  fixes key_gen :: "'key spmf"
    and cipher :: "'key \<Rightarrow> block \<Rightarrow> block"
  assumes lossless_key_gen: "lossless_spmf key_gen"
    and inj_cipher: "inj (cipher k)"
begin

abbreviation inv_cipher :: "'key \<Rightarrow> block \<Rightarrow> block" where
  "inv_cipher k \<equiv> Hilbert_Choice.inv (cipher k)"


subsection \<open>Pseudo-Random Functions and Permutations\<close>

text \<open>\<^latex>\<open>\label{sec:prf}\<close>The advantage of an adversary against the cipher as a
  pseudo-random function (@{text cipher_prf.advantage}) is its advantage in distinguishing the
  cipher under a random key from a random function, and its advantage against the cipher as a
  pseudo-random permutation (@{text prp_advantage}) is that in distinguishing it from a random
  permutation. The second is the usual assumption on a block cipher, and the first is what the
  proofs for the modes need. The switching lemma \<^citep>\<open>BR06\<close> bounds the first by the
  second.\<close>

sublocale cipher_prf: "prf" key_gen cipher "spmf_of_set (UNIV :: block set)" .

sublocale cipher_rp: rp_rf "UNIV :: block set"
  by unfold_locales simp_all

text \<open>The \<^latex>\<open>\texttt{PRF}\<close> game is that of \<^citet>\<open>LSB17\<close>, instantiated with the cipher, the key
  generator and the uniform distribution on blocks. The keyed oracle, the random function, the
  two games and the advantage are defined as follows:
  @{thm [display, show_question_marks = false] cipher_prf.prf_oracle_def
    cipher_prf.random_oracle_def cipher_prf.game_0_def cipher_prf.game_1_def
    cipher_prf.advantage_def}
  The game with a random permutation runs the adversary with a lazily sampled random permutation
  instead:
  @{thm [display, show_question_marks = false] cipher_rp.game_def}
  The game with the random permutation is @{text "cipher_rp.prp_game"}, an abbreviation of
  @{text "cipher_rp.game True"}.\<close>

definition prp_advantage :: "bool bc_gpv \<Rightarrow> real" where
  "prp_advantage \<A> = \<bar>spmf (cipher_prf.game_0 \<A>) True - spmf (cipher_rp.prp_game \<A>) True\<bar>"

text \<open>The term @{text "q\<^sup>2/2\<^sup>1\<^sup>2\<^sup>8"} is that of the formalization of the switching lemma
  by \<^citet>\<open>LSB17\<close>, which the proof uses. The lemma of \<^citet>\<open>BR06\<close> has the slightly
  smaller term @{text "q(q - 1)/2\<^sup>1\<^sup>2\<^sup>9"}.\<close>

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
  mode with a uniformly random initial value. The adversary submits two messages of the same
  number of blocks, at most @{text len}, and receives the IV and the encryption of the first
  message if the hidden bit is set, and of the second otherwise. Its advantage is the distance of
  its success probability from one half, so it lies between 0 and 1/2.\<close>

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

text \<open>\<^latex>\<open>\label{sec:ecb}\<close>A single query suffices \<^citep>\<open>BDJR97\<close>: the adversary
  submits two equal blocks against two different blocks. The ciphertext blocks are equal
  exactly in the first case, since the cipher is a permutation. The adversary always wins, so
  its advantage is 1/2, the largest possible value.\<close>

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
  \<^latex>\<open>Sections~\ref{sec:ctr} and~\ref{sec:cbc}\<close>, for adversaries that make at most @{text q}
  queries of at most @{text len} blocks each. Both proofs replace the cipher by a random
  function, at the cost of its \<^latex>\<open>\texttt{PRF}\<close> advantage. With a random function, the answers are
  uniform blocks, independent of the hidden bit, as long as no input of the random function
  repeats. The collision terms bound the probability of a repetition:
  @{text "2 \<cdot> len \<cdot> q\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"} for \<^latex>\<open>\texttt{CTR}\<close>, where only the runs of counter blocks of
  two queries can overlap, and @{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"} for \<^latex>\<open>\texttt{CBC}\<close>, where any two
  cipher inputs can collide. The bounds of \<^citet>\<open>BDJR97\<close> are of the same form.\<close>



subsection \<open>Security of Message Authentication Codes\<close>

text \<open>\<^latex>\<open>\label{sec:mac-notions}\<close>Two notions are defined for a MAC whose inputs are
  restricted to those that satisfy @{text V}:
    \<^item> pseudo-random function: the adversary cannot tell the MAC under a random key from a random
      function on the allowed inputs;
    \<^item> unpredictable function: after seeing tags of its choice, the adversary cannot produce the
      tag of an allowed message that it has not asked for. This is the unforgeability of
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

text \<open>A pseudo-random function is unpredictable: the value of a random function at a new input
  is guessed with probability one over the number of tags. This holds for every MAC and every
  forger.\<close>

theorem prf_imp_upf:
  fixes M :: "(block, 'm, 't::finite) mac_mode"
  shows "upf_advantage M V \<A>
    \<le> mac_prf_advantage M V (upf_reduction V \<A>) + 1 / card (UNIV :: 't set)"
proof -
  let ?B = "upf_reduction V \<A>"
  txt \<open>Real world: with the MAC as oracle, the reduction plays the forgery game.\<close>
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
    the random function, whose domain stays inside @{text L}. So the final query is new to the
    table and its value is a uniform guess.\<close>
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

text \<open>The game admits a single forgery attempt. With several attempts, a second guess for
  the same message would meet a value that is already in the table of the random function,
  and the argument above would not apply. The notion with @{text q} attempts
  (@{text upf.advantage} of \<^citet>\<open>LSB17\<close>) is implied by the present one with a loss of a
  factor @{text q}; the theory @{text Guessing_Many_One} of the same entry contains the generic
  argument. This implication is not formalized here.\<close>

text \<open>\<^latex>\<open>\texttt{CBC-MAC}\<close> is a pseudo-random function on every prefix-free set of messages, and
  unpredictable on messages of one fixed length: theorems @{text cbc_mac_prf},
  @{text cbc_mac_prf_fixed} and @{text cbc_mac_upf} in \<^latex>\<open>Section~\ref{sec:cbc-mac}\<close>. For
  messages of at most @{text m} blocks, the collision term is
  @{text "(q \<cdot> m)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"}, as in the full version of \<^citet>\<open>BR06\<close>;
  \<^citet>\<open>BPR05\<close> improve it to a term that is roughly linear in @{text m}.\<close>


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



text \<open>\<^latex>\<open>\texttt{CMAC}\<close> is a pseudo-random function on messages of any byte length: for at most
  @{text q} messages of at most @{text len} blocks each, the advantage exceeds that of the
  reduction against the cipher by at most @{text "(q \<cdot> len + 1)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"}
  (theorem @{text cmac_prf} in \<^latex>\<open>Section~\ref{sec:cmac}\<close>). The masks of the last block replace
  the restriction to prefix-free messages \<^citep>\<open>IK03\<close>.\<close>


subsection \<open>Security of Authenticated Encryption\<close>

text \<open>\<^latex>\<open>\label{sec:aead-notions}\<close>Two games are defined for an AEAD mode whose inputs are
  restricted by @{text V} (nonce, associated data, message). The encryption oracle answers only
  the first query for each nonce, so every adversary is nonce-respecting.
    \<^item> \<^latex>\<open>\texttt{IND-CPA}\<close>: left-or-right as for the confidentiality modes.
    \<^item> \<^latex>\<open>\texttt{INT-CTXT}\<close>: after seeing ciphertexts of its choice, the adversary outputs a nonce,
      associated data and a ciphertext. It wins if the oracle did not return this ciphertext for
      this nonce and data, the forgery is allowed by @{text W}, and decryption accepts it. This is
      the authenticity of \<^citet>\<open>Jon02\<close> with one forgery attempt.\<close>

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

text \<open>For at most @{text q} encryptions that evaluate the cipher at most @{text len} times
  each, \<^latex>\<open>\texttt{CCM}\<close> with tags of @{text t} bytes is \<^latex>\<open>\texttt{IND-CPA}\<close> with the collision term
  @{text "(q \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8"}, and \<^latex>\<open>\texttt{INT-CTXT}\<close> with the terms
  @{text "((q + 1) \<cdot> len)\<^sup>2 / 2\<^sup>1\<^sup>2\<^sup>8 + 1 / 2\<^sup>8\<^sup>t"}: theorems @{text ccm_ind_cpa}
  and @{text ccm_int_ctxt} in \<^latex>\<open>Section~\ref{sec:ccm}\<close>. The bounds of \<^citet>\<open>Jon02\<close>
  are of the same form.\<close>


subsection \<open>Encrypt-then-MAC\<close>

text \<open>\<^latex>\<open>\label{sec:etm}\<close>Encrypt-then-MAC \<^citep>\<open>BN00\<close> composes a confidentiality mode with a MAC under
  two independent keys: the tag is computed on the IV and the ciphertext, and decryption checks
  it first. The MAC is any MAC on pairs of an IV and a list of blocks.

  Of the three generic compositions, only this one is secure for every \<^latex>\<open>\texttt{IND-CPA}\<close> mode and
  every strongly unforgeable MAC \<^citep>\<open>\<open>Section 4\<close> in BN00\<close>. For a deterministic MAC that is verified by
  recomputing the tag, as all MACs of this document are, every message has exactly one valid tag, so
  unforgeability implies strong unforgeability. Encrypt-and-MAC tags the message, and a
  deterministic tag reveals whether two messages are equal, so it is not even \<^latex>\<open>\texttt{IND-CPA}\<close>.
  MAC-then-encrypt encrypts the tag with the message; its decryption runs on unauthenticated
  ciphertexts, and for some \<^latex>\<open>\texttt{IND-CPA}\<close> modes the result is not \<^latex>\<open>\texttt{IND-CCA}\<close>
  \<^citep>\<open>\<open>Section 4.2\<close> in BN00\<close>. With Encrypt-then-MAC, a modified ciphertext is rejected before it is
  decrypted, so a decryption oracle tells the adversary nothing new. The theorems below give
  \<^latex>\<open>\texttt{IND-CPA}\<close> from the mode and \<^latex>\<open>\texttt{INT-CTXT}\<close> from the MAC. \<^latex>\<open>\texttt{IND-CCA}\<close> then
  follows \<^citep>\<open>\<open>Theorem 3.1\<close> in BN00\<close>; \<^latex>\<open>Section~\ref{sec:library-notions}\<close> proves this
  in the \<^latex>\<open>\texttt{IND-CCA}\<close> game of \<^citet>\<open>LSB17\<close> (@{text etm_ind_cca}).
  \<^citet>\<open>Kra01\<close> obtains the corresponding result for secure channels. This order
  of encryption and authentication is also the one recommended for practice
  \<^citep>\<open>\<open>Section 7.5.3\<close> in Eck18\<close>.\<close>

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

text \<open>\<^latex>\<open>\texttt{IND-CPA}\<close> of the composition is the game of the mode with the tag added to every
  answer. The reduction chooses the MAC key and adds the tags, so the composition is as secure as
  the mode.\<close>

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
  tag. Fixing both keys and the hidden bit, the bit that the adversary outputs has the same
  distribution as against the oracle of the composition.\<close>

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
  have "rel_spmf (\<lambda>(a, s1) (a', s2). a = a' \<and> True)
      (exec_gpv (etm_red_oracle M T len ke km b) \<A> ((), ()))
      (exec_gpv (etm_lr_oracle M T len (ke, km) b) \<A> ())"
  proof (rule exec_gpv_oracle_bisim'[where X = "\<lambda>_ _. True"])
    fix s1 :: "unit \<times> unit" and s2 :: unit and y :: "block list \<times> block list"
    show "rel_spmf (\<lambda>(a, s1) (a', s2). a = a' \<and> True)
        (etm_red_oracle M T len ke km b s1 y) (etm_lr_oracle M T len (ke, km) b s2 y)"
      by (cases s1; cases y) (auto simp: etm_red_oracle_def lr_oracle_def etm_lr_oracle_def
          etm_encrypt_def Let_def map_spmf_conv_bind_spmf split_def
          intro!: rel_spmf_bind_reflI)
  qed simp
  then show ?thesis
    unfolding spmf_rel_eq[symmetric] spmf_rel_map by (rule rel_spmf_mono) auto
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
  "etm_ind_cpa_advantage M T len \<A> \<le> ind_cpa_advantage M len (etm_cpa_reduction T \<A>)"
proof -
  have "ind_cpa_advantage M len (etm_cpa_reduction T \<A>) = etm_ind_cpa_advantage M T len \<A>"
    by (simp add: ind_cpa_advantage_def etm_cpa_game_eq etm_ind_cpa_advantage_def
        map_spmf_conv_bind_spmf split_def)
  then show ?thesis by simp
qed

text \<open>\<^latex>\<open>\texttt{INT-CTXT}\<close> of the composition, with one forgery: the adversary wins with a new
  triple of IV, ciphertext and tag that decryption accepts and whose MAC input satisfies
  @{text V}. Since the MAC is deterministic and decryption recomputes the tag, an accepted triple
  that the oracle did not return has an IV and a ciphertext that the MAC has not tagged, so a
  forgery against the composition is a forgery against the MAC. The MAC must be defined on all
  ciphertexts that the mode produces. Forgeries outside @{text V} are not counted, so a decryptor
  that uses the composition must reject them.\<close>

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

text \<open>The oracle that the reduction presents to the adversary: it encrypts under the first key
  and asks the tag oracle for the tag. The state is the unit state of the inlined callee and the
  set of MAC inputs asked so far.\<close>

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

text \<open>Fixing both keys, the oracle of the composition and the oracle of the reduction give the
  same answers. The set of MAC inputs of the reduction is the set of pairs of IV and ciphertext
  of the triples that the composition has returned, and each returned tag is the tag of its
  pair. This needs that the mode produces only ciphertexts that satisfy @{text V}.\<close>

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


text \<open>The game of the MAC against the reduction samples both keys, runs the adversary against
  the oracle of the reduction and checks the forgery. As for @{const etm_cpa_reduction}, the
  keys are exchanged to the order of the composition.\<close>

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

end


subsection \<open>Instantiation for AES\<close>

text \<open>\<^latex>\<open>\label{sec:aes-inst}\<close>AES with a uniformly random key of each length is a block
  cipher in the sense of the locale @{locale block_cipher}. Every theorem of the locale
  therefore holds for AES-128, AES-192 and AES-256, including the theorems that the following
  subsections add to the locale; \<^latex>\<open>Section~\ref{sec:aes-thms}\<close> states them for AES-256.
  The inverse cipher in the games is @{const aes_decrypt}, by
  @{thm [source] inv_aes_encrypt}.\<close>

interpretation aes128: block_cipher "spmf_of_set (UNIV :: 128 word set)" aes_encrypt
  by unfold_locales (simp_all add: inj_aes_encrypt)

interpretation aes192: block_cipher "spmf_of_set (UNIV :: 192 word set)" aes_encrypt
  by unfold_locales (simp_all add: inj_aes_encrypt)

interpretation aes256: block_cipher "spmf_of_set (UNIV :: 256 word set)" aes_encrypt
  by unfold_locales (simp_all add: inj_aes_encrypt)

end
