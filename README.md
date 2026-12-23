# Formalization of the Advanced Encryption Standard (AES, FIPS 197) in Isabelle/HOL

## Session Overview

The Isabelle session `AES` is in the folder [`AES`](AES). The list gives the sections of the
document of the session in their order. The numbers are the section numbers of the document.
Each title is a link to the source file of its section.

- **1** [Introduction](AES/document/root.tex): Contributions, concrete security, limitations and
  related work.
- **2** [AES Block Cipher](AES/AES.thy): The cipher and the inverse cipher of FIPS 197 for keys
  of 128, 192 and 256 bits.
- **3** [Properties of the Cipher](AES/AES.thy): Decryption inverts encryption. Encryption with a
  fixed key is a permutation.
- **4** [Modes of Operation](AES/AES_Modes.thy): Bytes, blocks and the three kinds of modes
  (Sections 4.1 to 4.5).
  - **4.6** [Electronic Codebook (ECB)](AES/AES_Mode_ECB.thy): Definition. Decryption inverts
    encryption.
  - **4.7** [Cipher Block Chaining (CBC)](AES/AES_Mode_CBC.thy): Definition. Decryption inverts
    encryption.
  - **4.8** [Counter Mode (CTR)](AES/AES_Mode_CTR.thy): Definition. Decryption inverts
    encryption.
  - **4.9** [CBC-MAC](AES/AES_Mode_CBC_MAC.thy): Definition. A forgery with messages of different
    lengths.
  - **4.10** [CMAC](AES/AES_Mode_CMAC.thy): Definition for messages that are byte strings.
  - **4.11** [Counter with CBC-MAC (CCM)](AES/AES_Mode_CCM.thy): Definition. Decryption inverts
    encryption.
- **5** [Security of the Modes of Operation](AES/AES_Security.thy): Security notions, games and
  generic results (Sections 5.1 to 5.15). ECB is not IND-CPA.
  - **5.16** [Reduction for IND-CPA](AES/AES_CPA_Reduction.thy): The common part of the IND-CPA
    proofs for CTR and CBC.
  - **5.17** [CTR with a Random IV is IND-CPA](AES/AES_CTR_IND_CPA.thy): Proof of the theorem
    `ctr_ind_cpa`.
  - **5.18** [CBC with a Random IV is IND-CPA](AES/AES_CBC_IND_CPA.thy): Proof of the theorem
    `cbc_ind_cpa`.
  - **5.19** [Reduction for MACs as Pseudo-Random Functions](AES/AES_MAC_Reduction.thy): The
    common part of the PRF proofs for CBC-MAC and CMAC.
  - **5.20** [CBC-MAC is a PRF on Prefix-Free Messages](AES/AES_CBC_MAC_PRF.thy): Proofs of the
    theorems `cbc_mac_prf` and `cbc_mac_upf` (unforgeability).
  - **5.21** [CMAC is a PRF on Messages of Variable Length](AES/AES_CMAC_PRF.thy): Proofs of the
    theorems `cmac_prf` and `cmac_upf` (unforgeability).
  - **5.22** [CCM is IND-CPA and INT-CTXT](AES/AES_CCM_Security.thy): Proofs of the theorems
    `ccm_ind_cpa` and `ccm_int_ctxt`.
  - **5.23** [Composition Step for IND-CCA](AES/AES_CCA_Composition.thy): The step from IND-CPA
    and INT-CTXT to IND-CCA for a general encryption oracle.
  - **5.24** [IND-CPA and INT-CTXT imply IND-CCA](AES/AES_IND_CCA.thy): The composition theorem
    for authenticated encryption with a nonce. CCM is IND-CCA.
  - **5.25** [Several Forgery Attempts against a MAC](AES/AES_MAC_Attempts.thy): A game with
    several forgery attempts. Two bounds for CBC-MAC and CMAC.
  - **5.26** [Results in the Games of the Library](AES/AES_Library_Notions.thy): CTR, CBC and
    Encrypt-then-MAC in the games of the library `Game_Based_Crypto`.
  - **5.27** [Encrypt-then-MAC with CTR and CMAC](AES/AES_EtM_CTR_CMAC.thy): The composition of
    CTR and CMAC is IND-CCA.
  - **5.28** [Bounds Relative to a Pseudo-Random Permutation](AES/AES_PRP_Bounds.thy): The main
    theorems with the cipher as a PRP.
- **6** [Conclusion](AES/document/root.tex): Summary and future work.
- **A** [Test Vectors](AES/AES_TestVectors.thy): Checks of the cipher against the examples of
  FIPS 197.
- **B** [Test Vectors for the Modes](AES/AES_Mode_TestVectors.thy): Checks of the modes against
  the examples of SP 800-38A, SP 800-38B and SP 800-38C.

IND-CPA and IND-CCA are indistinguishability under chosen-plaintext attack and under
chosen-ciphertext attack. INT-CTXT is integrity of ciphertexts. A PRF is a pseudo-random
function, and a PRP is a pseudo-random permutation. A MAC is a message authentication code, and
an IV is an initialization vector.

## License

This project is available under the BSD 3-Clause License. See [LICENSE](LICENSE).
