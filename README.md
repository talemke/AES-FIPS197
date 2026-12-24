# Formalization of the Advanced Encryption Standard (AES, FIPS 197) in Isabelle/HOL

This repository contains a formalization of the Advanced Encryption Standard (AES) and of six
block cipher modes of operation in Isabelle/HOL. It has three parts:

- An executable specification of AES for keys of 128, 192 and 256 bits. The specification follows
  FIPS 197. Decryption inverts encryption.
- Specifications of the confidentiality modes ECB, CBC and CTR, the message authentication codes
  CBC-MAC and CMAC, and the authenticated encryption mode CCM. They follow NIST SP 800-38A,
  SP 800-38B and SP 800-38C, and ISO/IEC 9797-1 for CBC-MAC.
- Game-based security proofs for the modes in the CryptHOL framework. The theorems are concrete
  bounds. For ECB, the session proves an attack.

## Assumptions and Limitations

- The security theorems are relative to the block cipher. Each bound contains the advantage of an
  adversary against the cipher as a pseudo-random function or as a pseudo-random permutation.
  This is the only cryptographic assumption. The session does not prove it for AES.
- The theorems hold in the single-user setting and for adversaries that terminate.
- The checks against the examples of the standards are proofs by evaluation. They trust the code
  generator of Isabelle. No theorem outside the two appendices depends on them.
- The security theorems use lemmas of CryptHOL whose proofs apply the local typedef rule of
  Types-To-Sets. This rule is an extension of the logic of Isabelle/HOL.
- The model covers the mathematical specification of AES and of the modes. It does not cover
  implementations or side channels.

Section 1.3 of the [document](AES/document/root.tex) gives the complete list of limitations.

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

## Requirements

- Isabelle2026 or Isabelle2025-2.
- The release of the Archive of Formal Proofs (AFP) for that Isabelle version, registered as a
  component (`isabelle components -u <afp>/thys`). The session uses the AFP sessions `CryptHOL`
  and `Game_Based_Crypto`.
- A LaTeX installation, for the PDF documents.

## Build

The [Makefile](Makefile) has the targets. `make pdf` checks the session and writes
`output/document.pdf` and `output/outline.pdf`, which is the document without the proofs.
`make jedit` opens the theories in Isabelle/jEdit.

## License

This project is available under the BSD 3-Clause License. See [LICENSE](LICENSE).
