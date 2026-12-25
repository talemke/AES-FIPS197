section \<open>Modes of Operation\<close>

text \<open>\<^latex>\<open>\label{sec:modes}\<close>A mode of operation turns a block cipher into a scheme on
  sequences of blocks or bytes \<^citep>\<open>\<open>Section 7.5.3\<close> in Eck18\<close>. Three kinds are used here:
    \<^item> confidentiality modes, which map plaintext blocks to ciphertext blocks, as in NIST
      SP 800-38A \<^citep>\<open>"SP800-38A"\<close>;
    \<^item> message authentication codes (MACs), which map a message to a tag, as in NIST
      SP 800-38B \<^citep>\<open>"SP800-38B"\<close>;
    \<^item> authenticated encryption with associated data (AEAD), whose decryption can fail, as in
      NIST SP 800-38C \<^citep>\<open>"SP800-38C"\<close>.

  A mode is a construction that uses the cipher as a black box. Its correctness (decryption
  inverts encryption) is proved here for every cipher. Its security is proved in
  \<^latex>\<open>Section~\ref{sec:security}\<close>, which introduces the security notions used in the remarks
  below (\<^latex>\<open>Section~\ref{sec:notions}\<close>). The bounds are stated relative to the cipher as a
  pseudo-random function. \<^latex>\<open>Section~\ref{sec:prp-bounds}\<close> restates them relative to the
  cipher as a pseudo-random permutation.

  Each kind receives the forward cipher. Decryption also receives the inverse cipher, because
  some modes need it (as \<^latex>\<open>\texttt{CBC}\<close> does) and others do not (as \<^latex>\<open>\texttt{CTR}\<close> does).

  Of the modes that the technical guideline of the German Federal Office for Information
  Security recommends, this document specifies the following
  \<^citep>\<open>\<open>Sections 3.1.1 and 5.2\<close> in BSI26\<close>:
    \<^item> \<^latex>\<open>\texttt{CBC}\<close> and \<^latex>\<open>\texttt{CTR}\<close> for encryption without authentication;
    \<^item> \<^latex>\<open>\texttt{CCM}\<close> for authenticated encryption;
    \<^item> \<^latex>\<open>\texttt{CMAC}\<close> for message authentication.

  \<^latex>\<open>\texttt{ECB}\<close> and the plain \<^latex>\<open>\texttt{CBC-MAC}\<close> are specified as well.
  \<^latex>\<open>\texttt{CMAC}\<close> and \<^latex>\<open>\texttt{CCM}\<close> build on \<^latex>\<open>\texttt{CBC-MAC}\<close>. The weaknesses of
  \<^latex>\<open>\texttt{ECB}\<close> and \<^latex>\<open>\texttt{CBC-MAC}\<close> motivate the security notions of
  \<^latex>\<open>Section~\ref{sec:notions}\<close>. Other standardized modes, such as \<^latex>\<open>\texttt{OFB}\<close>, \<^latex>\<open>\texttt{CFB}\<close>,
  \<^latex>\<open>\texttt{XTS}\<close> and \<^latex>\<open>\texttt{GCM}\<close>
  \<^citep>\<open>Rog11\<close>, are outside the scope of this document.\<close>

theory AES_Modes
  imports AES
begin \<comment> \<open>begin-theory \<open>AES_Modes\<close>\<close>

unbundle bit_operations_syntax

subsection \<open>Bytes and Blocks\<close>

text \<open>Byte strings are split into 16-byte blocks, most significant byte first as in
  FIPS 197. The modes apply @{text blocks_of} only to strings whose length is a multiple of 16.
  For another length, the last block has leading zero bytes.\<close>

fun chunks :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list list" where
  "chunks n [] = []"
| "chunks n xs = (if n = 0 then [] else take n xs # chunks n (drop n xs))"

definition blocks_of :: "byte list \<Rightarrow> block list" where
  "blocks_of xs = map of_bytes (chunks 16 xs)"

definition bytes_of_block :: "block \<Rightarrow> byte list" where
  "bytes_of_block b = map (byte_at b) [0..<16]"

definition xor_bytes :: "byte list \<Rightarrow> byte list \<Rightarrow> byte list" where
  "xor_bytes = map2 (XOR)"

text \<open>@{text "be_bytes k x"} is the integer @{text x} as @{text k} bytes, most significant byte
  first. For @{text "x \<ge> 256\<^sup>k"}, it gives the bytes of @{text "x mod 256\<^sup>k"}.\<close>

definition be_bytes :: "nat \<Rightarrow> nat \<Rightarrow> byte list" where
  "be_bytes k x = map (\<lambda>i. of_nat (x div 256 ^ (k - Suc i))) [0..<k]"

lemma length_bytes_of_block [simp]: "length (bytes_of_block b) = 16"
  by (simp add: bytes_of_block_def)

lemma length_xor_bytes [simp]: "length (xor_bytes a b) = min (length a) (length b)"
  by (simp add: xor_bytes_def)

lemma xor_bytes_cancel [simp]: "length a \<le> length b \<Longrightarrow> xor_bytes (xor_bytes a b) b = a"
  by (induct a arbitrary: b) (auto simp: xor_bytes_def Suc_le_length_iff xor.assoc)

text \<open>The functions @{const blocks_of} and @{const bytes_of_block} are related as follows. For a
  string whose length is a multiple of 16, the bytes of its blocks are the string.\<close>

lemma bytes_of_block_of_bytes: "length bs = 16 \<Longrightarrow> bytes_of_block (of_bytes bs :: block) = bs"
  by (rule nth_equalityI) (simp_all add: bytes_of_block_def byte_at_of_bytes)

lemma of_bytes_bytes_of_block: "of_bytes (bytes_of_block b) = b"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(128)"
  then have n: "n < 128"
    by simp
  then have k: "n div 8 < 16"
    by simp
  then have "128 - 8 * Suc (15 - n div 8) = 8 * (n div 8)"
    by (simp add: diff_mult_distrib2)
  then have e: "128 - 8 * Suc (15 - n div 8) + n mod 8 = n"
    by simp
  have "rev (bytes_of_block b) ! (n div 8) = byte_at b (15 - n div 8)"
    using k by (simp add: bytes_of_block_def rev_nth)
  then show "bit (of_bytes (bytes_of_block b) :: block) n \<longleftrightarrow> bit b n"
    using n e by (simp add: bit_of_bytes bit_byte_at)
qed

lemma concat_blocks_of: "16 dvd length xs \<Longrightarrow> concat (map bytes_of_block (blocks_of xs)) = xs"
proof (induct "16 :: nat" xs rule: chunks.induct)
  case 1
  then show ?case
    by (simp add: blocks_of_def)
next
  case (2 v va)
  let ?xs = "v # va"
  have len: "16 \<le> length ?xs"
    using "2.prems" by (auto dest: dvd_imp_le)
  have "16 dvd length ?xs - 16"
    using "2.prems" by (rule dvd_diff_nat) simp
  then have "16 dvd length (drop 16 ?xs)"
    by (simp only: length_drop)
  then have IH: "concat (map bytes_of_block (blocks_of (drop 16 ?xs))) = drop 16 ?xs"
    using "2.hyps" by simp
  have "blocks_of ?xs = of_bytes (take 16 ?xs) # blocks_of (drop 16 ?xs)"
    by (simp add: blocks_of_def del: take_Suc_Cons drop_Suc_Cons)
  then show ?case
    using IH len by (simp add: bytes_of_block_of_bytes del: take_Suc_Cons drop_Suc_Cons)
qed

lemma blocks_of_inj: "16 dvd length A \<Longrightarrow> 16 dvd length A' \<Longrightarrow> blocks_of A = blocks_of A' \<Longrightarrow> A = A'"
  by (drule arg_cong[where f = "\<lambda>bs. concat (map bytes_of_block bs)"]) (simp add: concat_blocks_of)

lemma length_concat_bytes: "length (concat (map bytes_of_block bs)) = 16 * length bs"
  by (induct bs) simp_all

lemma length_blocks_of: "16 dvd length xs \<Longrightarrow> 16 * length (blocks_of xs) = length xs"
  using length_concat_bytes[of "blocks_of xs"] by (simp add: concat_blocks_of)


subsection \<open>Confidentiality Modes\<close>

text \<open>Encryption and decryption take an initial value of type @{typ 'iv}, such as an IV or a
  counter block. Padding is not part of these modes: messages are lists of whole blocks.\<close>

datatype ('iv, 'b) block_mode = Block_Mode
  (mode_encrypt: "('b \<Rightarrow> 'b) \<Rightarrow> 'iv \<Rightarrow> 'b list \<Rightarrow> 'b list")
  (mode_decrypt: "('b \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'iv \<Rightarrow> 'b list \<Rightarrow> 'b list")

text \<open>A mode is correct if decryption inverts encryption whenever the inverse cipher inverts
  the forward cipher.\<close>

definition mode_correct :: "('iv, 'b) block_mode \<Rightarrow> bool" where
  "mode_correct M \<longleftrightarrow>
     (\<forall>E D iv bs. (\<forall>b. D (E b) = b) \<longrightarrow> mode_decrypt M E D iv (mode_encrypt M E iv bs) = bs)"


subsection \<open>Message Authentication Codes\<close>

text \<open>A MAC maps a message of type @{typ 'm} to a tag of type @{typ 't} under a key that
  sender and receiver share. The tag protects the integrity and the authenticity of the
  message \<^citep>\<open>\<open>Section 8.1.4\<close> in Eck18\<close>. Verification recomputes the tag.\<close>

datatype ('b, 'm, 't) mac_mode = MAC_Mode
  (mac_tag: "('b \<Rightarrow> 'b) \<Rightarrow> 'm \<Rightarrow> 't")

definition mac_verify :: "('b, 'm, 't) mac_mode \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'm \<Rightarrow> 't \<Rightarrow> bool" where
  "mac_verify M E m t \<longleftrightarrow> mac_tag M E m = t"

text \<open>A MAC is correct if verification accepts every tag that the MAC computes. This holds for
  every MAC, because tags are deterministic.\<close>

lemma mac_verify_mac_tag: "mac_verify M E m (mac_tag M E m)"
  by (simp add: mac_verify_def)


subsection \<open>Authenticated Encryption\<close>

text \<open>An AEAD mode \<^citep>\<open>Rog02\<close> encrypts a message under a nonce of type @{typ 'n} and
  authenticates it together with associated data. The mode does not encrypt the associated
  data, which is for example a packet header. Messages, associated data and ciphertexts have
  type @{typ 'm}. Decryption returns @{const None} if the ciphertext is not authentic.\<close>

datatype ('b, 'n, 'm) aead_mode = AEAD_Mode
  (aead_encrypt: "('b \<Rightarrow> 'b) \<Rightarrow> 'n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> 'm")
  (aead_decrypt: "('b \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> 'm option")

text \<open>An AEAD mode is correct on a set of inputs if decryption inverts encryption on these
  inputs. The predicate @{text V} on the nonce, the associated data and the message gives the
  set. It captures length restrictions.\<close>

definition aead_correct_on :: "('n \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool) \<Rightarrow> ('b, 'n, 'm) aead_mode \<Rightarrow> bool" where
  "aead_correct_on V M \<longleftrightarrow>
     (\<forall>E D n a m. (\<forall>b. D (E b) = b) \<longrightarrow> V n a m \<longrightarrow>
        aead_decrypt M E D n a (aead_encrypt M E n a m) = Some m)"


subsection \<open>Modes of AES\<close>

text \<open>\<^latex>\<open>\label{sec:aes-modes}\<close>The following functions apply each kind of mode to AES. The
  type of the key admits every length, but only keys of 128, 192 and 256 bits are keys of AES.
  Lemma @{text aes_modes_in_games} in \<^latex>\<open>Section~\ref{sec:aes-inst}\<close> shows that the security
  theorems for AES are statements about these functions.\<close>

definition aes_mode_encrypt :: "('iv, block) block_mode \<Rightarrow> 'k::len word \<Rightarrow> 'iv \<Rightarrow>
    block list \<Rightarrow> block list" where
  "aes_mode_encrypt M key = mode_encrypt M (aes_encrypt key)"

definition aes_mode_decrypt :: "('iv, block) block_mode \<Rightarrow> 'k::len word \<Rightarrow> 'iv \<Rightarrow>
    block list \<Rightarrow> block list" where
  "aes_mode_decrypt M key = mode_decrypt M (aes_encrypt key) (aes_decrypt key)"

definition aes_mac :: "(block, 'm, 't) mac_mode \<Rightarrow> 'k::len word \<Rightarrow> 'm \<Rightarrow> 't" where
  "aes_mac M key = mac_tag M (aes_encrypt key)"

definition aes_aead_encrypt :: "(block, 'n, 'm) aead_mode \<Rightarrow> 'k::len word \<Rightarrow> 'n \<Rightarrow> 'm \<Rightarrow>
    'm \<Rightarrow> 'm" where
  "aes_aead_encrypt M key = aead_encrypt M (aes_encrypt key)"

definition aes_aead_decrypt :: "(block, 'n, 'm) aead_mode \<Rightarrow> 'k::len word \<Rightarrow> 'n \<Rightarrow> 'm \<Rightarrow>
    'm \<Rightarrow> 'm option" where
  "aes_aead_decrypt M key = aead_decrypt M (aes_encrypt key) (aes_decrypt key)"

text \<open>A correct mode is correct for AES, because AES decryption inverts encryption.\<close>

lemma aes_mode_decrypt_encrypt:
  "mode_correct M \<Longrightarrow> aes_mode_decrypt M key iv (aes_mode_encrypt M key iv bs) = bs"
  by (simp add: mode_correct_def aes_mode_encrypt_def aes_mode_decrypt_def)

lemma aes_aead_decrypt_encrypt:
  "aead_correct_on V M \<Longrightarrow> V n a m \<Longrightarrow>
   aes_aead_decrypt M key n a (aes_aead_encrypt M key n a m) = Some m"
  by (simp add: aead_correct_on_def aes_aead_encrypt_def aes_aead_decrypt_def)

end \<comment> \<open>end-theory \<open>AES_Modes\<close>\<close>
