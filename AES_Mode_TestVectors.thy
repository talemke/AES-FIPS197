section \<open>Test Vectors for the Modes\<close>

text \<open>\<^latex>\<open>\label{sec:mode-vectors}\<close>This appendix checks the specifications of the modes of
  operation against the example vectors of NIST:
    \<^item> \<^latex>\<open>\texttt{ECB}\<close>, \<^latex>\<open>\texttt{CBC}\<close> and \<^latex>\<open>\texttt{CTR}\<close> against SP 800-38A
      \<^citep>\<open>\<open>Appendix F\<close> in "SP800-38A"\<close>;
    \<^item> \<^latex>\<open>\texttt{CMAC}\<close> against the examples for SP 800-38B \<^citep>\<open>"SP800-38B"\<close>;
    \<^item> \<^latex>\<open>\texttt{CCM}\<close> against SP 800-38C \<^citep>\<open>\<open>Appendix C\<close> in "SP800-38C"\<close>.

  Each check is by evaluation \<^citep>\<open>HN10\<close>, as in \<^latex>\<open>Appendix~\ref{sec:vectors}\<close>. It uses
  the functions for AES of \<^latex>\<open>Section~\ref{sec:modes}\<close>. Therefore it covers the cipher and
  the mode together.

  The evaluation represents natural numbers and integers by the integers of the target language
  (theory @{text Code_Target_Numeral}). The default representation is a list of bits. With that
  representation, the operations on words and the length fields of \<^latex>\<open>\texttt{CCM}\<close> take too
  much time.

  This document does not specify the modes \<^latex>\<open>\texttt{OFB}\<close> and \<^latex>\<open>\texttt{CFB}\<close> of
  SP 800-38A. Therefore the appendix omits their vectors. \<^latex>\<open>\texttt{CBC-MAC}\<close> has no
  standard vectors. The last subsection checks it against \<^latex>\<open>\texttt{CBC}\<close> instead.

  A block is a 128-bit word with the most significant byte first. The byte strings of
  \<^latex>\<open>\texttt{CMAC}\<close> and \<^latex>\<open>\texttt{CCM}\<close> are lists of bytes.\<close>

theory AES_Mode_TestVectors
  imports AES_Mode_ECB AES_Mode_CTR AES_Mode_CMAC AES_Mode_CCM
    "HOL-Library.Code_Target_Numeral"
begin \<comment> \<open>begin-theory \<open>AES_Mode_TestVectors\<close>\<close>

unbundle bit_operations_syntax


subsection \<open>ECB, CBC and CTR (SP 800-38A, Appendix F)\<close>

text \<open>The next definitions give the inputs of the examples. All examples use the same four
  plaintext blocks. The \<^latex>\<open>\texttt{CBC}\<close> examples use the initialization vector
  @{text sp38a_iv}. The \<^latex>\<open>\texttt{CTR}\<close> examples start from the counter block
  @{text sp38a_counter}. There is one lemma for each mode and each of the three key lengths.\<close>

definition sp38a_key128 :: "128 word" where
  "sp38a_key128 = 0x2B7E151628AED2A6ABF7158809CF4F3C"

definition sp38a_key192 :: "192 word" where
  "sp38a_key192 = 0x8E73B0F7DA0E6452C810F32B809079E562F8EAD2522C6B7B"

definition sp38a_key256 :: "256 word" where
  "sp38a_key256 =
     0x603DEB1015CA71BE2B73AEF0857D77811F352C073B6108D72D9810A30914DFF4"

definition sp38a_plaintext :: "block list" where
  "sp38a_plaintext =
     [0x6BC1BEE22E409F96E93D7E117393172A, 0xAE2D8A571E03AC9C9EB76FAC45AF8E51,
      0x30C81C46A35CE411E5FBC1191A0A52EF, 0xF69F2445DF4F9B17AD2B417BE66C3710]"

definition sp38a_iv :: block where
  "sp38a_iv = 0x000102030405060708090A0B0C0D0E0F"

definition sp38a_counter :: block where
  "sp38a_counter = 0xF0F1F2F3F4F5F6F7F8F9FAFBFCFDFEFF"

text \<open>F.1: \<^latex>\<open>\texttt{ECB}\<close>. The lemma for each key length combines two checks.
  The first check is the encryption of the plaintext (F.1.1, F.1.3, F.1.5). The second check is the
  decryption of the ciphertext (F.1.2, F.1.4, F.1.6).\<close>

lemma sp38a_F1_1_2_ecb_aes128:
  "aes_ecb_encrypt sp38a_key128 sp38a_plaintext =
      [0x3AD77BB40D7A3660A89ECAF32466EF97, 0xF5D3D58503B9699DE785895A96FDBAAF,
       0x43B1CD7F598ECE23881B00E3ED030688, 0x7B0C785E27E8AD3F8223207104725DD4] \<and>
   aes_ecb_decrypt sp38a_key128
      [0x3AD77BB40D7A3660A89ECAF32466EF97, 0xF5D3D58503B9699DE785895A96FDBAAF,
       0x43B1CD7F598ECE23881B00E3ED030688, 0x7B0C785E27E8AD3F8223207104725DD4] =
     sp38a_plaintext"
  by eval

lemma sp38a_F1_3_4_ecb_aes192:
  "aes_ecb_encrypt sp38a_key192 sp38a_plaintext =
      [0xBD334F1D6E45F25FF712A214571FA5CC, 0x974104846D0AD3AD7734ECB3ECEE4EEF,
       0xEF7AFD2270E2E60ADCE0BA2FACE6444E, 0x9A4B41BA738D6C72FB16691603C18E0E] \<and>
   aes_ecb_decrypt sp38a_key192
      [0xBD334F1D6E45F25FF712A214571FA5CC, 0x974104846D0AD3AD7734ECB3ECEE4EEF,
       0xEF7AFD2270E2E60ADCE0BA2FACE6444E, 0x9A4B41BA738D6C72FB16691603C18E0E] =
     sp38a_plaintext"
  by eval

lemma sp38a_F1_5_6_ecb_aes256:
  "aes_ecb_encrypt sp38a_key256 sp38a_plaintext =
      [0xF3EED1BDB5D2A03C064B5A7E3DB181F8, 0x591CCB10D410ED26DC5BA74A31362870,
       0xB6ED21B99CA6F4F9F153E7B1BEAFED1D, 0x23304B7A39F9F3FF067D8D8F9E24ECC7] \<and>
   aes_ecb_decrypt sp38a_key256
      [0xF3EED1BDB5D2A03C064B5A7E3DB181F8, 0x591CCB10D410ED26DC5BA74A31362870,
       0xB6ED21B99CA6F4F9F153E7B1BEAFED1D, 0x23304B7A39F9F3FF067D8D8F9E24ECC7] =
     sp38a_plaintext"
  by eval


text \<open>F.2: \<^latex>\<open>\texttt{CBC}\<close>. The lemma for each key length combines two checks.
  The first check is the encryption of the plaintext (F.2.1, F.2.3, F.2.5). The second check is the
  decryption of the ciphertext (F.2.2, F.2.4, F.2.6).\<close>

lemma sp38a_F2_1_2_cbc_aes128:
  "aes_cbc_encrypt sp38a_key128 sp38a_iv sp38a_plaintext =
      [0x7649ABAC8119B246CEE98E9B12E9197D, 0x5086CB9B507219EE95DB113A917678B2,
       0x73BED6B8E3C1743B7116E69E22229516, 0x3FF1CAA1681FAC09120ECA307586E1A7] \<and>
   aes_cbc_decrypt sp38a_key128 sp38a_iv
      [0x7649ABAC8119B246CEE98E9B12E9197D, 0x5086CB9B507219EE95DB113A917678B2,
       0x73BED6B8E3C1743B7116E69E22229516, 0x3FF1CAA1681FAC09120ECA307586E1A7] =
     sp38a_plaintext"
  by eval

lemma sp38a_F2_3_4_cbc_aes192:
  "aes_cbc_encrypt sp38a_key192 sp38a_iv sp38a_plaintext =
      [0x4F021DB243BC633D7178183A9FA071E8, 0xB4D9ADA9AD7DEDF4E5E738763F69145A,
       0x571B242012FB7AE07FA9BAAC3DF102E0, 0x08B0E27988598881D920A9E64F5615CD] \<and>
   aes_cbc_decrypt sp38a_key192 sp38a_iv
      [0x4F021DB243BC633D7178183A9FA071E8, 0xB4D9ADA9AD7DEDF4E5E738763F69145A,
       0x571B242012FB7AE07FA9BAAC3DF102E0, 0x08B0E27988598881D920A9E64F5615CD] =
     sp38a_plaintext"
  by eval

lemma sp38a_F2_5_6_cbc_aes256:
  "aes_cbc_encrypt sp38a_key256 sp38a_iv sp38a_plaintext =
      [0xF58C4C04D6E5F1BA779EABFB5F7BFBD6, 0x9CFC4E967EDB808D679F777BC6702C7D,
       0x39F23369A9D9BACFA530E26304231461, 0xB2EB05E2C39BE9FCDA6C19078C6A9D1B] \<and>
   aes_cbc_decrypt sp38a_key256 sp38a_iv
      [0xF58C4C04D6E5F1BA779EABFB5F7BFBD6, 0x9CFC4E967EDB808D679F777BC6702C7D,
       0x39F23369A9D9BACFA530E26304231461, 0xB2EB05E2C39BE9FCDA6C19078C6A9D1B] =
     sp38a_plaintext"
  by eval


text \<open>F.5: \<^latex>\<open>\texttt{CTR}\<close>. The lemma for each key length combines two checks.
  The first check is the encryption of the plaintext (F.5.1, F.5.3, F.5.5). The second check is the
  decryption of the ciphertext (F.5.2, F.5.4, F.5.6).\<close>

lemma sp38a_F5_1_2_ctr_aes128:
  "aes_ctr_encrypt sp38a_key128 sp38a_counter sp38a_plaintext =
      [0x874D6191B620E3261BEF6864990DB6CE, 0x9806F66B7970FDFF8617187BB9FFFDFF,
       0x5AE4DF3EDBD5D35E5B4F09020DB03EAB, 0x1E031DDA2FBE03D1792170A0F3009CEE] \<and>
   aes_ctr_decrypt sp38a_key128 sp38a_counter
      [0x874D6191B620E3261BEF6864990DB6CE, 0x9806F66B7970FDFF8617187BB9FFFDFF,
       0x5AE4DF3EDBD5D35E5B4F09020DB03EAB, 0x1E031DDA2FBE03D1792170A0F3009CEE] =
     sp38a_plaintext"
  by eval

lemma sp38a_F5_3_4_ctr_aes192:
  "aes_ctr_encrypt sp38a_key192 sp38a_counter sp38a_plaintext =
      [0x1ABC932417521CA24F2B0459FE7E6E0B, 0x090339EC0AA6FAEFD5CCC2C6F4CE8E94,
       0x1E36B26BD1EBC670D1BD1D665620ABF7, 0x4F78A7F6D29809585A97DAEC58C6B050] \<and>
   aes_ctr_decrypt sp38a_key192 sp38a_counter
      [0x1ABC932417521CA24F2B0459FE7E6E0B, 0x090339EC0AA6FAEFD5CCC2C6F4CE8E94,
       0x1E36B26BD1EBC670D1BD1D665620ABF7, 0x4F78A7F6D29809585A97DAEC58C6B050] =
     sp38a_plaintext"
  by eval

lemma sp38a_F5_5_6_ctr_aes256:
  "aes_ctr_encrypt sp38a_key256 sp38a_counter sp38a_plaintext =
      [0x601EC313775789A5B7A7F504BBF3D228, 0xF443E3CA4D62B59ACA84E990CACAF5C5,
       0x2B0930DAA23DE94CE87017BA2D84988D, 0xDFC9C58DB67AADA613C2DD08457941A6] \<and>
   aes_ctr_decrypt sp38a_key256 sp38a_counter
      [0x601EC313775789A5B7A7F504BBF3D228, 0xF443E3CA4D62B59ACA84E990CACAF5C5,
       0x2B0930DAA23DE94CE87017BA2D84988D, 0xDFC9C58DB67AADA613C2DD08457941A6] =
     sp38a_plaintext"
  by eval


subsection \<open>CMAC (SP 800-38B, Examples)\<close>

text \<open>The 2016 update of SP 800-38B removed the examples of its Appendix D. It refers to the
  examples page of NIST instead. The values below are those of the file @{text "AES_CMAC.pdf"} on
  that page. The keys are the keys of SP 800-38A. The messages are the first 0, 16, 20 and 64 bytes
  of @{const sp38a_plaintext}.

  The first lemma checks the conversion between blocks and bytes on the message of 64 bytes. The
  lemmas for a key then check the subkeys @{text "K\<^sub>1"} and @{text "K\<^sub>2"} of @{const cmac_subkeys}
  and the tags of the four messages. The messages of 0 and 20 bytes end in an incomplete block.
  Therefore they use @{text "K\<^sub>2"} and the padding. The messages of 16 and 64 bytes use
  @{text "K\<^sub>1"}.\<close>

definition sp38b_message :: "nat \<Rightarrow> byte list" where
  "sp38b_message n = take n (concat (map bytes_of_block sp38a_plaintext))"

lemma sp38b_message_blocks: "blocks_of (sp38b_message 64) = sp38a_plaintext"
  by eval

text \<open>Key of 128 bits.\<close>

lemma sp38b_aes128_subkeys:
  "cmac_subkeys (aes_encrypt sp38a_key128) =
     (0xFBEED618357133667C85E08F7236A8DE,
      0xF7DDAC306AE266CCF90BC11EE46D513B)"
  by eval

lemma sp38b_aes128_tags:
  "aes_cmac sp38a_key128 (sp38b_message 0) =
     0xBB1D6929E95937287FA37D129B756746 \<and>
   aes_cmac sp38a_key128 (sp38b_message 16) =
     0x070A16B46B4D4144F79BDD9DD04A287C \<and>
   aes_cmac sp38a_key128 (sp38b_message 20) =
     0x7D85449EA6EA19C823A7BF78837DFADE \<and>
   aes_cmac sp38a_key128 (sp38b_message 64) =
     0x51F0BEBF7E3B9D92FC49741779363CFE"
  by eval


text \<open>Key of 192 bits.\<close>

lemma sp38b_aes192_subkeys:
  "cmac_subkeys (aes_encrypt sp38a_key192) =
     (0x448A5B1C93514B273EE6439DD4DAA296,
      0x8914B63926A2964E7DCC873BA9B5452C)"
  by eval

lemma sp38b_aes192_tags:
  "aes_cmac sp38a_key192 (sp38b_message 0) =
     0xD17DDF46ADAACDE531CAC483DE7A9367 \<and>
   aes_cmac sp38a_key192 (sp38b_message 16) =
     0x9E99A7BF31E710900662F65E617C5184 \<and>
   aes_cmac sp38a_key192 (sp38b_message 20) =
     0x3D75C194ED96070444A9FA7EC740ECF8 \<and>
   aes_cmac sp38a_key192 (sp38b_message 64) =
     0xA1D5DF0EED790F794D77589659F39A11"
  by eval


text \<open>Key of 256 bits.\<close>

lemma sp38b_aes256_subkeys:
  "cmac_subkeys (aes_encrypt sp38a_key256) =
     (0xCAD1ED03299EEDAC2E9A99808621502F,
      0x95A3DA06533DDB585D3533010C42A0D9)"
  by eval

lemma sp38b_aes256_tags:
  "aes_cmac sp38a_key256 (sp38b_message 0) =
     0x028962F61B7BF89EFC6B551F4667D983 \<and>
   aes_cmac sp38a_key256 (sp38b_message 16) =
     0x28A7023F452E8F82BD4BF28D8C37C35C \<and>
   aes_cmac sp38a_key256 (sp38b_message 20) =
     0x156727DC0878944A023C1FE03BAD6D93 \<and>
   aes_cmac sp38a_key256 (sp38b_message 64) =
     0xE1992190549F6ED5696A2C056C315410"
  by eval


subsection \<open>CCM (SP 800-38C, Appendix C)\<close>

text \<open>The four examples use AES-128 under one key. They differ in these lengths:
    \<^item> tags of 4, 6, 8 and 14 bytes;
    \<^item> nonces of 7, 8, 12 and 13 bytes;
    \<^item> associated data of 8, 16, 20 and 65536 bytes;
    \<^item> payloads of 4, 16, 24 and 32 bytes.

  The ciphertext of the standard is the encrypted payload followed by the encrypted tag. The
  function @{const aes_ccm_encrypt} returns the same string. Each example has two checks. The
  encryption gives the ciphertext, and the decryption of the ciphertext gives the payload.\<close>

definition sp38c_key :: "128 word" where
  "sp38c_key = 0x404142434445464748494A4B4C4D4E4F"

text \<open>C.1: @{text "Tlen = 32"}, @{text "Nlen = 56"}, @{text "Alen = 64"} and @{text "Plen = 32"}.\<close>

lemma sp38c_C1:
  "aes_ccm_encrypt 4 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16]
     [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]
     [0x20, 0x21, 0x22, 0x23] =
     [0x71, 0x62, 0x01, 0x5B, 0x4D, 0xAC, 0x25, 0x5D] \<and>
   aes_ccm_decrypt 4 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16]
     [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07]
     [0x71, 0x62, 0x01, 0x5B, 0x4D, 0xAC, 0x25, 0x5D] =
     Some
     [0x20, 0x21, 0x22, 0x23]"
  by eval


text \<open>C.2: @{text "Tlen = 48"}, @{text "Nlen = 64"}, @{text "Alen = 128"} and @{text "Plen = 128"}.\<close>

lemma sp38c_C2:
  "aes_ccm_encrypt 6 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]
     [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
      0x0F]
     [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E,
      0x2F] =
     [0xD2, 0xA1, 0xF0, 0xE0, 0x51, 0xEA, 0x5F, 0x62, 0x08, 0x1A, 0x77, 0x92, 0x07, 0x3D, 0x59,
      0x3D, 0x1F, 0xC6, 0x4F, 0xBF, 0xAC, 0xCD] \<and>
   aes_ccm_decrypt 6 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]
     [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
      0x0F]
     [0xD2, 0xA1, 0xF0, 0xE0, 0x51, 0xEA, 0x5F, 0x62, 0x08, 0x1A, 0x77, 0x92, 0x07, 0x3D, 0x59,
      0x3D, 0x1F, 0xC6, 0x4F, 0xBF, 0xAC, 0xCD] =
     Some
     [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E,
      0x2F]"
  by eval


text \<open>C.3: @{text "Tlen = 64"}, @{text "Nlen = 96"}, @{text "Alen = 160"} and @{text "Plen = 192"}.\<close>

lemma sp38c_C3:
  "aes_ccm_encrypt 8 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B]
     [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
      0x0F, 0x10, 0x11, 0x12, 0x13]
     [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E,
      0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37] =
     [0xE3, 0xB2, 0x01, 0xA9, 0xF5, 0xB7, 0x1A, 0x7A, 0x9B, 0x1C, 0xEA, 0xEC, 0xCD, 0x97, 0xE7,
      0x0B, 0x61, 0x76, 0xAA, 0xD9, 0xA4, 0x42, 0x8A, 0xA5, 0x48, 0x43, 0x92, 0xFB, 0xC1, 0xB0,
      0x99, 0x51] \<and>
   aes_ccm_decrypt 8 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B]
     [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E,
      0x0F, 0x10, 0x11, 0x12, 0x13]
     [0xE3, 0xB2, 0x01, 0xA9, 0xF5, 0xB7, 0x1A, 0x7A, 0x9B, 0x1C, 0xEA, 0xEC, 0xCD, 0x97, 0xE7,
      0x0B, 0x61, 0x76, 0xAA, 0xD9, 0xA4, 0x42, 0x8A, 0xA5, 0x48, 0x43, 0x92, 0xFB, 0xC1, 0xB0,
      0x99, 0x51] =
     Some
     [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E,
      0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37]"
  by eval


text \<open>C.4: @{text "Tlen = 112"}, @{text "Nlen = 104"}, @{text "Alen = 524288"} and
  @{text "Plen = 256"}. The associated data has 65536 bytes. It is the string of the 256 bytes
  @{text "00, 01, \<dots>, ff"}, repeated 256 times. Each direction evaluates
  \<^latex>\<open>\texttt{CBC-MAC}\<close> on more than 4096 blocks. Therefore each direction has its own lemma.\<close>

definition sp38c_ex4_ad :: "byte list" where
  "sp38c_ex4_ad = concat (replicate 256 (map of_nat [0..<256]))"

lemma sp38c_C4_encrypt:
  "aes_ccm_encrypt 14 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B, 0x1C]
     sp38c_ex4_ad
     [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E,
      0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3A, 0x3B, 0x3C, 0x3D,
      0x3E, 0x3F] =
     [0x69, 0x91, 0x5D, 0xAD, 0x1E, 0x84, 0xC6, 0x37, 0x6A, 0x68, 0xC2, 0x96, 0x7E, 0x4D, 0xAB,
      0x61, 0x5A, 0xE0, 0xFD, 0x1F, 0xAE, 0xC4, 0x4C, 0xC4, 0x84, 0x82, 0x85, 0x29, 0x46, 0x3C,
      0xCF, 0x72, 0xB4, 0xAC, 0x6B, 0xEC, 0x93, 0xE8, 0x59, 0x8E, 0x7F, 0x0D, 0xAD, 0xBC, 0xEA,
      0x5B]"
  by eval

lemma sp38c_C4_decrypt:
  "aes_ccm_decrypt 14 sp38c_key
     [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B, 0x1C]
     sp38c_ex4_ad
     [0x69, 0x91, 0x5D, 0xAD, 0x1E, 0x84, 0xC6, 0x37, 0x6A, 0x68, 0xC2, 0x96, 0x7E, 0x4D, 0xAB,
      0x61, 0x5A, 0xE0, 0xFD, 0x1F, 0xAE, 0xC4, 0x4C, 0xC4, 0x84, 0x82, 0x85, 0x29, 0x46, 0x3C,
      0xCF, 0x72, 0xB4, 0xAC, 0x6B, 0xEC, 0x93, 0xE8, 0x59, 0x8E, 0x7F, 0x0D, 0xAD, 0xBC, 0xEA,
      0x5B] =
     Some
     [0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B, 0x2C, 0x2D, 0x2E,
      0x2F, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3A, 0x3B, 0x3C, 0x3D,
      0x3E, 0x3F]"
  by eval


subsection \<open>Consistency of CBC-MAC with CBC\<close>

text \<open>There are no standard vectors for the plain \<^latex>\<open>\texttt{CBC-MAC}\<close>. Its tag is the last
  block of the \<^latex>\<open>\texttt{CBC}\<close> ciphertext for the zero IV (theorem
  @{text cbc_mac_eq_last_cbc_encrypt}). The \<^latex>\<open>\texttt{CBC}\<close> examples of SP 800-38A use the
  IV @{const sp38a_iv}. Encryption adds this IV to the first plaintext block. Therefore the input
  below is @{text "P\<^sub>1 \<oplus> IV, P\<^sub>2, P\<^sub>3, P\<^sub>4"}. Its tag is the last block of the ciphertext of
  Appendix F.2, for each key length.\<close>

definition sp38a_cbc_mac_input :: "block list" where
  "sp38a_cbc_mac_input = (hd sp38a_plaintext XOR sp38a_iv) # tl sp38a_plaintext"

lemma sp38a_F2_1_cbc_mac_aes128:
  "aes_cbc_mac sp38a_key128 sp38a_cbc_mac_input =
     0x3FF1CAA1681FAC09120ECA307586E1A7"
  by eval

lemma sp38a_F2_3_cbc_mac_aes192:
  "aes_cbc_mac sp38a_key192 sp38a_cbc_mac_input =
     0x08B0E27988598881D920A9E64F5615CD"
  by eval

lemma sp38a_F2_5_cbc_mac_aes256:
  "aes_cbc_mac sp38a_key256 sp38a_cbc_mac_input =
     0xB2EB05E2C39BE9FCDA6C19078C6A9D1B"
  by eval

end \<comment> \<open>end-theory \<open>AES_Mode_TestVectors\<close>\<close>
