section \<open>Test Vectors\<close>

text \<open>\<^latex>\<open>\label{sec:vectors}\<close>This appendix checks the specification against the tables and
  the examples of FIPS 197. It takes these items from the edition of 2023 \<^citep>\<open>FIPS197\<close>:
    \<^item> the examples for the arithmetic on bytes (FIPS 197 Sections 4.1 and 4.2);
    \<^item> the S-box of Table 4, the inverse S-box of Table 6 and the example of FIPS 197 Section
      5.1.1;
    \<^item> the key expansions of FIPS 197 Appendix A and the cipher example of FIPS 197 Appendix B.

  It also takes the example vectors of Appendix C of the original edition of 2001
  \<^citep>\<open>"FIPS197-2001"\<close>. The edition of 2023 replaced that appendix by a reference to the
  example values of NIST.

  Each check is by evaluation \<^citep>\<open>HN10\<close>. For the vectors of Appendix C, the round-by-round
  values of the cipher and of the inverse cipher are checked. The trace of the equivalent inverse
  cipher is not checked, because this document does not define that variant.

  The appendix also checks one design criterion of the S-box by evaluation: the S-box has no
  fixed point and no opposite fixed point (\<^latex>\<open>Section~\ref{sec:sbox-fixed}\<close>).
  \<^latex>\<open>Appendix~\ref{sec:mode-vectors}\<close> checks the modes. No theorem outside the two
  appendices trusts the code generator.

  A state is written as the block that holds it, column by column, as in FIPS 197. In the text of
  this appendix, Appendix A.1 or Appendix C.2 is an appendix of FIPS 197. Section A.1 or
  Section A.2 is a part of this document.\<close>

theory AES_TestVectors
  imports AES
begin \<comment> \<open>begin-theory \<open>AES_TestVectors\<close>\<close>

unbundle bit_operations_syntax


subsection \<open>Field Arithmetic and S-Box (FIPS 197, Sections 4 and 5.1.1)\<close>

text \<open>The standard gives three examples for the arithmetic on bytes. They are one sum (FIPS 197
  Section 4.1), the repeated multiplication by @{text x} (Equation 4.6) and one product
  (Equation 4.7).\<close>

lemma fips197_gf_add: "(0x57 :: byte) XOR 0x83 = 0xD4"
  by eval

lemma fips197_xtime:
  "xtime 0x57 = 0xAE" and "xtime 0xAE = 0x47" and "xtime 0x47 = 0x8E" and "xtime 0x8E = 0x07"
  and "xtime 0x07 = 0x0E" and "xtime 0x0E = 0x1C" and "xtime 0x1C = 0x38"
  by eval+

lemma fips197_gf_mul: "gf_mul 0x57 0x13 = 0xFE"
  by eval

text \<open>The S-box is equal to Table 4 of the standard. The inverse S-box is equal to Table 6. Row
  @{text x} of a table holds the values for the bytes @{text "x0"} to @{text "xf"}. The example
  of FIPS 197 Section 5.1.1 is the entry for the byte @{text "53"}.\<close>

lemma fips197_sbox_table:
  "map sub_byte (map of_nat [0..<256]) =
    [0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
     0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
     0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
     0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
     0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
     0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
     0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
     0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
     0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
     0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
     0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
     0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
     0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
     0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
     0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
     0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB,
     0x16]"
  by eval

lemma fips197_inv_sbox_table:
  "map inv_sub_byte (map of_nat [0..<256]) =
    [0x52, 0x09, 0x6A, 0xD5, 0x30, 0x36, 0xA5, 0x38, 0xBF, 0x40, 0xA3, 0x9E, 0x81, 0xF3, 0xD7, 0xFB,
     0x7C, 0xE3, 0x39, 0x82, 0x9B, 0x2F, 0xFF, 0x87, 0x34, 0x8E, 0x43, 0x44, 0xC4, 0xDE, 0xE9, 0xCB,
     0x54, 0x7B, 0x94, 0x32, 0xA6, 0xC2, 0x23, 0x3D, 0xEE, 0x4C, 0x95, 0x0B, 0x42, 0xFA, 0xC3, 0x4E,
     0x08, 0x2E, 0xA1, 0x66, 0x28, 0xD9, 0x24, 0xB2, 0x76, 0x5B, 0xA2, 0x49, 0x6D, 0x8B, 0xD1, 0x25,
     0x72, 0xF8, 0xF6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xD4, 0xA4, 0x5C, 0xCC, 0x5D, 0x65, 0xB6, 0x92,
     0x6C, 0x70, 0x48, 0x50, 0xFD, 0xED, 0xB9, 0xDA, 0x5E, 0x15, 0x46, 0x57, 0xA7, 0x8D, 0x9D, 0x84,
     0x90, 0xD8, 0xAB, 0x00, 0x8C, 0xBC, 0xD3, 0x0A, 0xF7, 0xE4, 0x58, 0x05, 0xB8, 0xB3, 0x45, 0x06,
     0xD0, 0x2C, 0x1E, 0x8F, 0xCA, 0x3F, 0x0F, 0x02, 0xC1, 0xAF, 0xBD, 0x03, 0x01, 0x13, 0x8A, 0x6B,
     0x3A, 0x91, 0x11, 0x41, 0x4F, 0x67, 0xDC, 0xEA, 0x97, 0xF2, 0xCF, 0xCE, 0xF0, 0xB4, 0xE6, 0x73,
     0x96, 0xAC, 0x74, 0x22, 0xE7, 0xAD, 0x35, 0x85, 0xE2, 0xF9, 0x37, 0xE8, 0x1C, 0x75, 0xDF, 0x6E,
     0x47, 0xF1, 0x1A, 0x71, 0x1D, 0x29, 0xC5, 0x89, 0x6F, 0xB7, 0x62, 0x0E, 0xAA, 0x18, 0xBE, 0x1B,
     0xFC, 0x56, 0x3E, 0x4B, 0xC6, 0xD2, 0x79, 0x20, 0x9A, 0xDB, 0xC0, 0xFE, 0x78, 0xCD, 0x5A, 0xF4,
     0x1F, 0xDD, 0xA8, 0x33, 0x88, 0x07, 0xC7, 0x31, 0xB1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xEC, 0x5F,
     0x60, 0x51, 0x7F, 0xA9, 0x19, 0xB5, 0x4A, 0x0D, 0x2D, 0xE5, 0x7A, 0x9F, 0x93, 0xC9, 0x9C, 0xEF,
     0xA0, 0xE0, 0x3B, 0x4D, 0xAE, 0x2A, 0xF5, 0xB0, 0xC8, 0xEB, 0xBB, 0x3C, 0x83, 0x53, 0x99, 0x61,
     0x17, 0x2B, 0x04, 0x7E, 0xBA, 0x77, 0xD6, 0x26, 0xE1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0C,
     0x7D]"
  by eval

lemma fips197_sbox_example: "sub_byte 0x53 = 0xED"
  by eval


subsection \<open>Fixed Points of the S-Box\<close>

text \<open>\<^latex>\<open>\label{sec:sbox-fixed}\<close>A fixed point of the S-box is a byte that the S-box maps to
  itself. An opposite fixed point is a byte that the S-box maps to its bitwise complement. The
  S-box has no fixed point and no opposite fixed point. The constant of its affine map was chosen
  for this purpose \<^citep>\<open>DR02\<close>.

  The property is checked for all 256 bytes by evaluation (lemma @{text byte_facts}), so it
  relies on the code generator \<^citep>\<open>HN10\<close>. It is not derived algebraically. It documents
  this design criterion, and no other proof uses it.\<close>

lemma all_bytes:
  assumes "list_all P (map of_nat [0..<256])"
  shows "P (b :: byte)"
proof -
  have "b = of_nat (unat b)" "unat b < 256"
    using unsigned_less[of b] by simp_all
  then have "b \<in> set (map of_nat [0..<256] :: byte list)"
    unfolding set_map set_upt by (intro image_eqI[of b of_nat "unat b"]) simp_all
  with assms show ?thesis
    by (auto simp: list_all_iff)
qed

lemma byte_facts:
  "list_all (\<lambda>b :: byte. sub_byte b \<noteq> b \<and> sub_byte b \<noteq> NOT b) (map of_nat [0..<256])"
  by eval

lemma sub_byte_no_fixed_point: "sub_byte b \<noteq> b" and "sub_byte b \<noteq> NOT b"
  using all_bytes[OF byte_facts, of b] by simp_all


subsection \<open>Key Expansion (FIPS 197, Appendix A)\<close>


text \<open>FIPS 197 Appendix A.1 expands a 128-bit key.\<close>

definition fips197_A1_key :: "128 word" where
  "fips197_A1_key = 0x2B7E151628AED2A6ABF7158809CF4F3C"

lemma fips197_A1_key_expansion:
  "key_expansion fips197_A1_key =
     [0x2B7E1516, 0x28AED2A6, 0xABF71588, 0x09CF4F3C, 0xA0FAFE17, 0x88542CB1, 0x23A33939,
      0x2A6C7605, 0xF2C295F2, 0x7A96B943, 0x5935807A, 0x7359F67F, 0x3D80477D, 0x4716FE3E,
      0x1E237E44, 0x6D7A883B, 0xEF44A541, 0xA8525B7F, 0xB671253B, 0xDB0BAD00, 0xD4D1C6F8,
      0x7C839D87, 0xCAF2B8BC, 0x11F915BC, 0x6D88A37A, 0x110B3EFD, 0xDBF98641, 0xCA0093FD,
      0x4E54F70E, 0x5F5FC9F3, 0x84A64FB2, 0x4EA6DC4F, 0xEAD27321, 0xB58DBAD2, 0x312BF560,
      0x7F8D292F, 0xAC7766F3, 0x19FADC21, 0x28D12941, 0x575C006E, 0xD014F9A8, 0xC9EE2589,
      0xE13F0CC8, 0xB6630CA6]"
  by eval

text \<open>The next lemma checks the rows with @{text "i mod Nk = 0"}. A row holds @{text i},
  @{text temp}, the results of @{text RotWord} and @{text SubWord}, and @{text Rcon}. It also
  holds the XOR with @{text Rcon}, @{text "w[i - Nk]"} and @{text "w[i]"}.\<close>

lemma fips197_A1_rcon_rows:
  "list_all (\<lambda>(i, t, r, s, c, x, v, w). rot_word t = r \<and> sub_word r = s \<and>
     rcon (i div 4) = c \<and> s XOR c = x \<and> x XOR v = w)
     [(4, 0x09CF4F3C, 0xCF4F3C09, 0x8A84EB01, 0x01000000, 0x8B84EB01, 0x2B7E1516, 0xA0FAFE17),
      (8, 0x2A6C7605, 0x6C76052A, 0x50386BE5, 0x02000000, 0x52386BE5, 0xA0FAFE17, 0xF2C295F2),
      (12, 0x7359F67F, 0x59F67F73, 0xCB42D28F, 0x04000000, 0xCF42D28F, 0xF2C295F2, 0x3D80477D),
      (16, 0x6D7A883B, 0x7A883B6D, 0xDAC4E23C, 0x08000000, 0xD2C4E23C, 0x3D80477D, 0xEF44A541),
      (20, 0xDB0BAD00, 0x0BAD00DB, 0x2B9563B9, 0x10000000, 0x3B9563B9, 0xEF44A541, 0xD4D1C6F8),
      (24, 0x11F915BC, 0xF915BC11, 0x99596582, 0x20000000, 0xB9596582, 0xD4D1C6F8, 0x6D88A37A),
      (28, 0xCA0093FD, 0x0093FDCA, 0x63DC5474, 0x40000000, 0x23DC5474, 0x6D88A37A, 0x4E54F70E),
      (32, 0x4EA6DC4F, 0xA6DC4F4E, 0x2486842F, 0x80000000, 0xA486842F, 0x4E54F70E, 0xEAD27321),
      (36, 0x7F8D292F, 0x8D292F7F, 0x5DA515D2, 0x1B000000, 0x46A515D2, 0xEAD27321, 0xAC7766F3),
      (40, 0x575C006E, 0x5C006E57, 0x4A639F5B, 0x36000000, 0x7C639F5B, 0xAC7766F3, 0xD014F9A8)]"
  by eval

text \<open>The remaining rows hold @{text temp}, @{text "w[i - Nk]"} and @{text "w[i]"}. They
  contain only the XOR of constants. Therefore they test no definition, and this appendix does
  not list them. Lemma @{text fips197_A1_key_expansion} above still compares the words
  @{text "w[i]"} of all rows with @{const key_expansion}.\<close>


text \<open>FIPS 197 Appendix A.2 expands a 192-bit key.\<close>

definition fips197_A2_key :: "192 word" where
  "fips197_A2_key = 0x8E73B0F7DA0E6452C810F32B809079E562F8EAD2522C6B7B"

lemma fips197_A2_key_expansion:
  "key_expansion fips197_A2_key =
     [0x8E73B0F7, 0xDA0E6452, 0xC810F32B, 0x809079E5, 0x62F8EAD2, 0x522C6B7B, 0xFE0C91F7,
      0x2402F5A5, 0xEC12068E, 0x6C827F6B, 0x0E7A95B9, 0x5C56FEC2, 0x4DB7B4BD, 0x69B54118,
      0x85A74796, 0xE92538FD, 0xE75FAD44, 0xBB095386, 0x485AF057, 0x21EFB14F, 0xA448F6D9,
      0x4D6DCE24, 0xAA326360, 0x113B30E6, 0xA25E7ED5, 0x83B1CF9A, 0x27F93943, 0x6A94F767,
      0xC0A69407, 0xD19DA4E1, 0xEC1786EB, 0x6FA64971, 0x485F7032, 0x22CB8755, 0xE26D1352,
      0x33F0B7B3, 0x40BEEB28, 0x2F18A259, 0x6747D26B, 0x458C553E, 0xA7E1466C, 0x9411F1DF,
      0x821F750A, 0xAD07D753, 0xCA400538, 0x8FCC5006, 0x282D166A, 0xBC3CE7B5, 0xE98BA06F,
      0x448C773C, 0x8ECC7204, 0x01002202]"
  by eval

text \<open>The next lemma checks the rows with @{text "i mod Nk = 0"}. The rows have the same form as
  for the 128-bit key.\<close>

lemma fips197_A2_rcon_rows:
  "list_all (\<lambda>(i, t, r, s, c, x, v, w). rot_word t = r \<and> sub_word r = s \<and>
     rcon (i div 6) = c \<and> s XOR c = x \<and> x XOR v = w)
     [(6, 0x522C6B7B, 0x2C6B7B52, 0x717F2100, 0x01000000, 0x707F2100, 0x8E73B0F7, 0xFE0C91F7),
      (12, 0x5C56FEC2, 0x56FEC25C, 0xB1BB254A, 0x02000000, 0xB3BB254A, 0xFE0C91F7, 0x4DB7B4BD),
      (18, 0xBB095386, 0x095386BB, 0x01ED44EA, 0x04000000, 0x05ED44EA, 0x4DB7B4BD, 0x485AF057),
      (24, 0x113B30E6, 0x3B30E611, 0xE2048E82, 0x08000000, 0xEA048E82, 0x485AF057, 0xA25E7ED5),
      (30, 0xD19DA4E1, 0x9DA4E1D1, 0x5E49F83E, 0x10000000, 0x4E49F83E, 0xA25E7ED5, 0xEC1786EB),
      (36, 0x33F0B7B3, 0xF0B7B333, 0x8CA96DC3, 0x20000000, 0xACA96DC3, 0xEC1786EB, 0x40BEEB28),
      (42, 0x9411F1DF, 0x11F1DF94, 0x82A19E22, 0x40000000, 0xC2A19E22, 0x40BEEB28, 0x821F750A),
      (48, 0xBC3CE7B5, 0x3CE7B5BC, 0xEB94D565, 0x80000000, 0x6B94D565, 0x821F750A, 0xE98BA06F)]"
  by eval

text \<open>The remaining rows contain only the XOR of constants, as for the 128-bit key.\<close>


text \<open>FIPS 197 Appendix A.3 expands a 256-bit key.\<close>

definition fips197_A3_key :: "256 word" where
  "fips197_A3_key = 0x603DEB1015CA71BE2B73AEF0857D77811F352C073B6108D72D9810A30914DFF4"

lemma fips197_A3_key_expansion:
  "key_expansion fips197_A3_key =
     [0x603DEB10, 0x15CA71BE, 0x2B73AEF0, 0x857D7781, 0x1F352C07, 0x3B6108D7, 0x2D9810A3,
      0x0914DFF4, 0x9BA35411, 0x8E6925AF, 0xA51A8B5F, 0x2067FCDE, 0xA8B09C1A, 0x93D194CD,
      0xBE49846E, 0xB75D5B9A, 0xD59AECB8, 0x5BF3C917, 0xFEE94248, 0xDE8EBE96, 0xB5A9328A,
      0x2678A647, 0x98312229, 0x2F6C79B3, 0x812C81AD, 0xDADF48BA, 0x24360AF2, 0xFAB8B464,
      0x98C5BFC9, 0xBEBD198E, 0x268C3BA7, 0x09E04214, 0x68007BAC, 0xB2DF3316, 0x96E939E4,
      0x6C518D80, 0xC814E204, 0x76A9FB8A, 0x5025C02D, 0x59C58239, 0xDE136967, 0x6CCC5A71,
      0xFA256395, 0x9674EE15, 0x5886CA5D, 0x2E2F31D7, 0x7E0AF1FA, 0x27CF73C3, 0x749C47AB,
      0x18501DDA, 0xE2757E4F, 0x7401905A, 0xCAFAAAE3, 0xE4D59B34, 0x9ADF6ACE, 0xBD10190D,
      0xFE4890D1, 0xE6188D0B, 0x046DF344, 0x706C631E]"
  by eval

text \<open>The next lemma checks the rows with @{text "i mod Nk = 0"}. The rows have the same form as
  for the 128-bit key.\<close>

lemma fips197_A3_rcon_rows:
  "list_all (\<lambda>(i, t, r, s, c, x, v, w). rot_word t = r \<and> sub_word r = s \<and>
     rcon (i div 8) = c \<and> s XOR c = x \<and> x XOR v = w)
     [(8, 0x0914DFF4, 0x14DFF409, 0xFA9EBF01, 0x01000000, 0xFB9EBF01, 0x603DEB10, 0x9BA35411),
      (16, 0xB75D5B9A, 0x5D5B9AB7, 0x4C39B8A9, 0x02000000, 0x4E39B8A9, 0x9BA35411, 0xD59AECB8),
      (24, 0x2F6C79B3, 0x6C79B32F, 0x50B66D15, 0x04000000, 0x54B66D15, 0xD59AECB8, 0x812C81AD),
      (32, 0x09E04214, 0xE0421409, 0xE12CFA01, 0x08000000, 0xE92CFA01, 0x812C81AD, 0x68007BAC),
      (40, 0x59C58239, 0xC5823959, 0xA61312CB, 0x10000000, 0xB61312CB, 0x68007BAC, 0xDE136967),
      (48, 0x27CF73C3, 0xCF73C327, 0x8A8F2ECC, 0x20000000, 0xAA8F2ECC, 0xDE136967, 0x749C47AB),
      (56, 0xBD10190D, 0x10190DBD, 0xCAD4D77A, 0x40000000, 0x8AD4D77A, 0x749C47AB, 0xFE4890D1)]"
  by eval

text \<open>The rows with @{text "i mod Nk = 4"} hold @{text temp}, the result of @{text SubWord},
  @{text "w[i - Nk]"} and @{text "w[i]"}.\<close>

lemma fips197_A3_subword_rows:
  "list_all (\<lambda>(t, s, v, w). sub_word t = s \<and> s XOR v = w)
     [(0x2067FCDE, 0xB785B01D, 0x1F352C07, 0xA8B09C1A),
      (0xDE8EBE96, 0x1D19AE90, 0xA8B09C1A, 0xB5A9328A),
      (0xFAB8B464, 0x2D6C8D43, 0xB5A9328A, 0x98C5BFC9),
      (0x6C518D80, 0x50D15DCD, 0x98C5BFC9, 0xC814E204),
      (0x9674EE15, 0x90922859, 0xC814E204, 0x5886CA5D),
      (0x7401905A, 0x927C60BE, 0x5886CA5D, 0xCAFAAAE3)]"
  by eval

text \<open>The remaining rows contain only the XOR of constants, as for the 128-bit key.\<close>


subsection \<open>Cipher Example (FIPS 197, Appendix B)\<close>


text \<open>FIPS 197 Appendix B encrypts one block with AES-128 under the key of FIPS 197 Appendix A.1.
  The
  lemmas follow the example round by round. Each row of the lemma on the rounds holds these
  items:
    \<^item> the round number;
    \<^item> the state at the start of the round;
    \<^item> the state after @{text SubBytes}, after @{text ShiftRows} and after @{text MixColumns};
    \<^item> the round key;
    \<^item> the state at the start of the next round.\<close>

definition fips197_B_input :: block where
  "fips197_B_input = 0x3243F6A8885A308D313198A2E0370734"

definition fips197_B_output :: block where
  "fips197_B_output = 0x3925841D02DC09FBDC118597196A0B32"

lemma fips197_B_initial:
  "let inp = 0x3243F6A8885A308D313198A2E0370734;
       k = 0x2B7E151628AED2A6ABF7158809CF4F3C;
       st = 0x193DE3BEA0F4E22B9AC68D2AE9F84808
   in block_of (round_key (key_expansion fips197_A1_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_B_rounds:
  "list_all (\<lambda>(j, st, sb, sr, mc, k, nx).
     block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
     block_of (mix_columns (state_of sr)) = mc \<and>
     block_of (round_key (key_expansion fips197_A1_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of mc)) = nx)
     [(1, 0x193DE3BEA0F4E22B9AC68D2AE9F84808, 0xD42711AEE0BF98F1B8B45DE51E415230,
          0xD4BF5D30E0B452AEB84111F11E2798E5, 0x046681E5E0CB199A48F8D37A2806264C,
          0xA0FAFE1788542CB123A339392A6C7605, 0xA49C7FF2689F352B6B5BEA43026A5049),
      (2, 0xA49C7FF2689F352B6B5BEA43026A5049, 0x49DED28945DB96F17F39871A7702533B,
          0x49DB873B453953897F02D2F177DE961A, 0x584DCAF11B4B5AACDBE7CAA81B6BB0E5,
          0xF2C295F27A96B9435935807A7359F67F, 0xAA8F5F0361DDE3EF82D24AD26832469A),
      (3, 0xAA8F5F0361DDE3EF82D24AD26832469A, 0xAC73CF7BEFC111DF13B5D6B545235AB8,
          0xACC1D6B8EFB55A7B1323CFDF457311B5, 0x75EC0993200B633353C0CF7CBB25D0DC,
          0x3D80477D4716FE3E1E237E446D7A883B, 0x486C4EEE671D9D0D4DE3B138D65F58E7),
      (4, 0x486C4EEE671D9D0D4DE3B138D65F58E7, 0x52502F2885A45ED7E311C807F6CF6A94,
          0x52A4C89485116A28E3CF2FD7F6505E07, 0x0FD6DAA9603138BF6FC0106B5EB31301,
          0xEF44A541A8525B7FB671253BDB0BAD00, 0xE0927FE8C86363C0D9B1355085B8BE01),
      (5, 0xE0927FE8C86363C0D9B1355085B8BE01, 0xE14FD29BE8FBFBBA35C89653976CAE7C,
          0xE1FB967CE8C8AE9B356CD2BA974FFB53, 0x25D1A9ADBD11D168B63A338E4C4CC0B0,
          0xD4D1C6F87C839D87CAF2B8BC11F915BC, 0xF1006F55C1924CEF7CC88B325DB5D50C),
      (6, 0xF1006F55C1924CEF7CC88B325DB5D50C, 0xA163A8FC784F29DF10E83D234CD503FE,
          0xA14F3DFE78E803FC10D5A8DF4C632923, 0x4B868D6D2C4A8980339DF4E837D218D8,
          0x6D88A37A110B3EFDDBF98641CA0093FD, 0x260E2E173D41B77DE86472A9FDD28B25),
      (7, 0x260E2E173D41B77DE86472A9FDD28B25, 0xF7AB31F02783A9FF9B4340D354B53D3F,
          0xF783403F27433DF09BB531FF54ABA9D3, 0x1415B5BF461615EC274656D7342AD843,
          0x4E54F70E5F5FC9F384A64FB24EA6DC4F, 0x5A4142B11949DC1FA3E019657A8C040C),
      (8, 0x5A4142B11949DC1FA3E019657A8C040C, 0xBE832CC8D43B86C00AE1D44DDA64F2FE,
          0xBE3BD4FED4E1F2C80A642CC0DA83864D, 0x00512FD1B1C889FF54766DCDFA1B99EA,
          0xEAD27321B58DBAD2312BF5607F8D292F, 0xEA835CF00445332D655D98AD8596B0C5),
      (9, 0xEA835CF00445332D655D98AD8596B0C5, 0x87EC4A8CF26EC3D84D4C46959790E7A6,
          0x876E46A6F24CE78C4D904AD897ECC395, 0x473794ED40D4E4A5A3703AA64C9F42BC,
          0xAC7766F319FADC2128D12941575C006E, 0xEB40F21E592E38848BA113E71BC342D2)]"
  by eval

lemma fips197_B_final_round:
  "let st = 0xEB40F21E592E38848BA113E71BC342D2;
       sb = 0xE9098972CB31075F3D327D94AF2E2CB5;
       sr = 0xE9317DB5CB322C723D2E895FAF090794;
       k = 0xD014F9A8C9EE2589E13F0CC8B6630CA6;
       out = 0x3925841D02DC09FBDC118597196A0B32
   in block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
      block_of (round_key (key_expansion fips197_A1_key) 10) = k \<and>
      block_of (add_round_key (state_of k) (state_of sr)) = out"
  by eval

lemma fips197_B: "aes_encrypt fips197_A1_key fips197_B_input = fips197_B_output"
  by eval

lemma fips197_B_decrypt: "aes_decrypt fips197_A1_key fips197_B_output = fips197_B_input"
  by eval


subsection \<open>Example Vectors (FIPS 197, 2001 Edition, Appendix C)\<close>


text \<open>FIPS 197 Appendix C.1 is for AES-128 (@{text "Nk = 4"}, @{text "Nr = 10"}).\<close>

definition fips197_C1_key :: "128 word" where
  "fips197_C1_key = 0x000102030405060708090A0B0C0D0E0F"

definition fips197_C1_plaintext :: block where
  "fips197_C1_plaintext = 0x00112233445566778899AABBCCDDEEFF"

definition fips197_C1_ciphertext :: block where
  "fips197_C1_ciphertext = 0x69C4E0D86A7B0430D8CDB78070B4C55A"

lemma fips197_C1_encrypt: "aes_encrypt fips197_C1_key fips197_C1_plaintext = fips197_C1_ciphertext"
  by eval

lemma fips197_C1_decrypt: "aes_decrypt fips197_C1_key fips197_C1_ciphertext = fips197_C1_plaintext"
  by eval

text \<open>The next lemmas check the cipher round by round. The rows have the same form as in the
  cipher example above.\<close>

lemma fips197_C1_cipher_initial:
  "let inp = 0x00112233445566778899AABBCCDDEEFF;
       k = 0x000102030405060708090A0B0C0D0E0F;
       st = 0x00102030405060708090A0B0C0D0E0F0
   in block_of (round_key (key_expansion fips197_C1_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_C1_cipher_rounds:
  "list_all (\<lambda>(j, st, sb, sr, mc, k, nx).
     block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
     block_of (mix_columns (state_of sr)) = mc \<and>
     block_of (round_key (key_expansion fips197_C1_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of mc)) = nx)
     [(1, 0x00102030405060708090A0B0C0D0E0F0, 0x63CAB7040953D051CD60E0E7BA70E18C,
          0x6353E08C0960E104CD70B751BACAD0E7, 0x5F72641557F5BC92F7BE3B291DB9F91A,
          0xD6AA74FDD2AF72FADAA678F1D6AB76FE, 0x89D810E8855ACE682D1843D8CB128FE4),
      (2, 0x89D810E8855ACE682D1843D8CB128FE4, 0xA761CA9B97BE8B45D8AD1A611FC97369,
          0xA7BE1A6997AD739BD8C9CA451F618B61, 0xFF87968431D86A51645151FA773AD009,
          0xB692CF0B643DBDF1BE9BC5006830B3FE, 0x4915598F55E5D7A0DACA94FA1F0A63F7),
      (3, 0x4915598F55E5D7A0DACA94FA1F0A63F7, 0x3B59CB73FCD90EE05774222DC067FB68,
          0x3BD92268FC74FB735767CBE0C0590E2D, 0x4C9C1E66F771F0762C3F868E534DF256,
          0xB6FF744ED2C2C9BF6C590CBF0469BF41, 0xFA636A2825B339C940668A3157244D17),
      (4, 0xFA636A2825B339C940668A3157244D17, 0x2DFB02343F6D12DD09337EC75B36E3F0,
          0x2D6D7EF03F33E334093602DD5BFB12C7, 0x6385B79FFC538DF997BE478E7547D691,
          0x47F7F7BC95353E03F96C32BCFD058DFD, 0x247240236966B3FA6ED2753288425B6C),
      (5, 0x247240236966B3FA6ED2753288425B6C, 0x36400926F9336D2D9FB59D23C42C3950,
          0x36339D50F9B539269F2C092DC4406D23, 0xF4BCD45432E554D075F1D6C51DD03B3C,
          0x3CAAA3E8A99F9DEB50F3AF57ADF622AA, 0xC81677BC9B7AC93B25027992B0261996),
      (6, 0xC81677BC9B7AC93B25027992B0261996, 0xE847F56514DADDE23F77B64FE7F7D490,
          0xE8DAB6901477D4653FF7F5E2E747DD4F, 0x9816EE7400F87F556B2C049C8E5AD036,
          0x5E390F7DF7A69296A7553DC10AA31F6B, 0xC62FE109F75EEDC3CC79395D84F9CF5D),
      (7, 0xC62FE109F75EEDC3CC79395D84F9CF5D, 0xB415F8016858552E4BB6124C5F998A4C,
          0xB458124C68B68A014B99F82E5F15554C, 0xC57E1C159A9BD286F05F4BE098C63439,
          0x14F9701AE35FE28C440ADF4D4EA9C026, 0xD1876C0F79C4300AB45594ADD66FF41F),
      (8, 0xD1876C0F79C4300AB45594ADD66FF41F, 0x3E175076B61C04678DFC2295F6A8BFC0,
          0x3E1C22C0B6FCBF768DA85067F6170495, 0xBAA03DE7A1F9B56ED5512CBA5F414D23,
          0x47438735A41C65B9E016BAF4AEBF7AD2, 0xFDE3BAD205E5D0D73547964EF1FE37F1),
      (9, 0xFDE3BAD205E5D0D73547964EF1FE37F1, 0x5411F4B56BD9700E96A0902FA1BB9AA1,
          0x54D990A16BA09AB596BBF40EA111702F, 0xE9F74EEC023020F61BF2CCF2353C21C7,
          0x549932D1F08557681093ED9CBE2C974E, 0xBD6E7C3DF2B5779E0B61216E8B10B689)]"
  by eval

lemma fips197_C1_cipher_final_round:
  "let st = 0xBD6E7C3DF2B5779E0B61216E8B10B689;
       sb = 0x7A9F102789D5F50B2BEFFD9F3DCA4EA7;
       sr = 0x7AD5FDA789EF4E272BCA100B3D9FF59F;
       k = 0x13111D7FE3944A17F307A78B4D2B30C5;
       out = 0x69C4E0D86A7B0430D8CDB78070B4C55A
   in block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
      block_of (round_key (key_expansion fips197_C1_key) 10) = k \<and>
      block_of (add_round_key (state_of k) (state_of sr)) = out"
  by eval

text \<open>The next lemmas check the inverse cipher round by round. Round @{text i} of the inverse
  cipher uses round key @{text "Nr - i"}. Each row holds the number of that key and the state at
  the start of the round. It also holds the state after @{text InvShiftRows} and after
  @{text InvSubBytes}, the round key and the state after @{text AddRoundKey}. The last item is
  the state at the start of the next round.\<close>

lemma fips197_C1_inverse_initial:
  "let inp = 0x69C4E0D86A7B0430D8CDB78070B4C55A;
       k = 0x13111D7FE3944A17F307A78B4D2B30C5;
       st = 0x7AD5FDA789EF4E272BCA100B3D9FF59F
   in block_of (round_key (key_expansion fips197_C1_key) 10) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_C1_inverse_rounds:
  "list_all (\<lambda>(j, st, sr, sb, k, ak, nx).
     block_of (inv_shift_rows (state_of st)) = sr \<and>
     block_of (inv_sub_bytes (state_of sr)) = sb \<and>
     block_of (round_key (key_expansion fips197_C1_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of sb)) = ak \<and>
     block_of (inv_mix_columns (state_of ak)) = nx)
     [(9, 0x7AD5FDA789EF4E272BCA100B3D9FF59F, 0x7A9F102789D5F50B2BEFFD9F3DCA4EA7,
          0xBD6E7C3DF2B5779E0B61216E8B10B689, 0x549932D1F08557681093ED9CBE2C974E,
          0xE9F74EEC023020F61BF2CCF2353C21C7, 0x54D990A16BA09AB596BBF40EA111702F),
      (8, 0x54D990A16BA09AB596BBF40EA111702F, 0x5411F4B56BD9700E96A0902FA1BB9AA1,
          0xFDE3BAD205E5D0D73547964EF1FE37F1, 0x47438735A41C65B9E016BAF4AEBF7AD2,
          0xBAA03DE7A1F9B56ED5512CBA5F414D23, 0x3E1C22C0B6FCBF768DA85067F6170495),
      (7, 0x3E1C22C0B6FCBF768DA85067F6170495, 0x3E175076B61C04678DFC2295F6A8BFC0,
          0xD1876C0F79C4300AB45594ADD66FF41F, 0x14F9701AE35FE28C440ADF4D4EA9C026,
          0xC57E1C159A9BD286F05F4BE098C63439, 0xB458124C68B68A014B99F82E5F15554C),
      (6, 0xB458124C68B68A014B99F82E5F15554C, 0xB415F8016858552E4BB6124C5F998A4C,
          0xC62FE109F75EEDC3CC79395D84F9CF5D, 0x5E390F7DF7A69296A7553DC10AA31F6B,
          0x9816EE7400F87F556B2C049C8E5AD036, 0xE8DAB6901477D4653FF7F5E2E747DD4F),
      (5, 0xE8DAB6901477D4653FF7F5E2E747DD4F, 0xE847F56514DADDE23F77B64FE7F7D490,
          0xC81677BC9B7AC93B25027992B0261996, 0x3CAAA3E8A99F9DEB50F3AF57ADF622AA,
          0xF4BCD45432E554D075F1D6C51DD03B3C, 0x36339D50F9B539269F2C092DC4406D23),
      (4, 0x36339D50F9B539269F2C092DC4406D23, 0x36400926F9336D2D9FB59D23C42C3950,
          0x247240236966B3FA6ED2753288425B6C, 0x47F7F7BC95353E03F96C32BCFD058DFD,
          0x6385B79FFC538DF997BE478E7547D691, 0x2D6D7EF03F33E334093602DD5BFB12C7),
      (3, 0x2D6D7EF03F33E334093602DD5BFB12C7, 0x2DFB02343F6D12DD09337EC75B36E3F0,
          0xFA636A2825B339C940668A3157244D17, 0xB6FF744ED2C2C9BF6C590CBF0469BF41,
          0x4C9C1E66F771F0762C3F868E534DF256, 0x3BD92268FC74FB735767CBE0C0590E2D),
      (2, 0x3BD92268FC74FB735767CBE0C0590E2D, 0x3B59CB73FCD90EE05774222DC067FB68,
          0x4915598F55E5D7A0DACA94FA1F0A63F7, 0xB692CF0B643DBDF1BE9BC5006830B3FE,
          0xFF87968431D86A51645151FA773AD009, 0xA7BE1A6997AD739BD8C9CA451F618B61),
      (1, 0xA7BE1A6997AD739BD8C9CA451F618B61, 0xA761CA9B97BE8B45D8AD1A611FC97369,
          0x89D810E8855ACE682D1843D8CB128FE4, 0xD6AA74FDD2AF72FADAA678F1D6AB76FE,
          0x5F72641557F5BC92F7BE3B291DB9F91A, 0x6353E08C0960E104CD70B751BACAD0E7)]"
  by eval

lemma fips197_C1_inverse_final_round:
  "let st = 0x6353E08C0960E104CD70B751BACAD0E7;
       sr = 0x63CAB7040953D051CD60E0E7BA70E18C;
       sb = 0x00102030405060708090A0B0C0D0E0F0;
       k = 0x000102030405060708090A0B0C0D0E0F;
       out = 0x00112233445566778899AABBCCDDEEFF
   in block_of (inv_shift_rows (state_of st)) = sr \<and>
      block_of (inv_sub_bytes (state_of sr)) = sb \<and>
      block_of (round_key (key_expansion fips197_C1_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of sb)) = out"
  by eval


text \<open>FIPS 197 Appendix C.2 is for AES-192 (@{text "Nk = 6"}, @{text "Nr = 12"}).\<close>

definition fips197_C2_key :: "192 word" where
  "fips197_C2_key = 0x000102030405060708090A0B0C0D0E0F1011121314151617"

definition fips197_C2_plaintext :: block where
  "fips197_C2_plaintext = 0x00112233445566778899AABBCCDDEEFF"

definition fips197_C2_ciphertext :: block where
  "fips197_C2_ciphertext = 0xDDA97CA4864CDFE06EAF70A0EC0D7191"

lemma fips197_C2_encrypt: "aes_encrypt fips197_C2_key fips197_C2_plaintext = fips197_C2_ciphertext"
  by eval

lemma fips197_C2_decrypt: "aes_decrypt fips197_C2_key fips197_C2_ciphertext = fips197_C2_plaintext"
  by eval

text \<open>The next lemmas check the cipher round by round. The rows have the same form as in the
  cipher example above.\<close>

lemma fips197_C2_cipher_initial:
  "let inp = 0x00112233445566778899AABBCCDDEEFF;
       k = 0x000102030405060708090A0B0C0D0E0F;
       st = 0x00102030405060708090A0B0C0D0E0F0
   in block_of (round_key (key_expansion fips197_C2_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_C2_cipher_rounds:
  "list_all (\<lambda>(j, st, sb, sr, mc, k, nx).
     block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
     block_of (mix_columns (state_of sr)) = mc \<and>
     block_of (round_key (key_expansion fips197_C2_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of mc)) = nx)
     [(1, 0x00102030405060708090A0B0C0D0E0F0, 0x63CAB7040953D051CD60E0E7BA70E18C,
          0x6353E08C0960E104CD70B751BACAD0E7, 0x5F72641557F5BC92F7BE3B291DB9F91A,
          0x10111213141516175846F2F95C43F4FE, 0x4F63760643E0AA85AFF8C9D041FA0DE4),
      (2, 0x4F63760643E0AA85AFF8C9D041FA0DE4, 0x84FB386F1AE1AC977941DD70832DD769,
          0x84E1DD691A41D76F792D389783FBAC70, 0x9F487F794F955F662AFC86ABD7F1AB29,
          0x544AFEF55847F0FA4856E2E95C43F4FE, 0xCB02818C17D2AF9C62AA64428BB25FD7),
      (3, 0xCB02818C17D2AF9C62AA64428BB25FD7, 0x1F770C64F0B579DEAAAC432C3D37CF0E,
          0x1FB5430EF0ACCF64AA370CDE3D77792C, 0xB7A53ECBBF9D75A0C40EFC79B674CC11,
          0x40F949B31CBABD4D48F043B810B7B342, 0xF75C7778A327C8ED8CFEBFC1A6C37F53),
      (4, 0xF75C7778A327C8ED8CFEBFC1A6C37F53, 0x684AF5BC0ACCE85564BB0878242ED2ED,
          0x68CC08ED0ABBD2BC642EF555244AE878, 0x7A1E98BDACB6D1141A6944DD06EB2D3E,
          0x58E151AB04A2A5557EFFB5416245080C, 0x22FFC916A81474416496F19C64AE2532),
      (5, 0x22FFC916A81474416496F19C64AE2532, 0x9316DD47C2FA92834390A1DE43E43F23,
          0x93FAA123C2903F4743E4DD83431692DE, 0xAAA755B34CFFE57CEF6F98E1F01C13E6,
          0x2AB54BB43A02F8F662E3A95D66410C08, 0x80121E0776FD1D8A8D8C31BC965D1FEE),
      (6, 0x80121E0776FD1D8A8D8C31BC965D1FEE, 0xCDC972C53854A47E5D64C765904CC028,
          0xCD54C7283864C0C55D4C727E90C9A465, 0x921F748FD96E937D622D7725BA8BA50C,
          0xF501857297448D7EBDF1C6CA87F33E3C, 0x671EF1FD4E2A1E03DFDCB1EF3D789B30),
      (7, 0x671EF1FD4E2A1E03DFDCB1EF3D789B30, 0x8572A1542FE5727B9E86C8DF27BC1404,
          0x85E5C8042F8614549EBCA17B277272DF, 0xE913E7B18F507D4B227EF652758ACBCC,
          0xE510976183519B6934157C9EA351F1E0, 0x0C0370D00C01E622166B8ACCD6DB3A2C),
      (8, 0x0C0370D00C01E622166B8ACCD6DB3A2C, 0xFE7B5170FE7C8E93477F7E4BF6B98071,
          0xFE7C7E71FE7F807047B95193F67B8E4B, 0x6CF5EDF996EB0A069C4EF21CBFC25762,
          0x1EA0372A995309167C439E77FF12051E, 0x7255DAD30FB80310E00D6C6B40D0527C),
      (9, 0x7255DAD30FB80310E00D6C6B40D0527C, 0x40FC5766766C7BCAE1D7507F09700010,
          0x406C501076D70066E17057CA09FC7B7F, 0x7478BCDCE8A50B81D4327A9009188262,
          0xDD7E0E887E2FFF68608FC842F9DCC154, 0xA906B254968AF4E9B4BDB2D2F0C44336),
      (10, 0xA906B254968AF4E9B4BDB2D2F0C44336, 0xD36F3720907EBF1E8D7A37B58C1C1A05,
           0xD37E3705907A1A208D1C371E8C6FBFB5, 0x0D73CC2D8F6ABE8B0CF2DD9BB83D422E,
           0x859F5F237A8D5A3DC0C02952BEEFD63A, 0x88EC930EF5E7E4B6CC32F4C906D29414),
      (11, 0x88EC930EF5E7E4B6CC32F4C906D29414, 0xC4CEDCABE694694E4B23BFDD6FB522FA,
           0xC494BFFAE62322AB4BB5DC4E6FCE69DD, 0x71D720933B6D677DC00B8F28238E0FB7,
           0xDE601E7827BCDF2CA223800FD8AEDA32, 0xAFB73EEB1CD1B85162280F27FB20D585)]"
  by eval

lemma fips197_C2_cipher_final_round:
  "let st = 0xAFB73EEB1CD1B85162280F27FB20D585;
       sb = 0x79A9B2E99C3E6CD1AA3476CC0FB70397;
       sr = 0x793E76979C3403E9AAB7B2D10FA96CCC;
       k = 0xA4970A331A78DC09C418C271E3A41D5D;
       out = 0xDDA97CA4864CDFE06EAF70A0EC0D7191
   in block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
      block_of (round_key (key_expansion fips197_C2_key) 12) = k \<and>
      block_of (add_round_key (state_of k) (state_of sr)) = out"
  by eval

text \<open>The next lemmas check the inverse cipher round by round. The rows have the same form as
  for AES-128.\<close>

lemma fips197_C2_inverse_initial:
  "let inp = 0xDDA97CA4864CDFE06EAF70A0EC0D7191;
       k = 0xA4970A331A78DC09C418C271E3A41D5D;
       st = 0x793E76979C3403E9AAB7B2D10FA96CCC
   in block_of (round_key (key_expansion fips197_C2_key) 12) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_C2_inverse_rounds:
  "list_all (\<lambda>(j, st, sr, sb, k, ak, nx).
     block_of (inv_shift_rows (state_of st)) = sr \<and>
     block_of (inv_sub_bytes (state_of sr)) = sb \<and>
     block_of (round_key (key_expansion fips197_C2_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of sb)) = ak \<and>
     block_of (inv_mix_columns (state_of ak)) = nx)
     [(11, 0x793E76979C3403E9AAB7B2D10FA96CCC, 0x79A9B2E99C3E6CD1AA3476CC0FB70397,
           0xAFB73EEB1CD1B85162280F27FB20D585, 0xDE601E7827BCDF2CA223800FD8AEDA32,
           0x71D720933B6D677DC00B8F28238E0FB7, 0xC494BFFAE62322AB4BB5DC4E6FCE69DD),
      (10, 0xC494BFFAE62322AB4BB5DC4E6FCE69DD, 0xC4CEDCABE694694E4B23BFDD6FB522FA,
           0x88EC930EF5E7E4B6CC32F4C906D29414, 0x859F5F237A8D5A3DC0C02952BEEFD63A,
           0x0D73CC2D8F6ABE8B0CF2DD9BB83D422E, 0xD37E3705907A1A208D1C371E8C6FBFB5),
      (9, 0xD37E3705907A1A208D1C371E8C6FBFB5, 0xD36F3720907EBF1E8D7A37B58C1C1A05,
          0xA906B254968AF4E9B4BDB2D2F0C44336, 0xDD7E0E887E2FFF68608FC842F9DCC154,
          0x7478BCDCE8A50B81D4327A9009188262, 0x406C501076D70066E17057CA09FC7B7F),
      (8, 0x406C501076D70066E17057CA09FC7B7F, 0x40FC5766766C7BCAE1D7507F09700010,
          0x7255DAD30FB80310E00D6C6B40D0527C, 0x1EA0372A995309167C439E77FF12051E,
          0x6CF5EDF996EB0A069C4EF21CBFC25762, 0xFE7C7E71FE7F807047B95193F67B8E4B),
      (7, 0xFE7C7E71FE7F807047B95193F67B8E4B, 0xFE7B5170FE7C8E93477F7E4BF6B98071,
          0x0C0370D00C01E622166B8ACCD6DB3A2C, 0xE510976183519B6934157C9EA351F1E0,
          0xE913E7B18F507D4B227EF652758ACBCC, 0x85E5C8042F8614549EBCA17B277272DF),
      (6, 0x85E5C8042F8614549EBCA17B277272DF, 0x8572A1542FE5727B9E86C8DF27BC1404,
          0x671EF1FD4E2A1E03DFDCB1EF3D789B30, 0xF501857297448D7EBDF1C6CA87F33E3C,
          0x921F748FD96E937D622D7725BA8BA50C, 0xCD54C7283864C0C55D4C727E90C9A465),
      (5, 0xCD54C7283864C0C55D4C727E90C9A465, 0xCDC972C53854A47E5D64C765904CC028,
          0x80121E0776FD1D8A8D8C31BC965D1FEE, 0x2AB54BB43A02F8F662E3A95D66410C08,
          0xAAA755B34CFFE57CEF6F98E1F01C13E6, 0x93FAA123C2903F4743E4DD83431692DE),
      (4, 0x93FAA123C2903F4743E4DD83431692DE, 0x9316DD47C2FA92834390A1DE43E43F23,
          0x22FFC916A81474416496F19C64AE2532, 0x58E151AB04A2A5557EFFB5416245080C,
          0x7A1E98BDACB6D1141A6944DD06EB2D3E, 0x68CC08ED0ABBD2BC642EF555244AE878),
      (3, 0x68CC08ED0ABBD2BC642EF555244AE878, 0x684AF5BC0ACCE85564BB0878242ED2ED,
          0xF75C7778A327C8ED8CFEBFC1A6C37F53, 0x40F949B31CBABD4D48F043B810B7B342,
          0xB7A53ECBBF9D75A0C40EFC79B674CC11, 0x1FB5430EF0ACCF64AA370CDE3D77792C),
      (2, 0x1FB5430EF0ACCF64AA370CDE3D77792C, 0x1F770C64F0B579DEAAAC432C3D37CF0E,
          0xCB02818C17D2AF9C62AA64428BB25FD7, 0x544AFEF55847F0FA4856E2E95C43F4FE,
          0x9F487F794F955F662AFC86ABD7F1AB29, 0x84E1DD691A41D76F792D389783FBAC70),
      (1, 0x84E1DD691A41D76F792D389783FBAC70, 0x84FB386F1AE1AC977941DD70832DD769,
          0x4F63760643E0AA85AFF8C9D041FA0DE4, 0x10111213141516175846F2F95C43F4FE,
          0x5F72641557F5BC92F7BE3B291DB9F91A, 0x6353E08C0960E104CD70B751BACAD0E7)]"
  by eval

lemma fips197_C2_inverse_final_round:
  "let st = 0x6353E08C0960E104CD70B751BACAD0E7;
       sr = 0x63CAB7040953D051CD60E0E7BA70E18C;
       sb = 0x00102030405060708090A0B0C0D0E0F0;
       k = 0x000102030405060708090A0B0C0D0E0F;
       out = 0x00112233445566778899AABBCCDDEEFF
   in block_of (inv_shift_rows (state_of st)) = sr \<and>
      block_of (inv_sub_bytes (state_of sr)) = sb \<and>
      block_of (round_key (key_expansion fips197_C2_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of sb)) = out"
  by eval


text \<open>FIPS 197 Appendix C.3 is for AES-256 (@{text "Nk = 8"}, @{text "Nr = 14"}).\<close>

definition fips197_C3_key :: "256 word" where
  "fips197_C3_key = 0x000102030405060708090A0B0C0D0E0F101112131415161718191A1B1C1D1E1F"

definition fips197_C3_plaintext :: block where
  "fips197_C3_plaintext = 0x00112233445566778899AABBCCDDEEFF"

definition fips197_C3_ciphertext :: block where
  "fips197_C3_ciphertext = 0x8EA2B7CA516745BFEAFC49904B496089"

lemma fips197_C3_encrypt: "aes_encrypt fips197_C3_key fips197_C3_plaintext = fips197_C3_ciphertext"
  by eval

lemma fips197_C3_decrypt: "aes_decrypt fips197_C3_key fips197_C3_ciphertext = fips197_C3_plaintext"
  by eval

text \<open>The next lemmas check the cipher round by round. The rows have the same form as in the
  cipher example above.\<close>

lemma fips197_C3_cipher_initial:
  "let inp = 0x00112233445566778899AABBCCDDEEFF;
       k = 0x000102030405060708090A0B0C0D0E0F;
       st = 0x00102030405060708090A0B0C0D0E0F0
   in block_of (round_key (key_expansion fips197_C3_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_C3_cipher_rounds:
  "list_all (\<lambda>(j, st, sb, sr, mc, k, nx).
     block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
     block_of (mix_columns (state_of sr)) = mc \<and>
     block_of (round_key (key_expansion fips197_C3_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of mc)) = nx)
     [(1, 0x00102030405060708090A0B0C0D0E0F0, 0x63CAB7040953D051CD60E0E7BA70E18C,
          0x6353E08C0960E104CD70B751BACAD0E7, 0x5F72641557F5BC92F7BE3B291DB9F91A,
          0x101112131415161718191A1B1C1D1E1F, 0x4F63760643E0AA85EFA7213201A4E705),
      (2, 0x4F63760643E0AA85EFA7213201A4E705, 0x84FB386F1AE1AC97DF5CFD237C49946B,
          0x84E1FD6B1A5C946FDF4938977CFBAC23, 0xBD2A395D2B6AC438D192443E615DA195,
          0xA573C29FA176C498A97FCE93A572C09C, 0x1859FBC28A1C00A078ED8AADC42F6109),
      (3, 0x1859FBC28A1C00A078ED8AADC42F6109, 0xADCB0F257E9C63E0BC557E951C15EF01,
          0xAD9C7E017E55EF25BC150FE01CCB6395, 0x810DCE0CC9DB8172B3678C1E88A1B5BD,
          0x1651A8CD0244BEDA1A5DA4C10640BADE, 0x975C66C1CB9F3FA8A93A28DF8EE10F63),
      (4, 0x975C66C1CB9F3FA8A93A28DF8EE10F63, 0x884A33781FDB75C2D380349E19F876FB,
          0x88DB34FB1F807678D3F833C2194A759E, 0xB2822D81ABE6FB275FAF103A078C0033,
          0xAE87DFF00FF11B68A68ED5FB03FC1567, 0x1C05F271A417E04FF921C5C104701554),
      (5, 0x1C05F271A417E04FF921C5C104701554, 0x9C6B89A349F0E18499FDA678F2515920,
          0x9CF0A62049FD59A399518984F26BE178, 0xAEB65BA974E0F822D73F567BDB64C877,
          0x6DE1F1486FA54F9275F8EB5373B8518D, 0xC357AAE11B45B7B0A2C7BD28A8DC99FA),
      (6, 0xC357AAE11B45B7B0A2C7BD28A8DC99FA, 0x2E5BACF8AF6EA9E73AC67A34C286EE2D,
          0x2E6E7A2DAFC6EEF83A86ACE7C25BA934, 0xB951C33C02E9BD29AE25CDB1EFA08CC7,
          0xC656827FC9A799176F294CEC6CD5598B, 0x7F074143CB4E243EC10C815D8375D54C),
      (7, 0x7F074143CB4E243EC10C815D8375D54C, 0xD2C5831A1F2F36B278FE0C4CEC9D0329,
          0xD22F0C291FFE031A789D83B2ECC5364C, 0xEBB19E1C3EE7C9E87D7535E9ED6B9144,
          0x3DE23A75524775E727BF9EB45407CF39, 0xD653A4696CA0BC0F5ACAAB5DB96C5E7D),
      (8, 0xD653A4696CA0BC0F5ACAAB5DB96C5E7D, 0xF6ED49F950E06576BE74624C565058FF,
          0xF6E062FF507458F9BE50497656ED654C, 0x5174C8669DA98435A8B3E62CA974A5EA,
          0x0BDC905FC27B0948AD5245A4C1871C2F, 0x5AA858395FD28D7D05E1A38868F3B9C5),
      (9, 0x5AA858395FD28D7D05E1A38868F3B9C5, 0xBEC26A12CFB55DFF6BF80AC4450D56A6,
          0xBEB50AA6CFF856126B0D6AFF45C25DC4, 0x0F77EE31D2CCADC05430A83F4EF96AC3,
          0x45F5A66017B2D387300D4D33640A820A, 0x4A824851C57E7E47643DE50C2AF3E8C9),
      (10, 0x4A824851C57E7E47643DE50C2AF3E8C9, 0xD61352D1A6F3F3A04327D9FEE50D9BDD,
           0xD6F3D9DDA6279BD1430D52A0E513F3FE, 0xBD86F0EA748FC4F4630F11C1E9331233,
           0x7CCFF71CBEB4FE5413E6BBF0D261A7DF, 0xC14907F6CA3B3AA070E9AA313B52B5EC),
      (11, 0xC14907F6CA3B3AA070E9AA313B52B5EC, 0x783BC54274E280E0511EACC7E200D5CE,
           0x78E2ACCE741ED5425100C5E0E23B80C7, 0xAF8690415D6E1DD387E5FBEDD5C89013,
           0xF01AFAFEE7A82979D7A5644AB3AFE640, 0x5F9C6ABFBAC634AA50409FA766677653),
      (12, 0x5F9C6ABFBAC634AA50409FA766677653, 0xCFDE0208F4B418AC5309DB5C338538ED,
           0xCFB4DBEDF4093808538502AC33DE185C, 0x7427FAE4D8A695269CE83D315BE0392B,
           0x2541FE719BF500258813BBD55A721C0A, 0x516604954353950314FB86E401922521),
      (13, 0x516604954353950314FB86E401922521, 0xD133F22A1AED2A7BFA0F44697C4F3FFD,
           0xD1ED44FD1A0F3F2AFA4FF27B7C332A69, 0x2C21A820306F154AB712C75EEE0DA04F,
           0x4E5A6699A9F24FE07E572BAACDF8CDEA, 0x627BCEB9999D5AAAC945ECF423F56DA5)]"
  by eval

lemma fips197_C3_cipher_final_round:
  "let st = 0x627BCEB9999D5AAAC945ECF423F56DA5;
       sb = 0xAA218B56EE5EBEACDD6ECEBF26E63C06;
       sr = 0xAA5ECE06EE6E3C56DDE68BAC2621BEBF;
       k = 0x24FC79CCBF0979E9371AC23C6D68DE36;
       out = 0x8EA2B7CA516745BFEAFC49904B496089
   in block_of (sub_bytes (state_of st)) = sb \<and> block_of (shift_rows (state_of sb)) = sr \<and>
      block_of (round_key (key_expansion fips197_C3_key) 14) = k \<and>
      block_of (add_round_key (state_of k) (state_of sr)) = out"
  by eval

text \<open>The next lemmas check the inverse cipher round by round. The rows have the same form as
  for AES-128.\<close>

lemma fips197_C3_inverse_initial:
  "let inp = 0x8EA2B7CA516745BFEAFC49904B496089;
       k = 0x24FC79CCBF0979E9371AC23C6D68DE36;
       st = 0xAA5ECE06EE6E3C56DDE68BAC2621BEBF
   in block_of (round_key (key_expansion fips197_C3_key) 14) = k \<and>
      block_of (add_round_key (state_of k) (state_of inp)) = st"
  by eval

lemma fips197_C3_inverse_rounds:
  "list_all (\<lambda>(j, st, sr, sb, k, ak, nx).
     block_of (inv_shift_rows (state_of st)) = sr \<and>
     block_of (inv_sub_bytes (state_of sr)) = sb \<and>
     block_of (round_key (key_expansion fips197_C3_key) j) = k \<and>
     block_of (add_round_key (state_of k) (state_of sb)) = ak \<and>
     block_of (inv_mix_columns (state_of ak)) = nx)
     [(13, 0xAA5ECE06EE6E3C56DDE68BAC2621BEBF, 0xAA218B56EE5EBEACDD6ECEBF26E63C06,
           0x627BCEB9999D5AAAC945ECF423F56DA5, 0x4E5A6699A9F24FE07E572BAACDF8CDEA,
           0x2C21A820306F154AB712C75EEE0DA04F, 0xD1ED44FD1A0F3F2AFA4FF27B7C332A69),
      (12, 0xD1ED44FD1A0F3F2AFA4FF27B7C332A69, 0xD133F22A1AED2A7BFA0F44697C4F3FFD,
           0x516604954353950314FB86E401922521, 0x2541FE719BF500258813BBD55A721C0A,
           0x7427FAE4D8A695269CE83D315BE0392B, 0xCFB4DBEDF4093808538502AC33DE185C),
      (11, 0xCFB4DBEDF4093808538502AC33DE185C, 0xCFDE0208F4B418AC5309DB5C338538ED,
           0x5F9C6ABFBAC634AA50409FA766677653, 0xF01AFAFEE7A82979D7A5644AB3AFE640,
           0xAF8690415D6E1DD387E5FBEDD5C89013, 0x78E2ACCE741ED5425100C5E0E23B80C7),
      (10, 0x78E2ACCE741ED5425100C5E0E23B80C7, 0x783BC54274E280E0511EACC7E200D5CE,
           0xC14907F6CA3B3AA070E9AA313B52B5EC, 0x7CCFF71CBEB4FE5413E6BBF0D261A7DF,
           0xBD86F0EA748FC4F4630F11C1E9331233, 0xD6F3D9DDA6279BD1430D52A0E513F3FE),
      (9, 0xD6F3D9DDA6279BD1430D52A0E513F3FE, 0xD61352D1A6F3F3A04327D9FEE50D9BDD,
          0x4A824851C57E7E47643DE50C2AF3E8C9, 0x45F5A66017B2D387300D4D33640A820A,
          0x0F77EE31D2CCADC05430A83F4EF96AC3, 0xBEB50AA6CFF856126B0D6AFF45C25DC4),
      (8, 0xBEB50AA6CFF856126B0D6AFF45C25DC4, 0xBEC26A12CFB55DFF6BF80AC4450D56A6,
          0x5AA858395FD28D7D05E1A38868F3B9C5, 0x0BDC905FC27B0948AD5245A4C1871C2F,
          0x5174C8669DA98435A8B3E62CA974A5EA, 0xF6E062FF507458F9BE50497656ED654C),
      (7, 0xF6E062FF507458F9BE50497656ED654C, 0xF6ED49F950E06576BE74624C565058FF,
          0xD653A4696CA0BC0F5ACAAB5DB96C5E7D, 0x3DE23A75524775E727BF9EB45407CF39,
          0xEBB19E1C3EE7C9E87D7535E9ED6B9144, 0xD22F0C291FFE031A789D83B2ECC5364C),
      (6, 0xD22F0C291FFE031A789D83B2ECC5364C, 0xD2C5831A1F2F36B278FE0C4CEC9D0329,
          0x7F074143CB4E243EC10C815D8375D54C, 0xC656827FC9A799176F294CEC6CD5598B,
          0xB951C33C02E9BD29AE25CDB1EFA08CC7, 0x2E6E7A2DAFC6EEF83A86ACE7C25BA934),
      (5, 0x2E6E7A2DAFC6EEF83A86ACE7C25BA934, 0x2E5BACF8AF6EA9E73AC67A34C286EE2D,
          0xC357AAE11B45B7B0A2C7BD28A8DC99FA, 0x6DE1F1486FA54F9275F8EB5373B8518D,
          0xAEB65BA974E0F822D73F567BDB64C877, 0x9CF0A62049FD59A399518984F26BE178),
      (4, 0x9CF0A62049FD59A399518984F26BE178, 0x9C6B89A349F0E18499FDA678F2515920,
          0x1C05F271A417E04FF921C5C104701554, 0xAE87DFF00FF11B68A68ED5FB03FC1567,
          0xB2822D81ABE6FB275FAF103A078C0033, 0x88DB34FB1F807678D3F833C2194A759E),
      (3, 0x88DB34FB1F807678D3F833C2194A759E, 0x884A33781FDB75C2D380349E19F876FB,
          0x975C66C1CB9F3FA8A93A28DF8EE10F63, 0x1651A8CD0244BEDA1A5DA4C10640BADE,
          0x810DCE0CC9DB8172B3678C1E88A1B5BD, 0xAD9C7E017E55EF25BC150FE01CCB6395),
      (2, 0xAD9C7E017E55EF25BC150FE01CCB6395, 0xADCB0F257E9C63E0BC557E951C15EF01,
          0x1859FBC28A1C00A078ED8AADC42F6109, 0xA573C29FA176C498A97FCE93A572C09C,
          0xBD2A395D2B6AC438D192443E615DA195, 0x84E1FD6B1A5C946FDF4938977CFBAC23),
      (1, 0x84E1FD6B1A5C946FDF4938977CFBAC23, 0x84FB386F1AE1AC97DF5CFD237C49946B,
          0x4F63760643E0AA85EFA7213201A4E705, 0x101112131415161718191A1B1C1D1E1F,
          0x5F72641557F5BC92F7BE3B291DB9F91A, 0x6353E08C0960E104CD70B751BACAD0E7)]"
  by eval

lemma fips197_C3_inverse_final_round:
  "let st = 0x6353E08C0960E104CD70B751BACAD0E7;
       sr = 0x63CAB7040953D051CD60E0E7BA70E18C;
       sb = 0x00102030405060708090A0B0C0D0E0F0;
       k = 0x000102030405060708090A0B0C0D0E0F;
       out = 0x00112233445566778899AABBCCDDEEFF
   in block_of (inv_shift_rows (state_of st)) = sr \<and>
      block_of (inv_sub_bytes (state_of sr)) = sb \<and>
      block_of (round_key (key_expansion fips197_C3_key) 0) = k \<and>
      block_of (add_round_key (state_of k) (state_of sb)) = out"
  by eval


end \<comment> \<open>end-theory \<open>AES_TestVectors\<close>\<close>
