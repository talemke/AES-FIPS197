section \<open>AES Block Cipher\<close>

text \<open>\<^latex>\<open>\label{sec:aes}\<close>AES \<^citep>\<open>FIPS197\<close> is the block cipher Rijndael of
  \<^citet>\<open>DR02\<close>, restricted to blocks of 128 bits. \<^citet>\<open>\<open>Section 7.5.5\<close> in Eck18\<close> gives
  a textbook account. It encrypts a 128-bit block under a key of @{text "Nk = 4, 6, 8"}
  32-bit words (128, 192 or 256 bits) in @{text "Nr = 10, 12, 14"} rounds.

    \<^item> The block is held in the \<^emph>\<open>state\<close>, a 4\<open>\<times>\<close>4 array of bytes
      @{text "s\<^sub>r\<^sub>,\<^sub>c"}. Input byte @{text "in[r + 4c]"} becomes @{text "s\<^sub>r\<^sub>,\<^sub>c"}.
      The output is read back in the same order.
    \<^item> Key expansion turns the key into @{text "Nr + 1"} round keys of 128 bits each.
    \<^item> The cipher applies @{text AddRoundKey} with the first round key, then @{text "Nr - 1"}
      rounds of @{text SubBytes}, @{text ShiftRows}, @{text MixColumns} and @{text AddRoundKey},
      and a final round without @{text MixColumns}.

  Here the state is a function from row and column, both of type @{text index}, to bytes.
  An index is a 2-bit word. There are exactly four indices, and row and column arithmetic is
  modulo 4. Every state, column and round key therefore has the right size by its type.\<close>

theory AES
  imports "HOL-Library.Word"
begin \<comment> \<open>begin-theory \<open>AES\<close>\<close>

unbundle bit_operations_syntax

text \<open>
  References of the form FIPS 197 Section 5.1 point to the sections of the standard in its
  edition of 2023 \<^citep>\<open>FIPS197\<close>.\<close>

type_synonym byte = "8 word"
type_synonym index = "2 word"
type_synonym state = "index \<Rightarrow> index \<Rightarrow> byte"   \<comment> \<open>row \<open>\<Rightarrow>\<close> column \<open>\<Rightarrow>\<close> byte\<close>

subsection \<open>Field Arithmetic\<close>

text \<open>Bytes are elements of @{text "GF(2\<^sup>8)"} modulo @{text "x\<^sup>8 + x\<^sup>4 + x\<^sup>3 + x + 1"}
  (FIPS 197 Section 4). Addition is XOR, and @{text xtime} multiplies by @{text x}.\<close>

definition xtime :: "byte \<Rightarrow> byte" where
  "xtime b = push_bit 1 b XOR (if bit b 7 then 0x1B else 0)"

definition gf_mul :: "byte \<Rightarrow> byte \<Rightarrow> byte" where
  "gf_mul a b = foldr (XOR) [(xtime ^^ i) b. i \<leftarrow> [0..<8], bit a i] 0"

text \<open>For @{text "b \<noteq> 0"}, the multiplicative inverse is @{text "b\<^sup>2\<^sup>5\<^sup>4"} (FIPS 197 Section 4.4).
  The definition maps @{text 0} to itself, as Equation 5.2 of the standard requires.\<close>

definition gf_inv :: "byte \<Rightarrow> byte" where
  "gf_inv b = (gf_mul b ^^ 254) 1"


subsection \<open>SubBytes\<close>

text \<open>The S-box (FIPS 197 Section 5.1.1) is the inverse in @{text "GF(2\<^sup>8)"}, followed by the
  affine map @{text "b'\<^sub>i = b\<^sub>i \<oplus> b\<^sub>i\<^sub>+\<^sub>4 \<oplus> b\<^sub>i\<^sub>+\<^sub>5 \<oplus> b\<^sub>i\<^sub>+\<^sub>6 \<oplus> b\<^sub>i\<^sub>+\<^sub>7 \<oplus> c\<^sub>i"}
  (indices modulo 8) with @{text "c = 0x63"}. Bit @{text i} of @{text "word_rotr k b"} is
  @{text "b\<^sub>i\<^sub>+\<^sub>k"}. Therefore the linear part is a sum of rotations. With the constant
  @{text c}, the S-box has no fixed point and no opposite fixed point. That is, it maps no byte to
  itself and no byte to its bitwise complement. \<^latex>\<open>Section~\ref{sec:sbox-fixed}\<close> checks both
  properties by evaluation.\<close>

definition sbox_linear :: "byte \<Rightarrow> byte" where
  "sbox_linear b = b XOR word_rotr 4 b XOR word_rotr 5 b XOR word_rotr 6 b XOR word_rotr 7 b"

definition sub_byte :: "byte \<Rightarrow> byte" where
  "sub_byte b = sbox_linear (gf_inv b) XOR 0x63"

definition sub_bytes :: "state \<Rightarrow> state" where
  "sub_bytes s r c = sub_byte (s r c)"

text \<open>The standard defines the inverse S-box as the inverse table of the S-box (FIPS 197 Section
  5.3.2). Here it is the inverse of the affine map, followed by the inverse in @{text "GF(2\<^sup>8)"}.
  The inverse of the affine map is
  @{text "b\<^sub>i = b'\<^sub>i\<^sub>+\<^sub>2 \<oplus> b'\<^sub>i\<^sub>+\<^sub>5 \<oplus> b'\<^sub>i\<^sub>+\<^sub>7 \<oplus> d\<^sub>i"} with @{text "d = 0x05"}.
  \<^latex>\<open>Section~\ref{sec:aes-props}\<close> proves that this function is the inverse function of the
  S-box (lemmas @{text inv_sub_byte_sub_byte} and @{text sub_byte_inv_sub_byte}).\<close>

definition inv_sbox_linear :: "byte \<Rightarrow> byte" where
  "inv_sbox_linear b = word_rotr 2 b XOR word_rotr 5 b XOR word_rotr 7 b"

definition inv_sub_byte :: "byte \<Rightarrow> byte" where
  "inv_sub_byte b = gf_inv (inv_sbox_linear b XOR 0x05)"

definition inv_sub_bytes :: "state \<Rightarrow> state" where
  "inv_sub_bytes s r c = inv_sub_byte (s r c)"


subsection \<open>ShiftRows\<close>

text \<open>Row @{text r} is rotated left by @{text r} positions (FIPS 197 Section 5.1.2).\<close>

definition shift_rows :: "state \<Rightarrow> state" where
  "shift_rows s r c = s r (c + r)"

definition inv_shift_rows :: "state \<Rightarrow> state" where
  "inv_shift_rows s r c = s r (c - r)"


subsection \<open>MixColumns\<close>

text \<open>Each column is multiplied by the circulant matrix with first row
  @{text "[02, 03, 01, 01]"} (FIPS 197 Section 5.1.3).\<close>

definition mix_columns :: "state \<Rightarrow> state" where
  "mix_columns s r c =
     gf_mul 0x02 (s r c) XOR gf_mul 0x03 (s (r + 1) c) XOR s (r + 2) c XOR s (r + 3) c"

text \<open>The inverse matrix has first row @{text "[0e, 0b, 0d, 09]"} (FIPS 197 Section 5.3.3).\<close>

definition inv_mix_columns :: "state \<Rightarrow> state" where
  "inv_mix_columns s r c =
     gf_mul 0x0E (s r c) XOR gf_mul 0x0B (s (r + 1) c) XOR
     gf_mul 0x0D (s (r + 2) c) XOR gf_mul 0x09 (s (r + 3) c)"


subsection \<open>AddRoundKey\<close>

text \<open>A round key is laid out like the state: column @{text c} is key schedule word
  @{text "w[4 \<cdot> round + c]"} (FIPS 197 Section 5.1.4).\<close>

definition add_round_key :: "state \<Rightarrow> state \<Rightarrow> state" where
  "add_round_key k s r c = s r c XOR k r c"


subsection \<open>Blocks and Words\<close>

text \<open>Blocks, keys and key schedule words are bit vectors. Their bytes are numbered from the
  most significant one, as in the FIPS 197 input array.\<close>

type_synonym block = "128 word"

definition byte_at :: "'a::len word \<Rightarrow> nat \<Rightarrow> byte" where
  "byte_at w i = ucast (drop_bit (LENGTH('a) - 8 * Suc i) w)"

definition of_bytes :: "byte list \<Rightarrow> 'a::len word" where
  "of_bytes = foldl (\<lambda>w b. push_bit 8 w OR ucast b) 0"

definition state_of :: "block \<Rightarrow> state" where
  "state_of b r c = byte_at b (unat r + 4 * unat c)"

definition block_of :: "state \<Rightarrow> block" where
  "block_of s = of_bytes [s (of_nat (i mod 4)) (of_nat (i div 4)). i \<leftarrow> [0..<16]]"


subsection \<open>Key Expansion\<close>

text \<open>Key expansion (FIPS 197 Section 5.2) turns a key of @{text "Nk = LENGTH('k) div 32"} words
  into @{text "4 (Nr + 1)"} words with @{text "Nr = Nk + 6"}. For the keys of the standard, the
  length @{text "LENGTH('k)"} is 128, 192 or 256. The definition follows Algorithm 2 of the
  standard.

    \<^item> @{text RotWord} rotates the four bytes of a word left by one position. Byte 0 is the most
      significant byte. Therefore @{text rot_word} rotates the word left by 8 bits.
    \<^item> @{text SubWord} applies the S-box to each byte of a word.
    \<^item> The round constant @{text "rcon j"} has the byte @{text "x\<^sup>j\<^sup>-\<^sup>1"} in its first position.
      It is used only for @{text "j \<ge> 1"}.
    \<^item> The list @{text ws} holds the words @{text "w[0]"} to @{text "w[i - 1]"}, where @{text i} is
      its length. One step of the iteration appends the word @{text "w[i] = w[i - Nk] \<oplus> t'"}. The
      word @{text t'} is computed from @{text "t = w[i - 1]"}.
    \<^item> Among the keys of the standard, the condition @{text "6 < nk \<and> i mod nk = 4"} can hold only
      for a 256-bit key. It selects the additional @{text SubWord} of AES-256.\<close>

definition sub_word :: "32 word \<Rightarrow> 32 word" where
  "sub_word w = of_bytes (map (sub_byte \<circ> byte_at w) [0..<4])"

definition rot_word :: "32 word \<Rightarrow> 32 word" where
  "rot_word w = word_rotl 8 w"

definition rcon :: "nat \<Rightarrow> 32 word" where
  "rcon j = push_bit 24 (ucast ((xtime ^^ (j - 1)) 1))"

definition rounds :: "'k::len itself \<Rightarrow> nat" where
  "rounds _ = LENGTH('k) div 32 + 6"

definition key_expansion :: "'k::len word \<Rightarrow> 32 word list" where
  "key_expansion key =
     (let nk = LENGTH('k) div 32;
          next = (\<lambda>ws. let i = length ws; t = last ws;
                            t' = (if i mod nk = 0 then sub_word (rot_word t) XOR rcon (i div nk)
                                  else if 6 < nk \<and> i mod nk = 4 then sub_word t
                                  else t)
                        in ws @ [ws ! (i - nk) XOR t'])
      in (next ^^ (4 * (rounds TYPE('k) + 1) - nk))
           (map (\<lambda>i. ucast (drop_bit (32 * (nk - Suc i)) key)) [0..<nk]))"

text \<open>Round key @{text j}: column @{text c} is word @{text "w[4j + c]"}.\<close>

definition round_key :: "32 word list \<Rightarrow> nat \<Rightarrow> state" where
  "round_key ws j r c = byte_at (ws ! (4 * j + unat c)) (unat r)"


subsection \<open>Cipher\<close>

text \<open>The definitions below give one round, the final round without @{text MixColumns}, and the
  encryption of a single block (FIPS 197 Section 5.1). They use no padding and no mode of operation.

  The definitions store the state as a block after the first @{text AddRoundKey} and after every
  round. A state is a function. Without this step, each round evaluates the previous state
  again for every byte that it reads (four per byte in @{text MixColumns}). The cost then
  grows exponentially in the number of rounds.

  The definitions are polymorphic in the length of the key. FIPS 197 specifies only the instances
  with keys of 128, 192 and 256 bits. The theorems of \<^latex>\<open>Section~\ref{sec:aes-props}\<close> hold
  for every key length, because their proofs do not depend on the round keys.

  For other key lengths, the definitions give a function that is not AES. If the length is not a
  multiple of 32, then key expansion uses only the @{text "32 \<cdot> Nk"} least significant bits of
  the key. If the length is less than 32, then @{text "Nk = 0"}. Key expansion then ignores the
  key and uses unspecified values (@{text "last []"} and elements of the empty list). The
  abbreviations below fix the three key lengths of the standard.\<close>

definition aes_round :: "state \<Rightarrow> state \<Rightarrow> state" where
  "aes_round k s = add_round_key k (mix_columns (shift_rows (sub_bytes s)))"

definition aes_final_round :: "state \<Rightarrow> state \<Rightarrow> state" where
  "aes_final_round k s = add_round_key k (shift_rows (sub_bytes s))"

definition aes_encrypt :: "'k::len word \<Rightarrow> block \<Rightarrow> block" where
  "aes_encrypt key b =
     (let k = round_key (key_expansion key); nr = rounds TYPE('k);
          step = (\<lambda>f b. block_of (f (state_of b)))
      in step (aes_final_round (k nr))
           (fold (\<lambda>j. step (aes_round (k j))) [1..<nr] (step (add_round_key (k 0)) b)))"

text \<open>Decryption (FIPS 197 Section 5.3) applies the inverse transformations in reverse order,
  with the round keys from last to first.\<close>

definition aes_inv_round :: "state \<Rightarrow> state \<Rightarrow> state" where
  "aes_inv_round k s = inv_mix_columns (add_round_key k (inv_sub_bytes (inv_shift_rows s)))"

definition aes_inv_final_round :: "state \<Rightarrow> state \<Rightarrow> state" where
  "aes_inv_final_round k s = add_round_key k (inv_sub_bytes (inv_shift_rows s))"

definition aes_decrypt :: "'k::len word \<Rightarrow> block \<Rightarrow> block" where
  "aes_decrypt key b =
     (let k = round_key (key_expansion key); nr = rounds TYPE('k);
          step = (\<lambda>f b. block_of (f (state_of b)))
      in step (aes_inv_final_round (k 0))
           (fold (\<lambda>j. step (aes_inv_round (k j))) (rev [1..<nr]) (step (add_round_key (k nr)) b)))"

text \<open>The following abbreviations name the three instances of FIPS 197. Each abbreviation fixes
  the type of the key. Isabelle accepts them as input and does not use them in its output.\<close>

abbreviation (input) aes128_encrypt :: "128 word \<Rightarrow> block \<Rightarrow> block" where
  "aes128_encrypt \<equiv> aes_encrypt"

abbreviation (input) aes192_encrypt :: "192 word \<Rightarrow> block \<Rightarrow> block" where
  "aes192_encrypt \<equiv> aes_encrypt"

abbreviation (input) aes256_encrypt :: "256 word \<Rightarrow> block \<Rightarrow> block" where
  "aes256_encrypt \<equiv> aes_encrypt"

abbreviation (input) aes128_decrypt :: "128 word \<Rightarrow> block \<Rightarrow> block" where
  "aes128_decrypt \<equiv> aes_decrypt"

abbreviation (input) aes192_decrypt :: "192 word \<Rightarrow> block \<Rightarrow> block" where
  "aes192_decrypt \<equiv> aes_decrypt"

abbreviation (input) aes256_decrypt :: "256 word \<Rightarrow> block \<Rightarrow> block" where
  "aes256_decrypt \<equiv> aes_decrypt"


section \<open>Properties of the Cipher\<close>

text \<open>\<^latex>\<open>\label{sec:aes-props}\<close>This section proves that every transformation of the cipher
  is undone by the corresponding transformation of the inverse cipher. It also proves that
  decryption inverts encryption for every key of each length (theorem
  @{text aes_decrypt_encrypt}).
  Therefore encryption under a fixed key is a permutation of the blocks (theorem
  @{text bij_aes_encrypt}). The modes of operation and the security proofs rely on these two
  facts and on no other proved property of AES.\<close>

subsection \<open>Inverse Transformations\<close>

lemma inv_shift_rows_shift_rows [simp]: "inv_shift_rows (shift_rows s) = s"
  by (simp add: fun_eq_iff inv_shift_rows_def shift_rows_def)

lemma shift_rows_inv_shift_rows [simp]: "shift_rows (inv_shift_rows s) = s"
  by (simp add: fun_eq_iff inv_shift_rows_def shift_rows_def)

lemma add_round_key_add_round_key [simp]: "add_round_key k (add_round_key k s) = s"
  by (simp add: fun_eq_iff add_round_key_def xor.assoc)

text \<open>The sum of two row offsets of at most 3 can be 4, 5 or 6. In the type @{text index} of
  2-bit words, @{text "4 = 0"}. Therefore these sums reduce to 0, 1 and 2.\<close>

lemma index_add_simps [simp]:
  fixes r :: index
  shows "r + 4 = r" and "r + 5 = r + 1" and "r + 6 = r + 2"
  by simp_all

text \<open>Multiplication by a constant is linear. Therefore the two compositions of
  @{const mix_columns} and @{const inv_mix_columns} reduce to sums of @{text "xtime\<^sup>i"} terms
  that cancel pairwise. The products have degree below 8, so no reduction modulo the field
  polynomial is needed.\<close>

lemma xtime_xor: "xtime (a XOR b) = xtime a XOR xtime b"
  by (simp add: xtime_def bit_xor_iff ac_simps)

lemma inv_mix_columns_mix_columns [simp]: "inv_mix_columns (mix_columns s) = s"
  by (simp add: fun_eq_iff inv_mix_columns_def mix_columns_def gf_mul_def eval_nat_numeral
      xtime_xor ac_simps)

lemma mix_columns_inv_mix_columns [simp]: "mix_columns (inv_mix_columns s) = s"
  by (simp add: fun_eq_iff inv_mix_columns_def mix_columns_def gf_mul_def eval_nat_numeral
      xtime_xor ac_simps)


subsection \<open>Structure of the S-Box\<close>

text \<open>The S-box is an affine map applied to the inverse in @{text "GF(2\<^sup>8)"}. Its linear
  part is linear over @{text "GF(2)"} and invertible, with inverse @{const inv_sbox_linear}.
  Let @{text R} be the rotation to the right by one position, so that @{text "R\<^sup>8 = 1"}. Then
  @{text "(1 + R\<^sup>4 + R\<^sup>5 + R\<^sup>6 + R\<^sup>7)(R\<^sup>2 + R\<^sup>5 + R\<^sup>7) = 1"}. Both facts are proved by rotation
  algebra, without enumerating bytes.\<close>

lemma word_rotr_0 [simp]: "word_rotr 0 w = w"
  by (rule bit_word_eqI) (simp add: bit_word_rotr_iff)

lemma word_rotr_mod: "word_rotr (n mod LENGTH('a)) w = word_rotr n (w :: 'a::len word)"
  by (rule bit_word_eqI) (simp add: bit_word_rotr_iff mod_add_right_eq)

lemma word_rotr_byte_mod [simp]:
  fixes b :: byte
  shows "word_rotr 8 b = b" and "word_rotr 9 b = word_rotr 1 b"
    and "word_rotr 10 b = word_rotr 2 b" and "word_rotr 11 b = word_rotr 3 b"
    and "word_rotr 12 b = word_rotr 4 b" and "word_rotr 13 b = word_rotr 5 b"
    and "word_rotr 14 b = word_rotr 6 b"
  using word_rotr_mod[of 8 b] word_rotr_mod[of 9 b] word_rotr_mod[of 10 b] word_rotr_mod[of 11 b]
    word_rotr_mod[of 12 b] word_rotr_mod[of 13 b] word_rotr_mod[of 14 b]
  by simp_all

lemma sbox_linear_xor: "sbox_linear (x XOR y) = sbox_linear x XOR sbox_linear y"
  by (simp add: sbox_linear_def word_rot_logs ac_simps)

lemma inv_sbox_linear_xor: "inv_sbox_linear (x XOR y) = inv_sbox_linear x XOR inv_sbox_linear y"
  by (simp add: inv_sbox_linear_def word_rot_logs ac_simps)

lemma inv_sbox_linear_sbox_linear [simp]: "inv_sbox_linear (sbox_linear b) = b"
  by (simp add: sbox_linear_def inv_sbox_linear_def word_rot_logs word_rotr_word_rotr_eq
      ac_simps)

lemma sbox_linear_inv_sbox_linear [simp]: "sbox_linear (inv_sbox_linear b) = b"
  by (simp add: sbox_linear_def inv_sbox_linear_def word_rot_logs word_rotr_word_rotr_eq
      ac_simps)

text \<open>The inverse S-box undoes the affine map, then inverts in @{text "GF(2\<^sup>8)"}.\<close>

lemma inv_sub_byte_affine: "inv_sub_byte b = gf_inv (inv_sbox_linear (b XOR 0x63))"
proof -
  have "inv_sbox_linear 0x63 = 0x05"
    by code_simp
  then show ?thesis
    by (simp add: inv_sub_byte_def inv_sbox_linear_xor)
qed


subsection \<open>Multiplicative Inverse\<close>

text \<open>The inverse @{const gf_inv} is defined as a power. That it is an inverse and an
  involution follows from the structure of @{text "GF(2\<^sup>8)"}, without a check of all bytes.

    \<^item> Multiplication is linear in each argument and commutes with @{const xtime}. Therefore it
      is commutative and associative, with unit @{text 1}.
    \<^item> In characteristic 2, squaring is linear and multiplicative. Every byte is a sum of powers
      of @{text 2}. Therefore the eighth iterated square fixes every byte if it fixes @{text 2}.
      A chain of eight squarings shows that it fixes @{text 2}. Therefore
      @{text "b\<^sup>2\<^sup>5\<^sup>6 = b"} holds for every byte @{text b}.
    \<^item> The square of @{text "b\<^sup>2\<^sup>5\<^sup>5"} is @{text "b\<^sup>2\<^sup>5\<^sup>6 \<cdot> b\<^sup>2\<^sup>5\<^sup>4 = b\<^sup>2\<^sup>5\<^sup>5"}, so this power is
      idempotent. Because squaring is linear, an idempotent byte solves a linear system in its bits.
      The only solutions of this system are @{text 0} and @{text 1}. For @{text "b \<noteq> 0"}, the
      product @{text "b \<cdot> b\<^sup>2\<^sup>5\<^sup>5 = b"} is not 0. Therefore @{text "b\<^sup>2\<^sup>5\<^sup>5 = 1"}.

  The lemmas up to @{text gf_mul_xor_left} prove the first item.\<close>

lemma xtime_0 [simp]: "xtime 0 = 0"
  by (simp add: xtime_def)

lemma funpow_xtime_xor: "(xtime ^^ i) (a XOR b) = (xtime ^^ i) a XOR (xtime ^^ i) b"
  by (induct i) (simp_all add: xtime_xor)

lemma funpow_xtime_0 [simp]: "(xtime ^^ i) 0 = 0"
  by (induct i) simp_all

lemma funpow_xtime_1: "i < 8 \<Longrightarrow> (xtime ^^ i) 1 = (2 :: byte) ^ i"
proof (induct i)
  case (Suc i)
  then have "\<not> bit ((2 :: byte) ^ i) 7"
    by (simp add: bit_exp_iff)
  with Suc show ?case
    by (simp add: xtime_def push_bit_eq_mult)
qed simp

lemma gf_mul_xor: "gf_mul a (b XOR c) = gf_mul a b XOR gf_mul a c"
proof -
  have "foldr (XOR) [(xtime ^^ i) (b XOR c). i \<leftarrow> is, bit a i] 0 =
      foldr (XOR) [(xtime ^^ i) b. i \<leftarrow> is, bit a i] 0 XOR
      foldr (XOR) [(xtime ^^ i) c. i \<leftarrow> is, bit a i] 0" for "is"
    by (induct "is") (simp_all add: funpow_xtime_xor ac_simps)
  then show ?thesis
    by (simp add: gf_mul_def)
qed

lemma gf_mul_0_right [simp]: "gf_mul a 0 = 0"
  using gf_mul_xor[of a 0 0] by simp

lemma gf_mul_funpow_xtime: "gf_mul a ((xtime ^^ j) b) = (xtime ^^ j) (gf_mul a b)"
proof -
  have swap: "(xtime ^^ i) ((xtime ^^ j) c) = (xtime ^^ j) ((xtime ^^ i) c)" for i c
  proof -
    have "(xtime ^^ i) ((xtime ^^ j) c) = (xtime ^^ (i + j)) c"
      by (simp add: funpow_add)
    also have "\<dots> = (xtime ^^ j) ((xtime ^^ i) c)"
      by (simp only: add.commute[of i j] funpow_add o_apply)
    finally show ?thesis .
  qed
  have "foldr (XOR) [(xtime ^^ i) ((xtime ^^ j) b). i \<leftarrow> is, bit a i] 0 =
      (xtime ^^ j) (foldr (XOR) [(xtime ^^ i) b. i \<leftarrow> is, bit a i] 0)" for "is"
    by (induct "is") (simp_all add: funpow_xtime_xor swap)
  then show ?thesis
    by (simp add: gf_mul_def)
qed

lemma gf_mul_left_commute: "gf_mul a (gf_mul b c) = gf_mul b (gf_mul a c)"
proof -
  have "gf_mul a (foldr (XOR) [(xtime ^^ j) c. j \<leftarrow> js, bit b j] 0) =
      foldr (XOR) [(xtime ^^ j) (gf_mul a c). j \<leftarrow> js, bit b j] 0" for js
    by (induct js) (simp_all add: gf_mul_xor gf_mul_funpow_xtime)
  then show ?thesis
    by (simp add: gf_mul_def[of b])
qed

lemma bit_foldr_xor_exp:
  fixes b :: byte
  assumes "distinct is"
  shows "bit (foldr (XOR) [(2 :: byte) ^ i. i \<leftarrow> is, bit b i] 0) n \<longleftrightarrow> n \<in> set is \<and> bit b n"
  using assms bit_imp_le_length[of b n] by (induct "is") (auto simp: bit_xor_iff bit_exp_iff)

lemma gf_mul_1_right [simp]: "gf_mul b 1 = b"
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(8)"
  moreover have
    "[(xtime ^^ i) 1. i \<leftarrow> [0..<8], bit b i] = [(2 :: byte) ^ i. i \<leftarrow> [0..<8], bit b i]"
    by (intro arg_cong[where f = concat] map_cong) (simp_all add: funpow_xtime_1)
  ultimately show "bit (gf_mul b 1) n \<longleftrightarrow> bit b n"
    using bit_foldr_xor_exp[of "[0..<8]" b n] by (simp add: gf_mul_def)
qed

lemma gf_mul_commute: "gf_mul a b = gf_mul b a"
  using gf_mul_left_commute[of a b 1] by simp

lemma gf_mul_assoc: "gf_mul (gf_mul a b) c = gf_mul a (gf_mul b c)"
  by (simp add: gf_mul_commute[of _ c] gf_mul_left_commute)

lemma gf_mul_1_left [simp]: "gf_mul 1 b = b"
  by (simp add: gf_mul_commute[of 1])

lemma gf_mul_0_left [simp]: "gf_mul 0 b = 0"
  by (simp add: gf_mul_commute[of 0])

lemma gf_mul_2: "gf_mul 2 b = xtime b"
  using gf_mul_funpow_xtime[of b 1 1] funpow_xtime_1[of 1] by (simp add: gf_mul_commute[of b])

lemma gf_mul_xor_left: "gf_mul (a XOR b) c = gf_mul a c XOR gf_mul b c"
  by (simp add: gf_mul_commute[of _ c] gf_mul_xor)

text \<open>Powers are iterated multiplications, @{text "b\<^sup>n = (gf_mul b ^^ n) 1"}.\<close>

lemma gf_pow_add: "(gf_mul b ^^ (m + n)) 1 = gf_mul ((gf_mul b ^^ m) 1) ((gf_mul b ^^ n) 1)"
  by (induct m) (simp_all add: gf_mul_assoc)

lemma gf_pow_mult: "(gf_mul ((gf_mul b ^^ m) 1) ^^ n) 1 = (gf_mul b ^^ (m * n)) 1"
  by (induct n) (simp_all add: gf_pow_add)

text \<open>Squaring is linear and multiplicative, and so is every iterated square.\<close>

lemma gf_square_xor: "gf_mul (a XOR b) (a XOR b) = gf_mul a a XOR gf_mul b b"
  by (simp add: gf_mul_xor gf_mul_xor_left gf_mul_commute[of b a] xor.assoc)

lemma gf_square_mul: "gf_mul (gf_mul a b) (gf_mul a b) = gf_mul (gf_mul a a) (gf_mul b b)"
  by (simp add: gf_mul_assoc gf_mul_left_commute[of b a])

lemma gf_pow_2_power: "(gf_mul b ^^ (2 ^ k)) 1 = ((\<lambda>x. gf_mul x x) ^^ k) b"
proof (induct k)
  case (Suc k)
  then show ?case
    using gf_pow_add[where b = b and m = "2 ^ k" and n = "2 ^ k"] by (simp add: mult_2)
qed simp

lemma gf_frobenius_xor:
  "((\<lambda>x. gf_mul x x) ^^ k) (a XOR b) =
   ((\<lambda>x. gf_mul x x) ^^ k) a XOR ((\<lambda>x. gf_mul x x) ^^ k) b"
  by (induct k) (simp_all add: gf_square_xor)

lemma gf_frobenius_mul:
  "((\<lambda>x. gf_mul x x) ^^ k) (gf_mul a b) =
   gf_mul (((\<lambda>x. gf_mul x x) ^^ k) a) (((\<lambda>x. gf_mul x x) ^^ k) b)"
  by (induct k) (simp_all add: gf_square_mul)

lemma gf_frobenius_0 [simp]: "((\<lambda>x. gf_mul x x) ^^ k) 0 = 0"
  by (induct k) simp_all

lemma gf_frobenius_1 [simp]: "((\<lambda>x. gf_mul x x) ^^ k) 1 = 1"
  by (induct k) simp_all

text \<open>Lemma @{text gf_frobenius_2} is the chain of eight squarings of the byte @{text 2}. Each
  squaring in the chain is one multiplication of two constant bytes.\<close>

lemma gf_frobenius_2: "((\<lambda>x. gf_mul x x) ^^ 8) 2 = 2"
proof -
  have "gf_mul 2 2 = 4" "gf_mul 4 4 = 0x10" "gf_mul 0x10 0x10 = 0x1B"
    "gf_mul 0x1B 0x1B = 0x5E" "gf_mul 0x5E 0x5E = 0xE4" "gf_mul 0xE4 0xE4 = 0x4D"
    "gf_mul 0x4D 0x4D = 0xFA" "gf_mul 0xFA 0xFA = 2"
    by (simp_all add: gf_mul_def xtime_def upt_rec)
  then show ?thesis
    by (simp add: numeral_eq_Suc)
qed

lemma gf_frobenius_id: "((\<lambda>x. gf_mul x x) ^^ 8) b = b"
proof -
  let ?F = "(\<lambda>x. gf_mul x x) ^^ 8"
  have xt: "?F ((xtime ^^ i) 1) = (xtime ^^ i) 1" for i
  proof (induct i)
    case (Suc i)
    then show ?case
      using gf_frobenius_mul[of 8 2 "(xtime ^^ i) 1"] by (simp add: gf_mul_2 gf_frobenius_2)
  qed simp
  have "?F (foldr (XOR) [(xtime ^^ i) 1. i \<leftarrow> is, bit b i] 0) =
      foldr (XOR) [(xtime ^^ i) 1. i \<leftarrow> is, bit b i] 0" for "is"
    by (induct "is") (simp_all add: gf_frobenius_xor xt)
  then have "?F (gf_mul b 1) = gf_mul b 1"
    unfolding gf_mul_def[of b 1] .
  then show ?thesis
    by simp
qed

lemma gf_pow_256: "(gf_mul b ^^ 256) 1 = b"
  using gf_pow_2_power[of 8 b] gf_frobenius_id[of b] by simp

lemma gf_pow_cycle: "(gf_mul b ^^ (Suc n + 255)) 1 = (gf_mul b ^^ Suc n) 1"
  using gf_pow_add[where b = b and m = 256 and n = n] by (simp add: gf_pow_256)

text \<open>A byte is the sum of its bits. The only idempotent bytes are @{text 0} and @{text 1}.\<close>

lemma bit_if_else_0: "bit (if c then x else 0) n \<longleftrightarrow> c \<and> bit x n"
  by simp

lemma byte_bits:
  fixes b :: byte
  shows "b = (if bit b 0 then 1 else 0) XOR (if bit b 1 then 2 else 0) XOR
    (if bit b 2 then 4 else 0) XOR (if bit b 3 then 8 else 0) XOR
    (if bit b 4 then 0x10 else 0) XOR (if bit b 5 then 0x20 else 0) XOR
    (if bit b 6 then 0x40 else 0) XOR (if bit b 7 then 0x80 else 0)"
    (is "b = ?s")
proof (rule bit_word_eqI)
  fix n
  assume "n < LENGTH(8)"
  then have "n = 0 \<or> n = 1 \<or> n = 2 \<or> n = 3 \<or> n = 4 \<or> n = 5 \<or> n = 6 \<or> n = 7"
    by auto
  then show "bit b n = bit ?s n"
    by (elim disjE) (simp_all only: bit_xor_iff bit_if_else_0, simp_all add: bit_simps)
qed

lemma gf_idempotent:
  assumes "gf_mul e e = e"
  shows "e = 0 \<or> e = 1"
proof -
  have sq_if: "gf_mul (if c then a else 0) (if c then a else 0) = (if c then gf_mul a a else 0)"
    for c a
    by simp
  have sqs: "gf_mul 1 1 = 1" "gf_mul 2 2 = 4" "gf_mul 4 4 = 0x10" "gf_mul 8 8 = 0x40"
    "gf_mul 0x10 0x10 = 0x1B" "gf_mul 0x20 0x20 = 0x6C" "gf_mul 0x40 0x40 = 0xAB"
    "gf_mul 0x80 0x80 = 0x9A"
    by (simp_all add: gf_mul_def xtime_def upt_rec)
  note d = byte_bits[of e]
  have "e = gf_mul e e"
    using assms ..
  also have "\<dots> = (if bit e 0 then 1 else 0) XOR (if bit e 1 then 4 else 0) XOR
      (if bit e 2 then 0x10 else 0) XOR (if bit e 3 then 0x40 else 0) XOR
      (if bit e 4 then 0x1B else 0) XOR (if bit e 5 then 0x6C else 0) XOR
      (if bit e 6 then 0xAB else 0) XOR (if bit e 7 then 0x9A else 0)"
    (is "_ = ?s")
    by (subst arg_cong2[OF d d, where f = gf_mul]) (simp only: gf_square_xor sq_if sqs)
  finally have sq: "bit e k \<longleftrightarrow> bit ?s k" for k
    by simp
  have "\<not> bit e 1 \<and> \<not> bit e 2 \<and> \<not> bit e 3 \<and> \<not> bit e 4 \<and> \<not> bit e 5 \<and> \<not> bit e 6 \<and> \<not> bit e 7"
    using sq[of 0] sq[of 1] sq[of 2] sq[of 3] sq[of 4] sq[of 5] sq[of 6] sq[of 7]
    by (simp only: bit_xor_iff bit_if_else_0)
      (cases "bit e 4"; cases "bit e 5"; cases "bit e 7"; simp add: bit_simps)
  with d have "e = (if bit e 0 then 1 else 0)"
    by simp
  then show ?thesis
    by (cases "bit e 0") simp_all
qed

lemma gf_mul_gf_inv: "b \<noteq> 0 \<Longrightarrow> gf_mul b (gf_inv b) = 1"
proof -
  assume "b \<noteq> 0"
  let ?e = "(gf_mul b ^^ 255) 1"
  have inv: "gf_mul b (gf_inv b) = ?e"
    using funpow.simps(2)[of 254 "gf_mul b"] by (simp add: gf_inv_def)
  have "gf_mul ?e ?e = (gf_mul b ^^ (Suc 254 + 255)) 1"
    using gf_pow_add[where b = b and m = 255 and n = 255] by simp
  also have "\<dots> = ?e"
    by (simp only: gf_pow_cycle) simp
  finally have "?e = 0 \<or> ?e = 1"
    by (rule gf_idempotent)
  moreover have "gf_mul b ?e = b"
    using gf_pow_256[of b] funpow.simps(2)[of 255 "gf_mul b"] by simp
  ultimately show ?thesis
    using \<open>b \<noteq> 0\<close> inv by auto
qed

text \<open>The inverse of the inverse is the power @{text "254 \<cdot> 254 = 1 + 255 \<cdot> 253"} of
  @{text b}, which is @{text b} because @{text "b\<^sup>2\<^sup>5\<^sup>6 = b"}.\<close>

lemma gf_inv_gf_inv [simp]: "gf_inv (gf_inv b) = b"
proof -
  have "(gf_mul b ^^ (Suc (255 * k))) 1 = b" for k
  proof (induct k)
    case (Suc k)
    then show ?case
      using gf_pow_cycle[where b = b and n = "255 * k"] by simp
  qed simp
  from this[of 253] show ?thesis
    by (simp add: gf_inv_def gf_pow_mult)
qed


subsection \<open>Inverse of SubBytes\<close>

lemma inv_sub_byte_sub_byte [simp]: "inv_sub_byte (sub_byte b) = b"
  by (simp add: inv_sub_byte_affine sub_byte_def xor.assoc)

lemma sub_byte_inv_sub_byte [simp]: "sub_byte (inv_sub_byte b) = b"
  by (simp add: inv_sub_byte_affine sub_byte_def xor.assoc)

lemma inv_sub_bytes_sub_bytes [simp]: "inv_sub_bytes (sub_bytes s) = s"
  by (simp add: fun_eq_iff inv_sub_bytes_def sub_bytes_def)

lemma sub_bytes_inv_sub_bytes [simp]: "sub_bytes (inv_sub_bytes s) = s"
  by (simp add: fun_eq_iff inv_sub_bytes_def sub_bytes_def)


subsection \<open>Tables for the Evaluation of the S-Box\<close>

text \<open>By its definition, @{const gf_inv} takes 254 multiplications in @{text "GF(2\<^sup>8)"}. One
  encryption of a block evaluates the S-box several hundred times. Therefore the two definitions
  below are tables of the S-box and of its inverse for all 256 bytes. The definitions of the
  standard give the entries of the tables.

  The lemmas @{text sub_byte_code} and @{text inv_sub_byte_code} are equations for the code
  generator. With these equations, an evaluation computes each table once and then reads the values
  from it. The equations are theorems. Therefore they do not change the meaning of an evaluation.\<close>

definition sbox_table :: "byte list" where
  "sbox_table = map (\<lambda>b. sbox_linear (gf_inv b) XOR 0x63) (map of_nat [0..<256])"

definition inv_sbox_table :: "byte list" where
  "inv_sbox_table = map (\<lambda>b. gf_inv (inv_sbox_linear b XOR 0x05)) (map of_nat [0..<256])"

lemma unat_byte_less: "unat (b :: byte) < 256"
  using unsigned_less[of b] by simp

lemma sub_byte_code [code]: "sub_byte b = sbox_table ! unat b"
  using unat_byte_less[of b] by (simp add: sbox_table_def sub_byte_def)

lemma inv_sub_byte_code [code]: "inv_sub_byte b = inv_sbox_table ! unat b"
  using unat_byte_less[of b] by (simp add: inv_sbox_table_def inv_sub_byte_def)


subsection \<open>Blocks and States\<close>

text \<open>This subsection has three pairs of lemmas:
    \<^item> The first pair gives the bits of @{const of_bytes} and of @{const byte_at}.
    \<^item> The second pair shows that a word and the list of its bytes determine each other.
    \<^item> The third pair shows that @{const block_of} and @{const state_of} are inverse to each other.

  The next subsections use the last fact, because the definitions store the state as a block between
  rounds.\<close>

lemma bit_of_bytes:
  "bit (of_bytes bs :: 'a::len word) n \<longleftrightarrow>
   n < LENGTH('a) \<and> n < 8 * length bs \<and> bit (rev bs ! (n div 8)) (n mod 8)"
proof (induct bs arbitrary: n rule: rev_induct)
  case (snoc b bs)
  show ?case
  proof (cases "n < 8")
    case True
    then show ?thesis
      by (auto simp: of_bytes_def bit_or_iff bit_push_bit_iff bit_ucast_iff)
  next
    case False
    then have "n div 8 = Suc ((n - 8) div 8)" "n mod 8 = (n - 8) mod 8"
      by (simp_all add: le_div_geq le_mod_geq)
    with False snoc[of "n - 8"] show ?thesis
      by (auto simp: of_bytes_def bit_or_iff bit_push_bit_iff bit_ucast_iff dest: bit_imp_le_length)
  qed
qed (simp add: of_bytes_def)

lemma bit_byte_at:
  "bit (byte_at (w :: 'a::len word) i) j \<longleftrightarrow>
   j < 8 \<and> LENGTH('a) - 8 * Suc i + j < LENGTH('a) \<and> bit w (LENGTH('a) - 8 * Suc i + j)"
  by (auto simp: byte_at_def bit_ucast_iff bit_drop_bit_eq dest: bit_imp_le_length)

lemma byte_at_of_bytes:
  assumes "LENGTH('a) = 8 * length bs" "i < length bs"
  shows "byte_at (of_bytes bs :: 'a::len word) i = bs ! i"
proof (rule bit_word_eqI)
  fix j
  assume "j < LENGTH(8)"
  then have j: "j < 8"
    by simp
  define m where "m = length bs - Suc i"
  have n: "LENGTH('a) - 8 * Suc i + j = 8 * m + j"
    using assms by (simp add: m_def diff_mult_distrib2)
  have "8 * m + j < LENGTH('a)"
    using assms j by (simp add: m_def)
  then have "bit (byte_at (of_bytes bs :: 'a word) i) j \<longleftrightarrow> bit (of_bytes bs :: 'a word) (8 * m + j)"
    using j by (simp only: bit_byte_at n) simp
  also have "\<dots> \<longleftrightarrow> bit (rev bs ! m) j"
    using assms j \<open>8 * m + j < LENGTH('a)\<close> by (simp add: bit_of_bytes)
  also have "rev bs ! m = bs ! i"
    using assms by (simp add: m_def rev_nth Suc_diff_Suc)
  finally show "bit (byte_at (of_bytes bs :: 'a word) i) j \<longleftrightarrow> bit (bs ! i) j" .
qed

lemma of_bytes_byte_at:
  assumes "LENGTH('a) = 8 * m"
  shows "of_bytes (map (byte_at w) [0..<m]) = (w :: 'a::len word)"
proof (rule bit_word_eqI)
  fix n
  assume n: "n < LENGTH('a)"
  then have k: "n div 8 < m"
    using assms by simp
  have "LENGTH('a) - 8 * Suc (m - Suc (n div 8)) + n mod 8 = n"
    using assms k by (simp add: Suc_diff_Suc diff_mult_distrib2)
  then show "bit (of_bytes (map (byte_at w) [0..<m]) :: 'a word) n \<longleftrightarrow> bit w n"
    using assms n k by (simp add: bit_of_bytes bit_byte_at rev_nth)
qed

lemma block_of_state_of [simp]: "block_of (state_of b) = b"
proof -
  have eq: "map (\<lambda>i. state_of b (of_nat (i mod 4)) (of_nat (i div 4))) [0..<16] =
            map (byte_at b) [0..<16]"
    by (simp add: state_of_def unat_of_nat)
  have "block_of (state_of b) = of_bytes (map (byte_at b) [0..<16])"
    unfolding block_of_def eq ..
  then show ?thesis
    using of_bytes_byte_at[where 'a = 128 and m = 16] by simp
qed

lemma state_of_block_of [simp]: "state_of (block_of s) = s"
proof (rule ext)+
  fix r c :: index
  have "unat r < 4" "unat c < 4"
    using unsigned_less[of r] unsigned_less[of c] by simp_all
  then show "state_of (block_of s) r c = s r c"
    by (simp add: state_of_def block_of_def byte_at_of_bytes)
qed


subsection \<open>Key Expansion\<close>

text \<open>The key schedule has @{text "4 (Nr + 1)"} words. Therefore every round key is read within
  the list.\<close>

lemma length_funpow_snoc: "length (((\<lambda>ws. ws @ [f ws]) ^^ n) xs) = length xs + n"
  by (induct n) simp_all

lemma length_key_expansion: "length (key_expansion (key :: 'k::len word)) = 4 * (rounds TYPE('k) + 1)"
  by (simp add: key_expansion_def Let_def rounds_def length_funpow_snoc)


subsection \<open>Correctness of Decryption\<close>

text \<open>The result does not change if the state is stored as a block between rounds.\<close>

lemma fold_block_of:
  "fold (\<lambda>j b. block_of (f j (state_of b))) js (block_of s) = block_of (fold f js s)"
  by (induct js arbitrary: s) simp_all

lemma aes_encrypt_state:
  "aes_encrypt key b =
     (let k = round_key (key_expansion key); nr = rounds TYPE('k)
      in block_of (aes_final_round (k nr)
           (fold (\<lambda>j. aes_round (k j)) [1..<nr] (add_round_key (k 0) (state_of b)))))"
  for key :: "'k::len word"
  by (simp add: aes_encrypt_def Let_def
      fold_block_of[where f = "\<lambda>j. aes_round (round_key (key_expansion key) j)"])

lemma aes_decrypt_state:
  "aes_decrypt key b =
     (let k = round_key (key_expansion key); nr = rounds TYPE('k)
      in block_of (aes_inv_final_round (k 0)
           (fold (\<lambda>j. aes_inv_round (k j)) (rev [1..<nr]) (add_round_key (k nr) (state_of b)))))"
  for key :: "'k::len word"
  by (simp add: aes_decrypt_def Let_def
      fold_block_of[where f = "\<lambda>j. aes_inv_round (round_key (key_expansion key) j)"])

text \<open>The inverse rounds undo the rounds in reverse order, but their boundaries are shifted.
  @{const aes_inv_round} begins with @{const inv_shift_rows} and @{const inv_sub_bytes}. These
  undo the first two transformations of the next round of the cipher.\<close>

lemma fold_aes_inv_round:
  "fold (\<lambda>j. aes_inv_round (k j)) (rev js)
     (shift_rows (sub_bytes (fold (\<lambda>j. aes_round (k j)) js s))) = shift_rows (sub_bytes s)"
proof (induct js arbitrary: s)
  case (Cons j js)
  then show ?case
    by (simp add: aes_round_def aes_inv_round_def)
qed simp

text \<open>Decryption inverts encryption for every key length, because the proof does not depend
  on the round keys.\<close>

theorem aes_decrypt_encrypt [simp]: "aes_decrypt key (aes_encrypt key b) = b"
  by (simp add: aes_encrypt_state aes_decrypt_state Let_def aes_final_round_def
      aes_inv_final_round_def fold_aes_inv_round)

lemma inj_aes_encrypt: "inj (aes_encrypt key)"
  by (rule inj_on_inverseI[where g = "aes_decrypt key"]) simp

text \<open>On the finite type of blocks, an injective map is a permutation.\<close>

theorem bij_aes_encrypt: "bij (aes_encrypt key)"
  by (simp add: bij_def inj_aes_encrypt finite_UNIV_inj_surj)

theorem aes_encrypt_decrypt [simp]: "aes_encrypt key (aes_decrypt key c) = c"
proof -
  obtain b where "c = aes_encrypt key b"
    using bij_aes_encrypt[of key] by (auto simp: bij_def)
  then show ?thesis
    by simp
qed

theorem inv_aes_encrypt: "inv (aes_encrypt key) = aes_decrypt key"
  by (rule inv_equality) simp_all

end \<comment> \<open>end-theory \<open>AES\<close>\<close>
