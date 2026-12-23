subsection \<open>CMAC\<close>

text \<open>\<^latex>\<open>\label{sec:mode-cmac}\<close>\<^latex>\<open>\texttt{CMAC}\<close> \<^citep>\<open>"SP800-38B"\<close> is \<^latex>\<open>\texttt{CBC-MAC}\<close> with
  a masked last block: it XORs one of two subkeys into this block. The mask makes it secure on
  messages of any length. The masking goes back to the three-key construction
  \<^latex>\<open>\texttt{XCBC}\<close> of \<^citet>\<open>BR05\<close>. \<^latex>\<open>\texttt{CMAC}\<close> is its one-key variant
  \<^latex>\<open>\texttt{OMAC1}\<close> of \<^citet>\<open>IK03\<close>, which derives both subkeys from the cipher key. It is
  one of the MACs that the \<^citet>\<open>\<open>Section 5.2\<close> in BSI26\<close> recommends.

  The definition here is for 128-bit blocks, as used with AES, and for messages that are byte
  strings. SP 800-38B also permits messages whose length is not a multiple of 8 bits.

  The splice forgery of \<^latex>\<open>\texttt{CBC-MAC}\<close> fails. The tag of a one-block message @{text M} is
  @{text "E(M \<oplus> K\<^sub>1)"}, where @{text "K\<^sub>1"} is the subkey for a complete last block. Let
  @{text M'} be a second block. In the message @{text "M, M'"}, the block @{text M} is not masked,
  so its chaining value is @{text "E(M)"}. Therefore the tag of @{text M} is not a chaining value
  of the longer message. The adversary also does not know the subkeys.\<close>

theory AES_Mode_CMAC
  imports AES_Mode_CBC_MAC
begin \<comment> \<open>begin-theory \<open>AES_Mode_CMAC\<close>\<close>

unbundle bit_operations_syntax

text \<open>The two subkeys come from @{text "L = E(0)"} by doubling in @{text "GF(2\<^sup>1\<^sup>2\<^sup>8)"}
  \<^citep>\<open>\<open>Section 6.1\<close> in "SP800-38B"\<close>: @{text "K\<^sub>1 = 2L"} and @{text "K\<^sub>2 = 4L"}. Doubling
  shifts the block left by one bit. If the bit that the shift removes is set, doubling also XORs
  the constant @{text "R\<^sub>b = 0x87"}.\<close>

definition dbl :: "block \<Rightarrow> block" where
  "dbl x = push_bit 1 x XOR (if bit x 127 then 0x87 else 0)"

definition cmac_subkeys :: "(block \<Rightarrow> block) \<Rightarrow> block \<times> block" where
  "cmac_subkeys E = (let k1 = dbl (E 0) in (k1, dbl k1))"

text \<open>The padding of an incomplete last block is a one bit followed by zero bits.\<close>

definition cmac_pad :: "byte list \<Rightarrow> byte list" where
  "cmac_pad xs = xs @ 0x80 # replicate (15 - length xs) 0"

text \<open>The definition splits the message into @{text "n = \<lceil>length/16\<rceil>"} blocks, and the empty
  message into one block. It XORs a complete last block with @{text "K\<^sub>1"} and a padded last
  block with @{text "K\<^sub>2"}. The tag is the full block. SP 800-38B also allows a tag that is
  truncated to its leading bits \<^citep>\<open>\<open>Section 6.2 and Appendix A\<close> in "SP800-38B"\<close>.\<close>

definition cmac :: "(block \<Rightarrow> block) \<Rightarrow> byte list \<Rightarrow> block" where
  "cmac E m =
     (let (k1, k2) = cmac_subkeys E;
          n = max 1 ((length m + 15) div 16);
          last_bytes = drop (16 * (n - 1)) m;
          last_block = (if length last_bytes = 16 then of_bytes last_bytes XOR k1
                        else of_bytes (cmac_pad last_bytes) XOR k2)
      in cbc_mac E (blocks_of (take (16 * (n - 1)) m) @ [last_block]))"

definition cmac_mode :: "(block, byte list, block) mac_mode" (\<open>\<C>\<M>\<A>\<C>\<close>) where
  "\<C>\<M>\<A>\<C> = MAC_Mode cmac"

text \<open>Verification accepts the tag that the MAC computes.\<close>

corollary mac_verify_cmac: "mac_verify \<C>\<M>\<A>\<C> E m (cmac E m)"
  using mac_verify_mac_tag[of \<C>\<M>\<A>\<C>] by (simp add: cmac_mode_def)

abbreviation aes_cmac :: "'k::len word \<Rightarrow> byte list \<Rightarrow> block" where
  "aes_cmac \<equiv> aes_mac \<C>\<M>\<A>\<C>"

end \<comment> \<open>end-theory \<open>AES_Mode_CMAC\<close>\<close>
