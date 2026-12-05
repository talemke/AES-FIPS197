theory AES_Mode_CMAC
  imports AES_Mode_CBC_MAC
begin

unbundle bit_operations_syntax

subsection \<open>CMAC\<close>

text \<open>\<^latex>\<open>\label{sec:mode-cmac}\<close>\<^latex>\<open>\texttt{CMAC}\<close> \<^citep>\<open>"SP800-38B"\<close> is \<^latex>\<open>\texttt{CBC-MAC}\<close> with a
  masked last block, which makes it secure on messages of any length. The masking goes back to
  the three-key construction \<^latex>\<open>\texttt{XCBC}\<close> of \<^citet>\<open>BR05\<close>; \<^latex>\<open>\texttt{CMAC}\<close> is its one-key variant
  \<^latex>\<open>\texttt{OMAC1}\<close> of \<^citet>\<open>IK03\<close>, which derives both masks from the cipher key. It is one of the
  MACs that the \<^citet>\<open>\<open>Section 5.2\<close> in BSI26\<close> recommends. It is defined here for 128-bit blocks, as
  used with AES. The splice forgery of \<^latex>\<open>\texttt{CBC-MAC}\<close> fails: the tag of a one-block message
  @{text M} is @{text "E(M \<oplus> K\<^sub>1)"}, but in the message @{text "M, M'"} the block @{text M} is
  not masked, and the masks are unknown to the adversary.

  Two subkeys are derived from @{text "L = E(0)"} \<^citep>\<open>\<open>Section 6.1\<close> in "SP800-38B"\<close>
  by doubling in @{text "GF(2\<^sup>1\<^sup>2\<^sup>8)"}:
  @{text "K\<^sub>1 = 2L"} and @{text "K\<^sub>2 = 4L"}, where doubling shifts left by one bit and XORs
  @{text "R\<^sub>b = 0x87"} if the bit shifted out was set.\<close>

definition dbl :: "block \<Rightarrow> block" where
  "dbl x = push_bit 1 x XOR (if bit x 127 then 0x87 else 0)"

definition cmac_subkeys :: "(block \<Rightarrow> block) \<Rightarrow> block \<times> block" where
  "cmac_subkeys E = (let k1 = dbl (E 0) in (k1, dbl k1))"

text \<open>An incomplete last block is padded with a one bit and zeros.\<close>

definition cmac_pad :: "byte list \<Rightarrow> byte list" where
  "cmac_pad xs = xs @ 0x80 # replicate (15 - length xs) 0"

text \<open>The message is split into @{text "n = \<lceil>length/16\<rceil>"} blocks, at least one. A complete
  last block is XORed with @{text "K\<^sub>1"}, a padded one with @{text "K\<^sub>2"}. The tag is the full
  block; SP 800-38B allows truncating it to its leading bits
  \<^citep>\<open>\<open>Section 6.2 and Appendix A\<close> in "SP800-38B"\<close>.\<close>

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

text \<open>Correctness: verification accepts the honestly computed tag.\<close>

corollary mac_verify_cmac: "mac_verify \<C>\<M>\<A>\<C> E m (cmac E m)"
  using mac_verify_mac_tag[of \<C>\<M>\<A>\<C>] by (simp add: cmac_mode_def)

abbreviation aes_cmac :: "'k::len word \<Rightarrow> byte list \<Rightarrow> block" where
  "aes_cmac \<equiv> aes_mac \<C>\<M>\<A>\<C>"

end
