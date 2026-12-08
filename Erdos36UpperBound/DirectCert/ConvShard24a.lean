module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard23

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_168 : checkTree (sliceBlockZip 8257536 As_list Bs_list 168) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_169 : checkTree (sliceBlockZip 8257536 As_list Bs_list 169) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_170 : checkTree (sliceBlockZip 8257536 As_list Bs_list 170) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_171 : checkTree (sliceBlockZip 8257536 As_list Bs_list 171) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_24a : ∀ t, 168 ≤ t → t < 172 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 168 ∨ t = 169 ∨ t = 170 ∨ t = 171 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 168 rfl slice_168
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 169 rfl slice_169
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 170 rfl slice_170
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 171 rfl slice_171

end Erdos36UpperBound.DirectCert

end
