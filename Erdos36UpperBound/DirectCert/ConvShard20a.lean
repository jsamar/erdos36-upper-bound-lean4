module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard19

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_140 : checkTree (sliceBlockZip 8257536 As_list Bs_list 140) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_141 : checkTree (sliceBlockZip 8257536 As_list Bs_list 141) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_142 : checkTree (sliceBlockZip 8257536 As_list Bs_list 142) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_143 : checkTree (sliceBlockZip 8257536 As_list Bs_list 143) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_20a : ∀ t, 140 ≤ t → t < 144 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 140 ∨ t = 141 ∨ t = 142 ∨ t = 143 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 140 rfl slice_140
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 141 rfl slice_141
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 142 rfl slice_142
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 143 rfl slice_143

end Erdos36UpperBound.DirectCert

end
