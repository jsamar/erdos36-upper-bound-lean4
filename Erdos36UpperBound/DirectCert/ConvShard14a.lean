module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard13

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_098 : checkTree (sliceBlockZip 8257536 As_list Bs_list 98) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_099 : checkTree (sliceBlockZip 8257536 As_list Bs_list 99) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_100 : checkTree (sliceBlockZip 8257536 As_list Bs_list 100) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_101 : checkTree (sliceBlockZip 8257536 As_list Bs_list 101) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_14a : ∀ t, 98 ≤ t → t < 102 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 98 ∨ t = 99 ∨ t = 100 ∨ t = 101 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 98 rfl slice_098
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 99 rfl slice_099
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 100 rfl slice_100
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 101 rfl slice_101

end Erdos36UpperBound.DirectCert

end
