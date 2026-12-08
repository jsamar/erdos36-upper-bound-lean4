module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard09

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_070 : checkTree (sliceBlockZip 8257536 As_list Bs_list 70) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_071 : checkTree (sliceBlockZip 8257536 As_list Bs_list 71) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_072 : checkTree (sliceBlockZip 8257536 As_list Bs_list 72) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_073 : checkTree (sliceBlockZip 8257536 As_list Bs_list 73) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_074 : checkTree (sliceBlockZip 8257536 As_list Bs_list 74) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_075 : checkTree (sliceBlockZip 8257536 As_list Bs_list 75) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_076 : checkTree (sliceBlockZip 8257536 As_list Bs_list 76) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_10 : ∀ t, 70 ≤ t → t < 77 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 70 ∨ t = 71 ∨ t = 72 ∨ t = 73 ∨ t = 74 ∨ t = 75 ∨ t = 76 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 70 rfl slice_070
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 71 rfl slice_071
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 72 rfl slice_072
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 73 rfl slice_073
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 74 rfl slice_074
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 75 rfl slice_075
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 76 rfl slice_076

end Erdos36UpperBound.DirectCert

end
