module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard04

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_035 : checkTree (sliceBlockZip 8257536 As_list Bs_list 35) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_036 : checkTree (sliceBlockZip 8257536 As_list Bs_list 36) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_037 : checkTree (sliceBlockZip 8257536 As_list Bs_list 37) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_038 : checkTree (sliceBlockZip 8257536 As_list Bs_list 38) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_039 : checkTree (sliceBlockZip 8257536 As_list Bs_list 39) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_040 : checkTree (sliceBlockZip 8257536 As_list Bs_list 40) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_041 : checkTree (sliceBlockZip 8257536 As_list Bs_list 41) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_05 : ∀ t, 35 ≤ t → t < 42 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 35 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 39 ∨ t = 40 ∨ t = 41 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 35 rfl slice_035
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 36 rfl slice_036
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 37 rfl slice_037
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 38 rfl slice_038
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 39 rfl slice_039
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 40 rfl slice_040
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 41 rfl slice_041

end Erdos36UpperBound.DirectCert

end
