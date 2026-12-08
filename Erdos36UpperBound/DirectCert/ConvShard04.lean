module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard03

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_028 : checkTree (sliceBlockZip 8257536 As_list Bs_list 28) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_029 : checkTree (sliceBlockZip 8257536 As_list Bs_list 29) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_030 : checkTree (sliceBlockZip 8257536 As_list Bs_list 30) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_031 : checkTree (sliceBlockZip 8257536 As_list Bs_list 31) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_032 : checkTree (sliceBlockZip 8257536 As_list Bs_list 32) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_033 : checkTree (sliceBlockZip 8257536 As_list Bs_list 33) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_034 : checkTree (sliceBlockZip 8257536 As_list Bs_list 34) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_04 : ∀ t, 28 ≤ t → t < 35 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 ∨ t = 32 ∨ t = 33 ∨ t = 34 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 28 rfl slice_028
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 29 rfl slice_029
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 30 rfl slice_030
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 31 rfl slice_031
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 32 rfl slice_032
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 33 rfl slice_033
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 34 rfl slice_034

end Erdos36UpperBound.DirectCert

end
