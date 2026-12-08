module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard08
public import Erdos36UpperBound.DirectCert.ConvShard41

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_063 : checkTree (sliceBlockZip 8257536 As_list Bs_list 63) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_064 : checkTree (sliceBlockZip 8257536 As_list Bs_list 64) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_065 : checkTree (sliceBlockZip 8257536 As_list Bs_list 65) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_066 : checkTree (sliceBlockZip 8257536 As_list Bs_list 66) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_067 : checkTree (sliceBlockZip 8257536 As_list Bs_list 67) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_068 : checkTree (sliceBlockZip 8257536 As_list Bs_list 68) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_069 : checkTree (sliceBlockZip 8257536 As_list Bs_list 69) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_09 : ∀ t, 63 ≤ t → t < 70 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 63 ∨ t = 64 ∨ t = 65 ∨ t = 66 ∨ t = 67 ∨ t = 68 ∨ t = 69 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 63 rfl slice_063
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 64 rfl slice_064
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 65 rfl slice_065
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 66 rfl slice_066
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 67 rfl slice_067
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 68 rfl slice_068
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 69 rfl slice_069

end Erdos36UpperBound.DirectCert

end
