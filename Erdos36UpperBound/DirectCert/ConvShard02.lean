module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard01

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_014 : checkTree (sliceBlockZip 8257536 As_list Bs_list 14) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_015 : checkTree (sliceBlockZip 8257536 As_list Bs_list 15) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_016 : checkTree (sliceBlockZip 8257536 As_list Bs_list 16) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_017 : checkTree (sliceBlockZip 8257536 As_list Bs_list 17) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_018 : checkTree (sliceBlockZip 8257536 As_list Bs_list 18) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_019 : checkTree (sliceBlockZip 8257536 As_list Bs_list 19) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_020 : checkTree (sliceBlockZip 8257536 As_list Bs_list 20) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_02 : ∀ t, 14 ≤ t → t < 21 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 14 rfl slice_014
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 15 rfl slice_015
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 16 rfl slice_016
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 17 rfl slice_017
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 18 rfl slice_018
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 19 rfl slice_019
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 20 rfl slice_020

end Erdos36UpperBound.DirectCert

end
