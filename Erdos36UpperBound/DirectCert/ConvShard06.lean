module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard05

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_042 : checkTree (sliceBlockZip 8257536 As_list Bs_list 42) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_043 : checkTree (sliceBlockZip 8257536 As_list Bs_list 43) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_044 : checkTree (sliceBlockZip 8257536 As_list Bs_list 44) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_045 : checkTree (sliceBlockZip 8257536 As_list Bs_list 45) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_046 : checkTree (sliceBlockZip 8257536 As_list Bs_list 46) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_047 : checkTree (sliceBlockZip 8257536 As_list Bs_list 47) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_048 : checkTree (sliceBlockZip 8257536 As_list Bs_list 48) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_06 : ∀ t, 42 ≤ t → t < 49 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 42 ∨ t = 43 ∨ t = 44 ∨ t = 45 ∨ t = 46 ∨ t = 47 ∨ t = 48 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 42 rfl slice_042
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 43 rfl slice_043
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 44 rfl slice_044
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 45 rfl slice_045
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 46 rfl slice_046
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 47 rfl slice_047
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 48 rfl slice_048

end Erdos36UpperBound.DirectCert

end
