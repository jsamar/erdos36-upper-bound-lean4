module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard10

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_077 : checkTree (sliceBlockZip 8257536 As_list Bs_list 77) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_078 : checkTree (sliceBlockZip 8257536 As_list Bs_list 78) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_079 : checkTree (sliceBlockZip 8257536 As_list Bs_list 79) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_080 : checkTree (sliceBlockZip 8257536 As_list Bs_list 80) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_081 : checkTree (sliceBlockZip 8257536 As_list Bs_list 81) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_082 : checkTree (sliceBlockZip 8257536 As_list Bs_list 82) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_083 : checkTree (sliceBlockZip 8257536 As_list Bs_list 83) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_11 : ∀ t, 77 ≤ t → t < 84 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 77 ∨ t = 78 ∨ t = 79 ∨ t = 80 ∨ t = 81 ∨ t = 82 ∨ t = 83 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 77 rfl slice_077
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 78 rfl slice_078
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 79 rfl slice_079
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 80 rfl slice_080
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 81 rfl slice_081
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 82 rfl slice_082
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 83 rfl slice_083

end Erdos36UpperBound.DirectCert

end
