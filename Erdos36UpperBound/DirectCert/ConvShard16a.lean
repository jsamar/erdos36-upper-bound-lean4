module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard15

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_112 : checkTree (sliceBlockZip 8257536 As_list Bs_list 112) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_113 : checkTree (sliceBlockZip 8257536 As_list Bs_list 113) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_114 : checkTree (sliceBlockZip 8257536 As_list Bs_list 114) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_115 : checkTree (sliceBlockZip 8257536 As_list Bs_list 115) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_16a : ∀ t, 112 ≤ t → t < 116 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 112 ∨ t = 113 ∨ t = 114 ∨ t = 115 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 112 rfl slice_112
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 113 rfl slice_113
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 114 rfl slice_114
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 115 rfl slice_115

end Erdos36UpperBound.DirectCert

end
