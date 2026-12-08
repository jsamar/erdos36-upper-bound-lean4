module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard18

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_133 : checkTree (sliceBlockZip 8257536 As_list Bs_list 133) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_134 : checkTree (sliceBlockZip 8257536 As_list Bs_list 134) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_135 : checkTree (sliceBlockZip 8257536 As_list Bs_list 135) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_136 : checkTree (sliceBlockZip 8257536 As_list Bs_list 136) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_19a : ∀ t, 133 ≤ t → t < 137 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 133 ∨ t = 134 ∨ t = 135 ∨ t = 136 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 133 rfl slice_133
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 134 rfl slice_134
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 135 rfl slice_135
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 136 rfl slice_136

end Erdos36UpperBound.DirectCert

end
