module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard18a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_130 : checkTree (sliceBlockZip 8257536 As_list Bs_list 130) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_131 : checkTree (sliceBlockZip 8257536 As_list Bs_list 131) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_132 : checkTree (sliceBlockZip 8257536 As_list Bs_list 132) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_18b : ∀ t, 130 ≤ t → t < 133 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 130 ∨ t = 131 ∨ t = 132 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 130 rfl slice_130
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 131 rfl slice_131
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 132 rfl slice_132

end Erdos36UpperBound.DirectCert

end
