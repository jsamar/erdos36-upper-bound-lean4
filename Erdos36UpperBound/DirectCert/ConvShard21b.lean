module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard21a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_151 : checkTree (sliceBlockZip 8257536 As_list Bs_list 151) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_152 : checkTree (sliceBlockZip 8257536 As_list Bs_list 152) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_153 : checkTree (sliceBlockZip 8257536 As_list Bs_list 153) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_21b : ∀ t, 151 ≤ t → t < 154 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 151 ∨ t = 152 ∨ t = 153 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 151 rfl slice_151
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 152 rfl slice_152
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 153 rfl slice_153

end Erdos36UpperBound.DirectCert

end
