module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard27a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_193 : checkTree (sliceBlockZip 8257536 As_list Bs_list 193) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_194 : checkTree (sliceBlockZip 8257536 As_list Bs_list 194) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_195 : checkTree (sliceBlockZip 8257536 As_list Bs_list 195) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_27b : ∀ t, 193 ≤ t → t < 196 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 193 ∨ t = 194 ∨ t = 195 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 193 rfl slice_193
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 194 rfl slice_194
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 195 rfl slice_195

end Erdos36UpperBound.DirectCert

end
