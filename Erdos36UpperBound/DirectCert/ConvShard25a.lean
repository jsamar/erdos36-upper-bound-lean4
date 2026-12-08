module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard24

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_175 : checkTree (sliceBlockZip 8257536 As_list Bs_list 175) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_176 : checkTree (sliceBlockZip 8257536 As_list Bs_list 176) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_177 : checkTree (sliceBlockZip 8257536 As_list Bs_list 177) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_178 : checkTree (sliceBlockZip 8257536 As_list Bs_list 178) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_25a : ∀ t, 175 ≤ t → t < 179 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 175 ∨ t = 176 ∨ t = 177 ∨ t = 178 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 175 rfl slice_175
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 176 rfl slice_176
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 177 rfl slice_177
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 178 rfl slice_178

end Erdos36UpperBound.DirectCert

end
