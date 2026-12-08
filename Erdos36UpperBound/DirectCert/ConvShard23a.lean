module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard22

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_161 : checkTree (sliceBlockZip 8257536 As_list Bs_list 161) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_162 : checkTree (sliceBlockZip 8257536 As_list Bs_list 162) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_163 : checkTree (sliceBlockZip 8257536 As_list Bs_list 163) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_164 : checkTree (sliceBlockZip 8257536 As_list Bs_list 164) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_23a : ∀ t, 161 ≤ t → t < 165 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 161 ∨ t = 162 ∨ t = 163 ∨ t = 164 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 161 rfl slice_161
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 162 rfl slice_162
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 163 rfl slice_163
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 164 rfl slice_164

end Erdos36UpperBound.DirectCert

end
