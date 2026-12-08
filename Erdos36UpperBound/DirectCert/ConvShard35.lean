module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard34

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_245 : checkTree (sliceBlockZip 8257536 As_list Bs_list 245) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_246 : checkTree (sliceBlockZip 8257536 As_list Bs_list 246) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_247 : checkTree (sliceBlockZip 8257536 As_list Bs_list 247) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_248 : checkTree (sliceBlockZip 8257536 As_list Bs_list 248) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_249 : checkTree (sliceBlockZip 8257536 As_list Bs_list 249) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_250 : checkTree (sliceBlockZip 8257536 As_list Bs_list 250) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_251 : checkTree (sliceBlockZip 8257536 As_list Bs_list 251) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_35 : ∀ t, 245 ≤ t → t < 252 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 245 ∨ t = 246 ∨ t = 247 ∨ t = 248 ∨ t = 249 ∨ t = 250 ∨ t = 251 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 245 rfl slice_245
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 246 rfl slice_246
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 247 rfl slice_247
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 248 rfl slice_248
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 249 rfl slice_249
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 250 rfl slice_250
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 251 rfl slice_251

end Erdos36UpperBound.DirectCert

end
