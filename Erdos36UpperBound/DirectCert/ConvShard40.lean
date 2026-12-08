module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard39

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_280 : checkTree (sliceBlockZip 8257536 As_list Bs_list 280) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_281 : checkTree (sliceBlockZip 8257536 As_list Bs_list 281) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_282 : checkTree (sliceBlockZip 8257536 As_list Bs_list 282) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_283 : checkTree (sliceBlockZip 8257536 As_list Bs_list 283) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_284 : checkTree (sliceBlockZip 8257536 As_list Bs_list 284) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_285 : checkTree (sliceBlockZip 8257536 As_list Bs_list 285) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_286 : checkTree (sliceBlockZip 8257536 As_list Bs_list 286) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_40 : ∀ t, 280 ≤ t → t < 287 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 280 ∨ t = 281 ∨ t = 282 ∨ t = 283 ∨ t = 284 ∨ t = 285 ∨ t = 286 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 280 rfl slice_280
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 281 rfl slice_281
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 282 rfl slice_282
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 283 rfl slice_283
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 284 rfl slice_284
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 285 rfl slice_285
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 286 rfl slice_286

end Erdos36UpperBound.DirectCert

end
