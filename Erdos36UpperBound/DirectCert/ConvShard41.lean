module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard40

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_287 : checkTree (sliceBlockZip 8257536 As_list Bs_list 287) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_288 : checkTree (sliceBlockZip 8257536 As_list Bs_list 288) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_289 : checkTree (sliceBlockZip 8257536 As_list Bs_list 289) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_290 : checkTree (sliceBlockZip 8257536 As_list Bs_list 290) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_291 : checkTree (sliceBlockZip 8257536 As_list Bs_list 291) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_292 : checkTree (sliceBlockZip 8257536 As_list Bs_list 292) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_293 : checkTree (sliceBlockZip 8257536 As_list Bs_list 293) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_41 : ∀ t, 287 ≤ t → t < 294 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 287 ∨ t = 288 ∨ t = 289 ∨ t = 290 ∨ t = 291 ∨ t = 292 ∨ t = 293 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 287 rfl slice_287
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 288 rfl slice_288
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 289 rfl slice_289
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 290 rfl slice_290
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 291 rfl slice_291
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 292 rfl slice_292
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 293 rfl slice_293

end Erdos36UpperBound.DirectCert

end
