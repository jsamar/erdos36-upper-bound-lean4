module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard37

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_266 : checkTree (sliceBlockZip 8257536 As_list Bs_list 266) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_267 : checkTree (sliceBlockZip 8257536 As_list Bs_list 267) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_268 : checkTree (sliceBlockZip 8257536 As_list Bs_list 268) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_269 : checkTree (sliceBlockZip 8257536 As_list Bs_list 269) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_270 : checkTree (sliceBlockZip 8257536 As_list Bs_list 270) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_271 : checkTree (sliceBlockZip 8257536 As_list Bs_list 271) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_272 : checkTree (sliceBlockZip 8257536 As_list Bs_list 272) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_38 : ∀ t, 266 ≤ t → t < 273 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 266 ∨ t = 267 ∨ t = 268 ∨ t = 269 ∨ t = 270 ∨ t = 271 ∨ t = 272 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 266 rfl slice_266
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 267 rfl slice_267
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 268 rfl slice_268
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 269 rfl slice_269
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 270 rfl slice_270
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 271 rfl slice_271
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 272 rfl slice_272

end Erdos36UpperBound.DirectCert

end
