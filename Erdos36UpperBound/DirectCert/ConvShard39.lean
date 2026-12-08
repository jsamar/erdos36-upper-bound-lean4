module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard38

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_273 : checkTree (sliceBlockZip 8257536 As_list Bs_list 273) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_274 : checkTree (sliceBlockZip 8257536 As_list Bs_list 274) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_275 : checkTree (sliceBlockZip 8257536 As_list Bs_list 275) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_276 : checkTree (sliceBlockZip 8257536 As_list Bs_list 276) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_277 : checkTree (sliceBlockZip 8257536 As_list Bs_list 277) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_278 : checkTree (sliceBlockZip 8257536 As_list Bs_list 278) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_279 : checkTree (sliceBlockZip 8257536 As_list Bs_list 279) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_39 : ∀ t, 273 ≤ t → t < 280 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 273 ∨ t = 274 ∨ t = 275 ∨ t = 276 ∨ t = 277 ∨ t = 278 ∨ t = 279 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 273 rfl slice_273
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 274 rfl slice_274
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 275 rfl slice_275
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 276 rfl slice_276
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 277 rfl slice_277
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 278 rfl slice_278
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 279 rfl slice_279

end Erdos36UpperBound.DirectCert

end
