module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard36

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_259 : checkTree (sliceBlockZip 8257536 As_list Bs_list 259) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_260 : checkTree (sliceBlockZip 8257536 As_list Bs_list 260) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_261 : checkTree (sliceBlockZip 8257536 As_list Bs_list 261) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_262 : checkTree (sliceBlockZip 8257536 As_list Bs_list 262) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_263 : checkTree (sliceBlockZip 8257536 As_list Bs_list 263) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_264 : checkTree (sliceBlockZip 8257536 As_list Bs_list 264) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_265 : checkTree (sliceBlockZip 8257536 As_list Bs_list 265) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_37 : ∀ t, 259 ≤ t → t < 266 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 259 ∨ t = 260 ∨ t = 261 ∨ t = 262 ∨ t = 263 ∨ t = 264 ∨ t = 265 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 259 rfl slice_259
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 260 rfl slice_260
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 261 rfl slice_261
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 262 rfl slice_262
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 263 rfl slice_263
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 264 rfl slice_264
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 265 rfl slice_265

end Erdos36UpperBound.DirectCert

end
