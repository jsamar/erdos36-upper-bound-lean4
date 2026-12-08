module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard35

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_252 : checkTree (sliceBlockZip 8257536 As_list Bs_list 252) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_253 : checkTree (sliceBlockZip 8257536 As_list Bs_list 253) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_254 : checkTree (sliceBlockZip 8257536 As_list Bs_list 254) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_255 : checkTree (sliceBlockZip 8257536 As_list Bs_list 255) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_256 : checkTree (sliceBlockZip 8257536 As_list Bs_list 256) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_257 : checkTree (sliceBlockZip 8257536 As_list Bs_list 257) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_258 : checkTree (sliceBlockZip 8257536 As_list Bs_list 258) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_36 : ∀ t, 252 ≤ t → t < 259 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 252 ∨ t = 253 ∨ t = 254 ∨ t = 255 ∨ t = 256 ∨ t = 257 ∨ t = 258 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 252 rfl slice_252
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 253 rfl slice_253
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 254 rfl slice_254
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 255 rfl slice_255
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 256 rfl slice_256
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 257 rfl slice_257
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 258 rfl slice_258

end Erdos36UpperBound.DirectCert

end
