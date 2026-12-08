module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard32

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_231 : checkTree (sliceBlockZip 8257536 As_list Bs_list 231) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_232 : checkTree (sliceBlockZip 8257536 As_list Bs_list 232) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_233 : checkTree (sliceBlockZip 8257536 As_list Bs_list 233) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_234 : checkTree (sliceBlockZip 8257536 As_list Bs_list 234) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_235 : checkTree (sliceBlockZip 8257536 As_list Bs_list 235) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_236 : checkTree (sliceBlockZip 8257536 As_list Bs_list 236) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_237 : checkTree (sliceBlockZip 8257536 As_list Bs_list 237) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_33 : ∀ t, 231 ≤ t → t < 238 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 231 ∨ t = 232 ∨ t = 233 ∨ t = 234 ∨ t = 235 ∨ t = 236 ∨ t = 237 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 231 rfl slice_231
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 232 rfl slice_232
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 233 rfl slice_233
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 234 rfl slice_234
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 235 rfl slice_235
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 236 rfl slice_236
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 237 rfl slice_237

end Erdos36UpperBound.DirectCert

end
