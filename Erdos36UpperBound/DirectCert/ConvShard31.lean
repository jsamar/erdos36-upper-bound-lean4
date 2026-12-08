module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard30

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_217 : checkTree (sliceBlockZip 8257536 As_list Bs_list 217) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_218 : checkTree (sliceBlockZip 8257536 As_list Bs_list 218) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_219 : checkTree (sliceBlockZip 8257536 As_list Bs_list 219) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_220 : checkTree (sliceBlockZip 8257536 As_list Bs_list 220) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_221 : checkTree (sliceBlockZip 8257536 As_list Bs_list 221) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_222 : checkTree (sliceBlockZip 8257536 As_list Bs_list 222) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_223 : checkTree (sliceBlockZip 8257536 As_list Bs_list 223) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_31 : ∀ t, 217 ≤ t → t < 224 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 217 ∨ t = 218 ∨ t = 219 ∨ t = 220 ∨ t = 221 ∨ t = 222 ∨ t = 223 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 217 rfl slice_217
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 218 rfl slice_218
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 219 rfl slice_219
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 220 rfl slice_220
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 221 rfl slice_221
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 222 rfl slice_222
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 223 rfl slice_223

end Erdos36UpperBound.DirectCert

end
