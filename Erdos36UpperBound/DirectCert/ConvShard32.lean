module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard31

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_224 : checkTree (sliceBlockZip 8257536 As_list Bs_list 224) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_225 : checkTree (sliceBlockZip 8257536 As_list Bs_list 225) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_226 : checkTree (sliceBlockZip 8257536 As_list Bs_list 226) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_227 : checkTree (sliceBlockZip 8257536 As_list Bs_list 227) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_228 : checkTree (sliceBlockZip 8257536 As_list Bs_list 228) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_229 : checkTree (sliceBlockZip 8257536 As_list Bs_list 229) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_230 : checkTree (sliceBlockZip 8257536 As_list Bs_list 230) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_32 : ∀ t, 224 ≤ t → t < 231 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 224 ∨ t = 225 ∨ t = 226 ∨ t = 227 ∨ t = 228 ∨ t = 229 ∨ t = 230 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 224 rfl slice_224
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 225 rfl slice_225
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 226 rfl slice_226
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 227 rfl slice_227
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 228 rfl slice_228
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 229 rfl slice_229
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 230 rfl slice_230

end Erdos36UpperBound.DirectCert

end
