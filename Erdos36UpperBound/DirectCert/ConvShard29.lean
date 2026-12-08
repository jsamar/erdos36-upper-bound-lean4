module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard28

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_203 : checkTree (sliceBlockZip 8257536 As_list Bs_list 203) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_204 : checkTree (sliceBlockZip 8257536 As_list Bs_list 204) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_205 : checkTree (sliceBlockZip 8257536 As_list Bs_list 205) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_206 : checkTree (sliceBlockZip 8257536 As_list Bs_list 206) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_207 : checkTree (sliceBlockZip 8257536 As_list Bs_list 207) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_208 : checkTree (sliceBlockZip 8257536 As_list Bs_list 208) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_209 : checkTree (sliceBlockZip 8257536 As_list Bs_list 209) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_29 : ∀ t, 203 ≤ t → t < 210 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 203 ∨ t = 204 ∨ t = 205 ∨ t = 206 ∨ t = 207 ∨ t = 208 ∨ t = 209 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 203 rfl slice_203
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 204 rfl slice_204
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 205 rfl slice_205
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 206 rfl slice_206
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 207 rfl slice_207
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 208 rfl slice_208
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 209 rfl slice_209

end Erdos36UpperBound.DirectCert

end
