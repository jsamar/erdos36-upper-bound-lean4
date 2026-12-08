module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard27

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_196 : checkTree (sliceBlockZip 8257536 As_list Bs_list 196) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_197 : checkTree (sliceBlockZip 8257536 As_list Bs_list 197) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_198 : checkTree (sliceBlockZip 8257536 As_list Bs_list 198) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_199 : checkTree (sliceBlockZip 8257536 As_list Bs_list 199) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_200 : checkTree (sliceBlockZip 8257536 As_list Bs_list 200) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_201 : checkTree (sliceBlockZip 8257536 As_list Bs_list 201) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_202 : checkTree (sliceBlockZip 8257536 As_list Bs_list 202) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_28 : ∀ t, 196 ≤ t → t < 203 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 196 ∨ t = 197 ∨ t = 198 ∨ t = 199 ∨ t = 200 ∨ t = 201 ∨ t = 202 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 196 rfl slice_196
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 197 rfl slice_197
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 198 rfl slice_198
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 199 rfl slice_199
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 200 rfl slice_200
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 201 rfl slice_201
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 202 rfl slice_202

end Erdos36UpperBound.DirectCert

end
