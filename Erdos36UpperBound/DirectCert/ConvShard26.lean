module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard25

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_182 : checkTree (sliceBlockZip 8257536 As_list Bs_list 182) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_183 : checkTree (sliceBlockZip 8257536 As_list Bs_list 183) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_184 : checkTree (sliceBlockZip 8257536 As_list Bs_list 184) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_185 : checkTree (sliceBlockZip 8257536 As_list Bs_list 185) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_186 : checkTree (sliceBlockZip 8257536 As_list Bs_list 186) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_187 : checkTree (sliceBlockZip 8257536 As_list Bs_list 187) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_188 : checkTree (sliceBlockZip 8257536 As_list Bs_list 188) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_26 : ∀ t, 182 ≤ t → t < 189 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 182 ∨ t = 183 ∨ t = 184 ∨ t = 185 ∨ t = 186 ∨ t = 187 ∨ t = 188 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 182 rfl slice_182
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 183 rfl slice_183
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 184 rfl slice_184
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 185 rfl slice_185
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 186 rfl slice_186
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 187 rfl slice_187
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 188 rfl slice_188

end Erdos36UpperBound.DirectCert

end
