module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard29

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_210 : checkTree (sliceBlockZip 8257536 As_list Bs_list 210) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_211 : checkTree (sliceBlockZip 8257536 As_list Bs_list 211) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_212 : checkTree (sliceBlockZip 8257536 As_list Bs_list 212) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_213 : checkTree (sliceBlockZip 8257536 As_list Bs_list 213) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_214 : checkTree (sliceBlockZip 8257536 As_list Bs_list 214) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_215 : checkTree (sliceBlockZip 8257536 As_list Bs_list 215) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_216 : checkTree (sliceBlockZip 8257536 As_list Bs_list 216) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_30 : ∀ t, 210 ≤ t → t < 217 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 210 ∨ t = 211 ∨ t = 212 ∨ t = 213 ∨ t = 214 ∨ t = 215 ∨ t = 216 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 210 rfl slice_210
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 211 rfl slice_211
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 212 rfl slice_212
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 213 rfl slice_213
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 214 rfl slice_214
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 215 rfl slice_215
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 216 rfl slice_216

end Erdos36UpperBound.DirectCert

end
