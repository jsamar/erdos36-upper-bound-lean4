module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard33

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_238 : checkTree (sliceBlockZip 8257536 As_list Bs_list 238) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_239 : checkTree (sliceBlockZip 8257536 As_list Bs_list 239) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_240 : checkTree (sliceBlockZip 8257536 As_list Bs_list 240) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_241 : checkTree (sliceBlockZip 8257536 As_list Bs_list 241) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_242 : checkTree (sliceBlockZip 8257536 As_list Bs_list 242) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_243 : checkTree (sliceBlockZip 8257536 As_list Bs_list 243) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_244 : checkTree (sliceBlockZip 8257536 As_list Bs_list 244) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_34 : ∀ t, 238 ≤ t → t < 245 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 238 ∨ t = 239 ∨ t = 240 ∨ t = 241 ∨ t = 242 ∨ t = 243 ∨ t = 244 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 238 rfl slice_238
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 239 rfl slice_239
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 240 rfl slice_240
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 241 rfl slice_241
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 242 rfl slice_242
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 243 rfl slice_243
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 244 rfl slice_244

end Erdos36UpperBound.DirectCert

end
