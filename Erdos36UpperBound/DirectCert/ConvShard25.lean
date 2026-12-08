import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_175 : checkTree (sliceBlockZip 8257536 As_list Bs_list 175) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_176 : checkTree (sliceBlockZip 8257536 As_list Bs_list 176) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_177 : checkTree (sliceBlockZip 8257536 As_list Bs_list 177) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_178 : checkTree (sliceBlockZip 8257536 As_list Bs_list 178) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_179 : checkTree (sliceBlockZip 8257536 As_list Bs_list 179) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_180 : checkTree (sliceBlockZip 8257536 As_list Bs_list 180) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_181 : checkTree (sliceBlockZip 8257536 As_list Bs_list 181) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_25 : ∀ t, 175 ≤ t → t < 182 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 175 ∨ t = 176 ∨ t = 177 ∨ t = 178 ∨ t = 179 ∨ t = 180 ∨ t = 181 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 175 rfl slice_175
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 176 rfl slice_176
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 177 rfl slice_177
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 178 rfl slice_178
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 179 rfl slice_179
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 180 rfl slice_180
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 181 rfl slice_181

end Erdos36UpperBound.DirectCert
