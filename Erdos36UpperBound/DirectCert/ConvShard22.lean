import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_154 : checkTree (sliceBlockZip 8257536 As_list Bs_list 154) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_155 : checkTree (sliceBlockZip 8257536 As_list Bs_list 155) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_156 : checkTree (sliceBlockZip 8257536 As_list Bs_list 156) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_157 : checkTree (sliceBlockZip 8257536 As_list Bs_list 157) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_158 : checkTree (sliceBlockZip 8257536 As_list Bs_list 158) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_159 : checkTree (sliceBlockZip 8257536 As_list Bs_list 159) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_160 : checkTree (sliceBlockZip 8257536 As_list Bs_list 160) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_22 : ∀ t, 154 ≤ t → t < 161 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 154 ∨ t = 155 ∨ t = 156 ∨ t = 157 ∨ t = 158 ∨ t = 159 ∨ t = 160 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 154 rfl slice_154
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 155 rfl slice_155
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 156 rfl slice_156
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 157 rfl slice_157
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 158 rfl slice_158
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 159 rfl slice_159
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 160 rfl slice_160

end Erdos36UpperBound.DirectCert
