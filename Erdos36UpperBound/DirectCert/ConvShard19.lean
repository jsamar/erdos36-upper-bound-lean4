import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_133 : checkTree (sliceBlockZip 8257536 As_list Bs_list 133) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_134 : checkTree (sliceBlockZip 8257536 As_list Bs_list 134) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_135 : checkTree (sliceBlockZip 8257536 As_list Bs_list 135) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_136 : checkTree (sliceBlockZip 8257536 As_list Bs_list 136) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_137 : checkTree (sliceBlockZip 8257536 As_list Bs_list 137) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_138 : checkTree (sliceBlockZip 8257536 As_list Bs_list 138) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_139 : checkTree (sliceBlockZip 8257536 As_list Bs_list 139) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_19 : ∀ t, 133 ≤ t → t < 140 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 133 ∨ t = 134 ∨ t = 135 ∨ t = 136 ∨ t = 137 ∨ t = 138 ∨ t = 139 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 133 rfl slice_133
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 134 rfl slice_134
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 135 rfl slice_135
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 136 rfl slice_136
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 137 rfl slice_137
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 138 rfl slice_138
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 139 rfl slice_139

end Erdos36UpperBound.DirectCert
