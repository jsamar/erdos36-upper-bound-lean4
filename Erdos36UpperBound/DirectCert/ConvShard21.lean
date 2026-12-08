import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_147 : checkTree (sliceBlockZip 8257536 As_list Bs_list 147) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_148 : checkTree (sliceBlockZip 8257536 As_list Bs_list 148) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_149 : checkTree (sliceBlockZip 8257536 As_list Bs_list 149) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_150 : checkTree (sliceBlockZip 8257536 As_list Bs_list 150) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_151 : checkTree (sliceBlockZip 8257536 As_list Bs_list 151) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_152 : checkTree (sliceBlockZip 8257536 As_list Bs_list 152) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_153 : checkTree (sliceBlockZip 8257536 As_list Bs_list 153) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_21 : ∀ t, 147 ≤ t → t < 154 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 147 ∨ t = 148 ∨ t = 149 ∨ t = 150 ∨ t = 151 ∨ t = 152 ∨ t = 153 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 147 rfl slice_147
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 148 rfl slice_148
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 149 rfl slice_149
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 150 rfl slice_150
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 151 rfl slice_151
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 152 rfl slice_152
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 153 rfl slice_153

end Erdos36UpperBound.DirectCert
