import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_119 : checkTree (sliceBlockZip 8257536 As_list Bs_list 119) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_120 : checkTree (sliceBlockZip 8257536 As_list Bs_list 120) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_121 : checkTree (sliceBlockZip 8257536 As_list Bs_list 121) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_122 : checkTree (sliceBlockZip 8257536 As_list Bs_list 122) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_123 : checkTree (sliceBlockZip 8257536 As_list Bs_list 123) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_124 : checkTree (sliceBlockZip 8257536 As_list Bs_list 124) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_125 : checkTree (sliceBlockZip 8257536 As_list Bs_list 125) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_17 : ∀ t, 119 ≤ t → t < 126 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 119 ∨ t = 120 ∨ t = 121 ∨ t = 122 ∨ t = 123 ∨ t = 124 ∨ t = 125 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 119 rfl slice_119
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 120 rfl slice_120
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 121 rfl slice_121
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 122 rfl slice_122
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 123 rfl slice_123
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 124 rfl slice_124
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 125 rfl slice_125

end Erdos36UpperBound.DirectCert
