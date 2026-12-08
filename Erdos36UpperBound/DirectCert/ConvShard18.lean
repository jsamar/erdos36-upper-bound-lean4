import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_126 : checkTree (sliceBlockZip 8257536 As_list Bs_list 126) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_127 : checkTree (sliceBlockZip 8257536 As_list Bs_list 127) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_128 : checkTree (sliceBlockZip 8257536 As_list Bs_list 128) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_129 : checkTree (sliceBlockZip 8257536 As_list Bs_list 129) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_130 : checkTree (sliceBlockZip 8257536 As_list Bs_list 130) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_131 : checkTree (sliceBlockZip 8257536 As_list Bs_list 131) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_132 : checkTree (sliceBlockZip 8257536 As_list Bs_list 132) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_18 : ∀ t, 126 ≤ t → t < 133 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 126 ∨ t = 127 ∨ t = 128 ∨ t = 129 ∨ t = 130 ∨ t = 131 ∨ t = 132 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 126 rfl slice_126
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 127 rfl slice_127
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 128 rfl slice_128
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 129 rfl slice_129
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 130 rfl slice_130
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 131 rfl slice_131
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 132 rfl slice_132

end Erdos36UpperBound.DirectCert
