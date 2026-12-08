import Erdos36UpperBound.DirectConvZip
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_112 : checkTree (sliceBlockZip 8257536 As_list Bs_list 112) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_113 : checkTree (sliceBlockZip 8257536 As_list Bs_list 113) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_114 : checkTree (sliceBlockZip 8257536 As_list Bs_list 114) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_115 : checkTree (sliceBlockZip 8257536 As_list Bs_list 115) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_116 : checkTree (sliceBlockZip 8257536 As_list Bs_list 116) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_117 : checkTree (sliceBlockZip 8257536 As_list Bs_list 117) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_118 : checkTree (sliceBlockZip 8257536 As_list Bs_list 118) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_16 : ∀ t, 112 ≤ t → t < 119 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 112 ∨ t = 113 ∨ t = 114 ∨ t = 115 ∨ t = 116 ∨ t = 117 ∨ t = 118 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 112 rfl slice_112
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 113 rfl slice_113
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 114 rfl slice_114
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 115 rfl slice_115
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 116 rfl slice_116
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 117 rfl slice_117
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 118 rfl slice_118

end Erdos36UpperBound.DirectCert
