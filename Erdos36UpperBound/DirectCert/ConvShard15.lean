module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard14

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_105 : checkTree (sliceBlockZip 8257536 As_list Bs_list 105) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_106 : checkTree (sliceBlockZip 8257536 As_list Bs_list 106) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_107 : checkTree (sliceBlockZip 8257536 As_list Bs_list 107) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_108 : checkTree (sliceBlockZip 8257536 As_list Bs_list 108) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_109 : checkTree (sliceBlockZip 8257536 As_list Bs_list 109) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_110 : checkTree (sliceBlockZip 8257536 As_list Bs_list 110) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_111 : checkTree (sliceBlockZip 8257536 As_list Bs_list 111) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_15 : ∀ t, 105 ≤ t → t < 112 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 105 ∨ t = 106 ∨ t = 107 ∨ t = 108 ∨ t = 109 ∨ t = 110 ∨ t = 111 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 105 rfl slice_105
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 106 rfl slice_106
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 107 rfl slice_107
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 108 rfl slice_108
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 109 rfl slice_109
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 110 rfl slice_110
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 111 rfl slice_111

end Erdos36UpperBound.DirectCert

end
