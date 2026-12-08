module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard16a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_116 : checkTree (sliceBlockZip 8257536 As_list Bs_list 116) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_117 : checkTree (sliceBlockZip 8257536 As_list Bs_list 117) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_118 : checkTree (sliceBlockZip 8257536 As_list Bs_list 118) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_16b : ∀ t, 116 ≤ t → t < 119 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 116 ∨ t = 117 ∨ t = 118 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 116 rfl slice_116
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 117 rfl slice_117
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 118 rfl slice_118

end Erdos36UpperBound.DirectCert

end
