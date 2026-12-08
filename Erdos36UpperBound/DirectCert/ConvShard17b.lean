module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard17a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_123 : checkTree (sliceBlockZip 8257536 As_list Bs_list 123) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_124 : checkTree (sliceBlockZip 8257536 As_list Bs_list 124) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_125 : checkTree (sliceBlockZip 8257536 As_list Bs_list 125) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_17b : ∀ t, 123 ≤ t → t < 126 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 123 ∨ t = 124 ∨ t = 125 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 123 rfl slice_123
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 124 rfl slice_124
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 125 rfl slice_125

end Erdos36UpperBound.DirectCert

end
