module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard17

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_126 : checkTree (sliceBlockZip 8257536 As_list Bs_list 126) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_127 : checkTree (sliceBlockZip 8257536 As_list Bs_list 127) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_128 : checkTree (sliceBlockZip 8257536 As_list Bs_list 128) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_129 : checkTree (sliceBlockZip 8257536 As_list Bs_list 129) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_18a : ∀ t, 126 ≤ t → t < 130 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 126 ∨ t = 127 ∨ t = 128 ∨ t = 129 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 126 rfl slice_126
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 127 rfl slice_127
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 128 rfl slice_128
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 129 rfl slice_129

end Erdos36UpperBound.DirectCert

end
