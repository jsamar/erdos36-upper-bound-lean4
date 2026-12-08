module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard22a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_158 : checkTree (sliceBlockZip 8257536 As_list Bs_list 158) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_159 : checkTree (sliceBlockZip 8257536 As_list Bs_list 159) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_160 : checkTree (sliceBlockZip 8257536 As_list Bs_list 160) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_22b : ∀ t, 158 ≤ t → t < 161 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 158 ∨ t = 159 ∨ t = 160 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 158 rfl slice_158
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 159 rfl slice_159
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 160 rfl slice_160

end Erdos36UpperBound.DirectCert

end
