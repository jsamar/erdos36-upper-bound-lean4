module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard13a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_095 : checkTree (sliceBlockZip 8257536 As_list Bs_list 95) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_096 : checkTree (sliceBlockZip 8257536 As_list Bs_list 96) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_097 : checkTree (sliceBlockZip 8257536 As_list Bs_list 97) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_13b : ∀ t, 95 ≤ t → t < 98 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 95 ∨ t = 96 ∨ t = 97 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 95 rfl slice_095
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 96 rfl slice_096
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 97 rfl slice_097

end Erdos36UpperBound.DirectCert

end
