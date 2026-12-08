module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard12a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_088 : checkTree (sliceBlockZip 8257536 As_list Bs_list 88) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_089 : checkTree (sliceBlockZip 8257536 As_list Bs_list 89) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_090 : checkTree (sliceBlockZip 8257536 As_list Bs_list 90) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_12b : ∀ t, 88 ≤ t → t < 91 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 88 ∨ t = 89 ∨ t = 90 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 88 rfl slice_088
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 89 rfl slice_089
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 90 rfl slice_090

end Erdos36UpperBound.DirectCert

end
