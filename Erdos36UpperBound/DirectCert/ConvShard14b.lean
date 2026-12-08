module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard14a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_102 : checkTree (sliceBlockZip 8257536 As_list Bs_list 102) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_103 : checkTree (sliceBlockZip 8257536 As_list Bs_list 103) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_104 : checkTree (sliceBlockZip 8257536 As_list Bs_list 104) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_14b : ∀ t, 102 ≤ t → t < 105 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 102 ∨ t = 103 ∨ t = 104 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 102 rfl slice_102
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 103 rfl slice_103
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 104 rfl slice_104

end Erdos36UpperBound.DirectCert

end
