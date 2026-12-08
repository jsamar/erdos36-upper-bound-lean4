module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard19a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_137 : checkTree (sliceBlockZip 8257536 As_list Bs_list 137) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_138 : checkTree (sliceBlockZip 8257536 As_list Bs_list 138) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_139 : checkTree (sliceBlockZip 8257536 As_list Bs_list 139) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_19b : ∀ t, 137 ≤ t → t < 140 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 137 ∨ t = 138 ∨ t = 139 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 137 rfl slice_137
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 138 rfl slice_138
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 139 rfl slice_139

end Erdos36UpperBound.DirectCert

end
