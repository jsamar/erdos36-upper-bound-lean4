module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard26a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_186 : checkTree (sliceBlockZip 8257536 As_list Bs_list 186) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_187 : checkTree (sliceBlockZip 8257536 As_list Bs_list 187) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_188 : checkTree (sliceBlockZip 8257536 As_list Bs_list 188) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_26b : ∀ t, 186 ≤ t → t < 189 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 186 ∨ t = 187 ∨ t = 188 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 186 rfl slice_186
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 187 rfl slice_187
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 188 rfl slice_188

end Erdos36UpperBound.DirectCert

end
