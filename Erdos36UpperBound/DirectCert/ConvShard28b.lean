module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard28a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_200 : checkTree (sliceBlockZip 8257536 As_list Bs_list 200) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_201 : checkTree (sliceBlockZip 8257536 As_list Bs_list 201) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_202 : checkTree (sliceBlockZip 8257536 As_list Bs_list 202) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_28b : ∀ t, 200 ≤ t → t < 203 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 200 ∨ t = 201 ∨ t = 202 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 200 rfl slice_200
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 201 rfl slice_201
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 202 rfl slice_202

end Erdos36UpperBound.DirectCert

end
