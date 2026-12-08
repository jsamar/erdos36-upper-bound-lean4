module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard24a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_172 : checkTree (sliceBlockZip 8257536 As_list Bs_list 172) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_173 : checkTree (sliceBlockZip 8257536 As_list Bs_list 173) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_174 : checkTree (sliceBlockZip 8257536 As_list Bs_list 174) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_24b : ∀ t, 172 ≤ t → t < 175 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 172 ∨ t = 173 ∨ t = 174 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 172 rfl slice_172
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 173 rfl slice_173
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 174 rfl slice_174

end Erdos36UpperBound.DirectCert

end
