module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard25a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_179 : checkTree (sliceBlockZip 8257536 As_list Bs_list 179) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_180 : checkTree (sliceBlockZip 8257536 As_list Bs_list 180) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_181 : checkTree (sliceBlockZip 8257536 As_list Bs_list 181) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_25b : ∀ t, 179 ≤ t → t < 182 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 179 ∨ t = 180 ∨ t = 181 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 179 rfl slice_179
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 180 rfl slice_180
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 181 rfl slice_181

end Erdos36UpperBound.DirectCert

end
