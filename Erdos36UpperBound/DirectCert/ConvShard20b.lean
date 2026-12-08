module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard20a

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_144 : checkTree (sliceBlockZip 8257536 As_list Bs_list 144) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_145 : checkTree (sliceBlockZip 8257536 As_list Bs_list 145) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_146 : checkTree (sliceBlockZip 8257536 As_list Bs_list 146) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_20b : ∀ t, 144 ≤ t → t < 147 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 144 ∨ t = 145 ∨ t = 146 := by omega
  rcases ht with rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 144 rfl slice_144
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 145 rfl slice_145
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 146 rfl slice_146

end Erdos36UpperBound.DirectCert

end
