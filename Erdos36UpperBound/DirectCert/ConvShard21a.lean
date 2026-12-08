module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard20

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_147 : checkTree (sliceBlockZip 8257536 As_list Bs_list 147) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_148 : checkTree (sliceBlockZip 8257536 As_list Bs_list 148) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_149 : checkTree (sliceBlockZip 8257536 As_list Bs_list 149) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_150 : checkTree (sliceBlockZip 8257536 As_list Bs_list 150) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_21a : ∀ t, 147 ≤ t → t < 151 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 147 ∨ t = 148 ∨ t = 149 ∨ t = 150 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 147 rfl slice_147
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 148 rfl slice_148
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 149 rfl slice_149
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 150 rfl slice_150

end Erdos36UpperBound.DirectCert

end
