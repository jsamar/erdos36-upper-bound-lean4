module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.ConvShard26

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_189 : checkTree (sliceBlockZip 8257536 As_list Bs_list 189) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_190 : checkTree (sliceBlockZip 8257536 As_list Bs_list 190) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_191 : checkTree (sliceBlockZip 8257536 As_list Bs_list 191) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_192 : checkTree (sliceBlockZip 8257536 As_list Bs_list 192) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_27a : ∀ t, 189 ≤ t → t < 193 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 189 ∨ t = 190 ∨ t = 191 ∨ t = 192 := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 189 rfl slice_189
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 190 rfl slice_190
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 191 rfl slice_191
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 192 rfl slice_192

end Erdos36UpperBound.DirectCert

end
