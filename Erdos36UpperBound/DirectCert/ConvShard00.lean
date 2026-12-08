module

public import Erdos36UpperBound.DirectConvZip
public import Erdos36UpperBound.DirectData.All
public import Erdos36UpperBound.DirectCert.PairAll

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

theorem slice_000 : checkTree (sliceBlockZip 8257536 As_list Bs_list 0) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_001 : checkTree (sliceBlockZip 8257536 As_list Bs_list 1) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_002 : checkTree (sliceBlockZip 8257536 As_list Bs_list 2) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_003 : checkTree (sliceBlockZip 8257536 As_list Bs_list 3) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_004 : checkTree (sliceBlockZip 8257536 As_list Bs_list 4) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_005 : checkTree (sliceBlockZip 8257536 As_list Bs_list 5) b_bits T_max_val d_depth = true := by decide +kernel
theorem slice_006 : checkTree (sliceBlockZip 8257536 As_list Bs_list 6) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_00 : ∀ t, 0 ≤ t → t < 7 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 0 rfl slice_000
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 1 rfl slice_001
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 2 rfl slice_002
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 3 rfl slice_003
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 4 rfl slice_004
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 5 rfl slice_005
  · exact checkSliceZip_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 6 rfl slice_006

end Erdos36UpperBound.DirectCert

end
