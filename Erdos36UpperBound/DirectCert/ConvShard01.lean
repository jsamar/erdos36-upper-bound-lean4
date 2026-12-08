import Erdos36UpperBound.DirectConvFast
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_007 : checkTree (sliceBlockFast 8257536 As_list Bs_list 7) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_008 : checkTree (sliceBlockFast 8257536 As_list Bs_list 8) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_009 : checkTree (sliceBlockFast 8257536 As_list Bs_list 9) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_010 : checkTree (sliceBlockFast 8257536 As_list Bs_list 10) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_011 : checkTree (sliceBlockFast 8257536 As_list Bs_list 11) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_012 : checkTree (sliceBlockFast 8257536 As_list Bs_list 12) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_013 : checkTree (sliceBlockFast 8257536 As_list Bs_list 13) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_01 : ∀ t, 7 ≤ t → t < 14 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 7 rfl slice_007
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 8 rfl slice_008
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 9 rfl slice_009
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 10 rfl slice_010
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 11 rfl slice_011
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 12 rfl slice_012
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 13 rfl slice_013

end Erdos36UpperBound.DirectCert
