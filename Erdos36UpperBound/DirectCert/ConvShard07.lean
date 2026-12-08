import Erdos36UpperBound.DirectConvFast
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_049 : checkTree (sliceBlockFast 8257536 As_list Bs_list 49) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_050 : checkTree (sliceBlockFast 8257536 As_list Bs_list 50) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_051 : checkTree (sliceBlockFast 8257536 As_list Bs_list 51) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_052 : checkTree (sliceBlockFast 8257536 As_list Bs_list 52) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_053 : checkTree (sliceBlockFast 8257536 As_list Bs_list 53) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_054 : checkTree (sliceBlockFast 8257536 As_list Bs_list 54) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_055 : checkTree (sliceBlockFast 8257536 As_list Bs_list 55) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_07 : ∀ t, 49 ≤ t → t < 56 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 49 ∨ t = 50 ∨ t = 51 ∨ t = 52 ∨ t = 53 ∨ t = 54 ∨ t = 55 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 49 rfl slice_049
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 50 rfl slice_050
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 51 rfl slice_051
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 52 rfl slice_052
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 53 rfl slice_053
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 54 rfl slice_054
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 55 rfl slice_055

end Erdos36UpperBound.DirectCert
