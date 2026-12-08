import Erdos36UpperBound.DirectConvFast
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_021 : checkTree (sliceBlockFast 8257536 As_list Bs_list 21) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_022 : checkTree (sliceBlockFast 8257536 As_list Bs_list 22) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_023 : checkTree (sliceBlockFast 8257536 As_list Bs_list 23) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_024 : checkTree (sliceBlockFast 8257536 As_list Bs_list 24) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_025 : checkTree (sliceBlockFast 8257536 As_list Bs_list 25) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_026 : checkTree (sliceBlockFast 8257536 As_list Bs_list 26) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_027 : checkTree (sliceBlockFast 8257536 As_list Bs_list 27) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_03 : ∀ t, 21 ≤ t → t < 28 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 21 rfl slice_021
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 22 rfl slice_022
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 23 rfl slice_023
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 24 rfl slice_024
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 25 rfl slice_025
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 26 rfl slice_026
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 27 rfl slice_027

end Erdos36UpperBound.DirectCert
