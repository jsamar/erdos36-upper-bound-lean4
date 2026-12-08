import Erdos36UpperBound.DirectConvFast
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_042 : checkTree (sliceBlockFast 8257536 As_list Bs_list 42) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_043 : checkTree (sliceBlockFast 8257536 As_list Bs_list 43) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_044 : checkTree (sliceBlockFast 8257536 As_list Bs_list 44) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_045 : checkTree (sliceBlockFast 8257536 As_list Bs_list 45) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_046 : checkTree (sliceBlockFast 8257536 As_list Bs_list 46) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_047 : checkTree (sliceBlockFast 8257536 As_list Bs_list 47) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_048 : checkTree (sliceBlockFast 8257536 As_list Bs_list 48) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_06 : ∀ t, 42 ≤ t → t < 49 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 42 ∨ t = 43 ∨ t = 44 ∨ t = 45 ∨ t = 46 ∨ t = 47 ∨ t = 48 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 42 rfl slice_042
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 43 rfl slice_043
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 44 rfl slice_044
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 45 rfl slice_045
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 46 rfl slice_046
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 47 rfl slice_047
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 48 rfl slice_048

end Erdos36UpperBound.DirectCert
