import Erdos36UpperBound.DirectConvFast
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_035 : checkTree (sliceBlockFast 8257536 As_list Bs_list 35) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_036 : checkTree (sliceBlockFast 8257536 As_list Bs_list 36) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_037 : checkTree (sliceBlockFast 8257536 As_list Bs_list 37) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_038 : checkTree (sliceBlockFast 8257536 As_list Bs_list 38) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_039 : checkTree (sliceBlockFast 8257536 As_list Bs_list 39) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_040 : checkTree (sliceBlockFast 8257536 As_list Bs_list 40) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_041 : checkTree (sliceBlockFast 8257536 As_list Bs_list 41) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_05 : ∀ t, 35 ≤ t → t < 42 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 35 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 39 ∨ t = 40 ∨ t = 41 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 35 rfl slice_035
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 36 rfl slice_036
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 37 rfl slice_037
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 38 rfl slice_038
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 39 rfl slice_039
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 40 rfl slice_040
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 41 rfl slice_041

end Erdos36UpperBound.DirectCert
