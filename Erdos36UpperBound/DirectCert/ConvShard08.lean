import Erdos36UpperBound.DirectConvFast
import Erdos36UpperBound.DirectData.All

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct
set_option maxHeartbeats 0

private theorem slice_056 : checkTree (sliceBlockFast 8257536 As_list Bs_list 56) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_057 : checkTree (sliceBlockFast 8257536 As_list Bs_list 57) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_058 : checkTree (sliceBlockFast 8257536 As_list Bs_list 58) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_059 : checkTree (sliceBlockFast 8257536 As_list Bs_list 59) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_060 : checkTree (sliceBlockFast 8257536 As_list Bs_list 60) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_061 : checkTree (sliceBlockFast 8257536 As_list Bs_list 61) b_bits T_max_val d_depth = true := by decide +kernel
private theorem slice_062 : checkTree (sliceBlockFast 8257536 As_list Bs_list 62) b_bits T_max_val d_depth = true := by decide +kernel

theorem conv_shard_08 : ∀ t, 56 ≤ t → t < 63 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  have ht : t = 56 ∨ t = 57 ∨ t = 58 ∨ t = 59 ∨ t = 60 ∨ t = 61 ∨ t = 62 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 56 rfl slice_056
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 57 rfl slice_057
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 58 rfl slice_058
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 59 rfl slice_059
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 60 rfl slice_060
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 61 rfl slice_061
  · exact checkSliceFast_sound 8257536 b_bits T_max_val d_depth As_list Bs_list 62 rfl slice_062

end Erdos36UpperBound.DirectCert
