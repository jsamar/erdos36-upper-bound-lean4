module

public import Erdos36UpperBound.DirectCert.ConvShard15a
public import Erdos36UpperBound.DirectCert.ConvShard15b

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct

theorem conv_shard_15 : ∀ t, 105 ≤ t → t < 112 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  by_cases h : t < 109
  · exact conv_shard_15a t hlo h
  · exact conv_shard_15b t (by omega) hhi

end Erdos36UpperBound.DirectCert

end
