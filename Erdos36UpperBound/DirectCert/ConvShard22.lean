module

public import Erdos36UpperBound.DirectCert.ConvShard22a
public import Erdos36UpperBound.DirectCert.ConvShard22b

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct

theorem conv_shard_22 : ∀ t, 154 ≤ t → t < 161 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  by_cases h : t < 158
  · exact conv_shard_22a t hlo h
  · exact conv_shard_22b t (by omega) hhi

end Erdos36UpperBound.DirectCert

end
