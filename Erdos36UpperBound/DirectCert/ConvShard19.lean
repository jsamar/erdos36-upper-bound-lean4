module

public import Erdos36UpperBound.DirectCert.ConvShard19a
public import Erdos36UpperBound.DirectCert.ConvShard19b

@[expose] public section

namespace Erdos36UpperBound.DirectCert
open Erdos36UpperBound Erdos36UpperBound.Direct

theorem conv_shard_19 : ∀ t, 133 ≤ t → t < 140 →
    checkTree (sliceBlock (2 ^ (b_bits * 2 ^ d_depth)) As_list Bs_list t) b_bits T_max_val d_depth = true := by
  intro t hlo hhi
  by_cases h : t < 137
  · exact conv_shard_19a t hlo h
  · exact conv_shard_19b t (by omega) hhi

end Erdos36UpperBound.DirectCert

end
