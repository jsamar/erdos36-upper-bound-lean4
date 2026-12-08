module

public import Erdos36UpperBound.DirectCert.PairAll
public import Erdos36UpperBound.DirectCert.ConvAll

@[expose] public section

namespace Erdos36UpperBound
open Erdos36UB Erdos36UpperBound.Direct Erdos36UpperBound.DirectCert
set_option maxRecDepth 4096

theorem master_9p6m :
    let q : Fin N_cells → Nat := fun i => limb (2 ^ b_bits) (polyEval (2 ^ (b_bits * 2 ^ d_depth)) As_list) i.val
    IsValidWitness (stepFun N_cells D_scale q) ∧
    ∀ x : ℝ, OverlapInt (stepFun N_cells D_scale q) x ≤ (2 * (T_max_val : ℝ)) / ((N_cells : ℝ) * (D_scale : ℝ) ^ 2) := by
  have hsum_eq : 2 * Ss_list.sum = R_blocks * 2 ^ d_depth * D_scale := by decide +kernel
  exact master_direct_certificate
    b_bits d_depth R_blocks D_scale T_max_val
    (by decide) (by decide) (by decide) (by decide)
    As_list Bs_list Ss_list
    As_list_len Bs_list_len Ss_list_len
    all_pairs_ok hsum_eq all_slices_ok

end Erdos36UpperBound

end
