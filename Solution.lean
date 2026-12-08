module

public import Erdos36UpperBound

@[expose] public section

namespace Erdos36UB

open Erdos36UpperBound Erdos36UpperBound.Direct Set

theorem erdos_36_upper_exact_all :
    ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x : ℝ, OverlapInt f x ≤ ubExact := by
  let q : Fin N_cells → Nat := fun i => limb (2 ^ b_bits) (polyEval (2 ^ (b_bits * 2 ^ d_depth)) As_list) i.val
  refine ⟨stepFun N_cells D_scale q, master_9p6m.1, ?_⟩
  intro x
  have h := master_9p6m.2 x
  have heq : (2 * (T_max_val : ℝ)) / ((N_cells : ℝ) * (D_scale : ℝ) ^ 2) = ubExact := by
    unfold ubExact T_max_val N_cells D_scale
    norm_num
  linarith

theorem erdos_36_upper_exact :
    ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x ∈ Icc (-2 : ℝ) 2, OverlapInt f x ≤ ubExact := by
  rcases erdos_36_upper_exact_all with ⟨f, hf, hle⟩
  exact ⟨f, hf, fun x _ => hle x⟩

theorem erdos_36_upper_decimal :
    ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x ∈ Icc (-2 : ℝ) 2, OverlapInt f x < ubDecimal := by
  rcases erdos_36_upper_exact_all with ⟨f, hf, hle⟩
  refine ⟨f, hf, fun x _ => lt_of_le_of_lt (hle x) ?_⟩
  unfold ubExact ubDecimal
  norm_num

end Erdos36UB

end
