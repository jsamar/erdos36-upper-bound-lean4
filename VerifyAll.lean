import Challenge
import Solution

open Erdos36UB

example : ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 2, OverlapInt f x ≤ ubExact :=
  _root_.erdos_36_upper_exact_Icc

example : ∃ f : ℝ → ℝ, IsValidWitness f ∧ ∀ x ∈ Set.Icc (-2 : ℝ) 2, OverlapInt f x < ubDecimal :=
  _root_.erdos_36_upper_decimal_Icc

#print axioms _root_.erdos_36_upper_exact
#print axioms _root_.erdos_36_upper_decimal
#print axioms _root_.erdos_36_upper_exact_Icc
#print axioms _root_.erdos_36_upper_decimal_Icc
