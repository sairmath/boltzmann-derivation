module

public import Boltzmann.HardSphere.Proposition72FiniteCodeCarrier

/-!
# Finite union of the exact original numerical profiles

The total atom number and Definition-7.1 budget constrain the original
per-layer atom, recollision and crossing counts together with the initial
support. All profile coordinates are retained. Their full carrier is
finite by an explicit bounded-coordinate injection, with a bound that
also includes zero counts and arbitrarily many empty layers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
noncomputable section

/-- The exact original numerical sums, including the initial support once. -/
abbrev Proposition72NumericalProfile (Index : Type*) [Fintype Index] (totalAtoms rho : ℕ) :=
  {profile : (Index → ℕ) × (Index → ℕ) × (Index → ℕ) × ℕ //
    (∑ k, profile.1 k) = totalAtoms ∧
      profile.2.2.2 + (∑ k, profile.2.1 k) + (∑ k, profile.2.2.1 k) = rho}

namespace Proposition72NumericalProfile

variable {Index : Type*} [Fintype Index] {totalAtoms rho : ℕ}

abbrev atoms (profile : Proposition72NumericalProfile Index totalAtoms rho) := profile.1.1
abbrev extras (profile : Proposition72NumericalProfile Index totalAtoms rho) := profile.1.2.1
abbrev roots (profile : Proposition72NumericalProfile Index totalAtoms rho) := profile.1.2.2.1
abbrev initial (profile : Proposition72NumericalProfile Index totalAtoms rho) := profile.1.2.2.2

/-- Each original atom coordinate is bounded by the fixed total. -/
theorem atoms_le (profile : Proposition72NumericalProfile Index totalAtoms rho) (k : Index) :
    profile.atoms k ≤ totalAtoms := by
  have bound := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Index)) => Nat.zero_le (profile.atoms j))
    (Finset.mem_univ k)
  exact bound.trans_eq profile.2.1

/-- All recollision coordinates together fit the original rho budget. -/
theorem extras_sum_le (profile : Proposition72NumericalProfile Index totalAtoms rho) :
    (∑ k, profile.extras k) ≤ rho := by
  have accounting := profile.2.2
  change profile.initial + (∑ k, profile.extras k) + (∑ k, profile.roots k) = rho at accounting
  omega

/-- All crossing coordinates together fit the original rho budget. -/
theorem roots_sum_le (profile : Proposition72NumericalProfile Index totalAtoms rho) :
    (∑ k, profile.roots k) ≤ rho := by
  have accounting := profile.2.2
  change profile.initial + (∑ k, profile.extras k) + (∑ k, profile.roots k) = rho at accounting
  omega

/-- The original initial-support coordinate fits the same budget. -/
theorem initial_le (profile : Proposition72NumericalProfile Index totalAtoms rho) :
    profile.initial ≤ rho := by
  have accounting := profile.2.2
  change profile.initial + (∑ k, profile.extras k) + (∑ k, profile.roots k) = rho at accounting
  omega

/-- Each recollision coordinate fits the original budget. -/
theorem extras_le (profile : Proposition72NumericalProfile Index totalAtoms rho) (k : Index) :
    profile.extras k ≤ rho :=
  (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Index)) => Nat.zero_le (profile.extras j))
    (Finset.mem_univ k)).trans profile.extras_sum_le

/-- Each crossing coordinate fits the original budget. -/
theorem roots_le (profile : Proposition72NumericalProfile Index totalAtoms rho) (k : Index) :
    profile.roots k ≤ rho :=
  (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Index)) => Nat.zero_le (profile.roots j))
    (Finset.mem_univ k)).trans profile.roots_sum_le

private def boundedCoordinates (profile : Proposition72NumericalProfile Index totalAtoms rho) :
    (Index → Fin (totalAtoms + 1)) × (Index → Fin (rho + 1)) ×
      (Index → Fin (rho + 1)) × Fin (rho + 1) :=
  ⟨fun k => ⟨profile.atoms k, Nat.lt_succ_of_le (profile.atoms_le k)⟩,
   fun k => ⟨profile.extras k, Nat.lt_succ_of_le (profile.extras_le k)⟩,
   fun k => ⟨profile.roots k, Nat.lt_succ_of_le (profile.roots_le k)⟩,
   ⟨profile.initial, Nat.lt_succ_of_le profile.initial_le⟩⟩

private theorem boundedCoordinates_injective :
    Function.Injective (boundedCoordinates (Index := Index) (totalAtoms := totalAtoms) (rho := rho)) := by
  intro first second same
  apply Subtype.ext
  apply Prod.ext
  · funext k
    exact congrArg (fun coordinate => (coordinate.1 k).val) same
  · apply Prod.ext
    · funext k
      exact congrArg (fun coordinate => (coordinate.2.1 k).val) same
    · apply Prod.ext
      · funext k
        exact congrArg (fun coordinate => (coordinate.2.2.1 k).val) same
      · exact congrArg (fun coordinate => coordinate.2.2.2.val) same

/-- Finiteness is established independently of totalized Nat.card. -/
instance instFinite : Finite (Proposition72NumericalProfile Index totalAtoms rho) :=
  Finite.of_injective boundedCoordinates boundedCoordinates_injective

/-- Bound all numerical profiles, retaining the cost of empty layers. -/
theorem card_le :
    Nat.card (Proposition72NumericalProfile Index totalAtoms rho) ≤
      (totalAtoms + 1) ^ Fintype.card Index * (rho + 1) ^ (2 * Fintype.card Index + 1) := by
  have bound := Nat.card_le_card_of_injective
    (boundedCoordinates (Index := Index) (totalAtoms := totalAtoms) (rho := rho)) boundedCoordinates_injective
  calc
    _ ≤ _ := bound
    _ = _ := by
      simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
      rw [Nat.card_eq_fintype_card]
      rw [show 2 * Fintype.card Index + 1 = Fintype.card Index + Fintype.card Index + 1 by omega,
        pow_add, pow_add, pow_one]
      ring

end Proposition72NumericalProfile

/-- The whole dependent union over every original numerical profile. -/
abbrev Proposition72ProfiledCodeChoices
    (Index Interface : Type*) [Fintype Index] (totalAtoms rho P : ℕ)
    (lower upper : Interface → Index) (first last : Index) (H : Finset ℕ) :=
  Σ profile : Proposition72NumericalProfile Index totalAtoms rho,
    Proposition72FullCodeChoices Index Interface profile.atoms profile.extras profile.roots P
      lower upper first last profile.initial H

/-- The full profile union is finite before any cardinality estimate. -/
instance instFiniteProposition72ProfiledCodeChoices
    (Index Interface : Type*) [Fintype Index] [Fintype Interface] (totalAtoms rho P : ℕ)
    (lower upper : Interface → Index) (first last : Index) (H : Finset ℕ) :
    Finite (Proposition72ProfiledCodeChoices Index Interface totalAtoms rho P lower upper first last H) :=
  inferInstance

end
end Boltzmann.HardSphere
