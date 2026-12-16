module

public import Boltzmann.Molecule.Section10.InitialLinkReplacementFamily
public import Boltzmann.Molecule.Equation588AdjacentInterface
public import Boltzmann.Molecule.ExactDefinition320SizeBound

/-!
# Actual initial support and replacement counts from exact regular-F size

Locked source: Proposition 10.1 and Remark 10.2, printed pages 95--96.
The initial support is the existing literal label set H0. Its cardinality
is bounded by the full raw line carrier and therefore by the already proved
regular-F particle-line cap `sum_{k=1}^{ell} A_k Lambda_k^2`.

The complete position-independent replacement family has the corresponding
factorial and power bounds. Zero support and a zero cap are included. This
module uses the existing exact particle-line size theorem; it does not
assume the total count in Proposition 7.2 or any collision-count bound.
There is no analogous error-F top-cap assertion here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open scoped BigOperators

noncomputable section

/-- Actual incident initial labels form a subset of the complete raw line labels. -/
theorem initialLinkLabelSet_card_le_lineCount (M : LabeledMolecule) :
    (initialLinkLabelSet M).card ≤ M.data.incidence.lineCount := by
  calc
    (initialLinkLabelSet M).card ≤ M.labels.labelSet.card :=
      Finset.card_le_card (initialLinkLabelSet_subset_labelSet M)
    _ = M.data.incidence.lineCount := by
      rw [M.labels.card_labelSet, M.data.incidence.particleLineNumber_eq_lineCount]

/-- The actual support H0 obeys the proved exact regular-F particle-line cap. -/
theorem initialLinkLabelSet_card_le_exactSizeCap
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : MoleculeData.ExactIsFRepresentative parameters M) :
    (initialLinkLabelSet M).card ≤
      ∑ k ∈ Finset.Icc 1 parameters.ell,
        parameters.particleCap k * parameters.clusterCap k ^ 2 :=
  (initialLinkLabelSet_card_le_lineCount M).trans
    member.lineCount_le_sum_particleCap_mul_clusterCap_sq

/-- Remark 10.2's factorial count with the actual exact regular-F size cap. -/
theorem initialLinkReplacement_card_le_exactSizeCap_factorial
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : MoleculeData.ExactIsFRepresentative parameters M) :
    Fintype.card (InitialLinkReplacement ↥(initialLinkLabelSet M)) ≤
      (3 * ∑ k ∈ Finset.Icc 1 parameters.ell,
        parameters.particleCap k * parameters.clusterCap k ^ 2).factorial := by
  have supportBound := initialLinkLabelSet_card_le_exactSizeCap M member
  have familyBound := InitialLinkReplacement.card_le_factorial
    (V := ↥(initialLinkLabelSet M))
  simp only [Fintype.card_coe] at familyBound
  exact familyBound.trans (Nat.factorial_le (Nat.mul_le_mul_left 3 supportBound))

/-- The full family also obeys `cap^(2*cap)`, including `cap = 0`. -/
theorem initialLinkReplacement_card_le_exactSizeCap_pow
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : MoleculeData.ExactIsFRepresentative parameters M) :
    Fintype.card (InitialLinkReplacement ↥(initialLinkLabelSet M)) ≤
      (∑ k ∈ Finset.Icc 1 parameters.ell,
        parameters.particleCap k * parameters.clusterCap k ^ 2) ^
      (2 * ∑ k ∈ Finset.Icc 1 parameters.ell,
        parameters.particleCap k * parameters.clusterCap k ^ 2) := by
  let cap := ∑ k ∈ Finset.Icc 1 parameters.ell,
    parameters.particleCap k * parameters.clusterCap k ^ 2
  have supportBound : (initialLinkLabelSet M).card ≤ cap :=
    initialLinkLabelSet_card_le_exactSizeCap M member
  have familyBound := InitialLinkReplacement.card_le_pow
    (V := ↥(initialLinkLabelSet M))
  simp only [Fintype.card_coe] at familyBound
  change _ ≤ cap ^ (2 * cap)
  by_cases zero : cap = 0
  · have supportZero : (initialLinkLabelSet M).card = 0 := by omega
    simpa only [zero, supportZero] using familyBound
  · have positive : 1 ≤ cap := Nat.one_le_iff_ne_zero.mpr zero
    exact familyBound.trans ((Nat.pow_le_pow_left supportBound _).trans
      (pow_le_pow_right' positive (Nat.mul_le_mul_left 2 supportBound)))

end
end Boltzmann.Molecule.Section10
