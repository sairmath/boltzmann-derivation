module

public import Boltzmann.HardSphere.Definition514CoherentCumulantNormalization

/-!
# Remark 5.17: cumulants that depend only on the carrier's cardinality

Locked source: arXiv:2408.07818v3, Proposition 5.16, printed page 49;
Remark 5.17, printed page 53.

Proposition 5.16 assumes the cumulant `E_H` is symmetric in its variables
with `E_∅ = 1`.  Remark 5.17 adds: "the function `E_H(ℓτ)` depends only on
`|H|` and is symmetric in its variables ... These will be guaranteed for the
rest of this paper."  The marked orbit construction consumes the stronger
cross-carrier naturality `Definition514RelabelingCoherentCumulant`, and
`Definition514CoherentCumulantNormalization.lean` records that carrierwise
symmetry alone does not give it.

This file formalizes the Remark-5.17 form: one symmetric function of `n`
phase points for each `n`, evaluated on a carrier through its enumeration.
Such a cumulant satisfies the Proposition-5.16 convention and, because any
two carriers of equal cardinality are enumerated up to a permutation, the
cross-carrier naturality.  So the paper's stated form of the cumulant is
enough for the marked orbit interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Remark 5.17's form of a cumulant: for each `n`, one function of `n` phase
points, symmetric under permutations, with the empty value one. -/
structure Definition514Remark517CardinalityCumulant (d : ℕ) where
  value : (n : ℕ) → (Fin n → Boltzmann.PhasePoint d) → ℝ
  symmetric : ∀ (n : ℕ) (sigma : Equiv.Perm (Fin n))
      (z : Fin n → Boltzmann.PhasePoint d),
    value n z = value n (fun i ↦ z (sigma i))
  empty_eq_one : ∀ z : Fin 0 → Boltzmann.PhasePoint d, value 0 z = 1

namespace Definition514Remark517CardinalityCumulant

variable {d : ℕ} (cumulant : Definition514Remark517CardinalityCumulant d)

/-- Transport along an equality of cardinalities. -/
theorem value_cast {n m : ℕ} (h : n = m) (z : Fin n → Boltzmann.PhasePoint d) :
    cumulant.value n z = cumulant.value m (fun i ↦ z ((finCongr h).symm i)) := by
  subst h
  rfl

/-- The value on a literal carrier `H`, read through the enumeration
`H ≃ Fin |H|`. -/
def onCarrier (H : Finset ℕ)
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) : ℝ :=
  cumulant.value H.card (fun i ↦ z (H.equivFin.symm i))

/-- Carrierwise symmetry: a self-equivalence of the carrier is a permutation
of the enumeration. -/
theorem onCarrier_symmetric (H : Finset ℕ)
    (equiv : {label : ℕ // label ∈ H} ≃ {label : ℕ // label ∈ H})
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    cumulant.onCarrier H z =
      cumulant.onCarrier H (fun label ↦ z (equiv label)) := by
  unfold onCarrier
  rw [cumulant.symmetric H.card (H.equivFin.symm.trans (equiv.trans H.equivFin))]
  congr 1
  funext i
  simp

/-- The empty carrier has value one. -/
theorem onCarrier_empty
    (z : {label : ℕ // label ∈ (∅ : Finset ℕ)} → Boltzmann.PhasePoint d) :
    cumulant.onCarrier ∅ z = 1 := by
  unfold onCarrier
  exact cumulant.empty_eq_one _

/-- **Cross-carrier naturality from Remark 5.17.**  Two carriers related by
an equivalence have the same cardinality, and their enumerations differ by a
permutation. -/
theorem onCarrier_natural {source target : Finset ℕ}
    (equiv : {label : ℕ // label ∈ source} ≃ {label : ℕ // label ∈ target})
    (z : {label : ℕ // label ∈ target} → Boltzmann.PhasePoint d) :
    cumulant.onCarrier target z =
      cumulant.onCarrier source (fun label ↦ z (equiv label)) := by
  have hcard : source.card = target.card := Finset.card_eq_of_equiv equiv
  unfold onCarrier
  rw [cumulant.value_cast hcard]
  rw [cumulant.symmetric target.card
    ((finCongr hcard).symm.trans
      (source.equivFin.symm.trans (equiv.trans target.equivFin)))]
  congr 1
  funext i
  simp

/-- The Proposition-5.16 convention carried by a Remark-5.17 cumulant. -/
def toProposition516Convention :
    Definition514Proposition516CumulantConvention d where
  value := cumulant.onCarrier
  symmetric := cumulant.onCarrier_symmetric
  empty_eq_one := cumulant.onCarrier_empty

/-- The convention of a Remark-5.17 cumulant is cross-carrier natural. -/
theorem toProposition516Convention_crossCarrierNatural :
    cumulant.toProposition516Convention.CrossCarrierNatural :=
  fun equiv z ↦ cumulant.onCarrier_natural equiv z

/-- **The marked orbit input from Remark 5.17.**  A cumulant of the form the
paper guarantees is a normalized relabeling-coherent cumulant, with no
separate cross-carrier premise. -/
def toNormalizedCoherent :
    Definition514NormalizedRelabelingCoherentCumulant d :=
  cumulant.toProposition516Convention.toNormalizedCoherent
    cumulant.toProposition516Convention_crossCarrierNatural

@[simp] theorem toNormalizedCoherent_value (H : Finset ℕ)
    (z : {label : ℕ // label ∈ H} → Boltzmann.PhasePoint d) :
    cumulant.toNormalizedCoherent.coherent.value H z = cumulant.onCarrier H z :=
  rfl

end Definition514Remark517CardinalityCumulant

/-- Conversely, a cross-carrier natural convention depends only on the
cardinality: read it on `Finset.range n`. -/
def Definition514Proposition516CumulantConvention.toRemark517
    {d : ℕ} (cumulant : Definition514Proposition516CumulantConvention d)
    (crossCarrier : cumulant.CrossCarrierNatural) :
    Definition514Remark517CardinalityCumulant d where
  value n z := cumulant.value (Finset.range n)
    (fun label ↦ z ((Finset.range n).equivFin label |>.cast (Finset.card_range n)))
  symmetric n sigma z := by
    dsimp only
    rw [crossCarrier ((Finset.range n).equivFin.trans
      ((finCongr (Finset.card_range n)).trans
        (sigma.trans ((finCongr (Finset.card_range n)).symm.trans
          (Finset.range n).equivFin.symm))))]
    congr 1
    funext label
    simp [Fin.cast_eq_cast, finCongr]
  empty_eq_one z := by
    haveI : IsEmpty {label : ℕ // label ∈ (∅ : Finset ℕ)} :=
      Subtype.isEmpty_of_false (fun label ↦ Finset.notMem_empty label)
    haveI : IsEmpty {label : ℕ // label ∈ Finset.range 0} :=
      Subtype.isEmpty_of_false (fun label ↦ by simp)
    rw [crossCarrier (Equiv.equivOfIsEmpty
      {label : ℕ // label ∈ (∅ : Finset ℕ)} {label : ℕ // label ∈ Finset.range 0})]
    exact cumulant.empty_eq_one _

end

end Boltzmann.HardSphere
