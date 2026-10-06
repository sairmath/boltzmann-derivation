module

public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# Zero original rho forces empty original atom and line carriers

Every original crossing count is a nonnegative summand of Definition 7.1.
At rho zero, clause B excludes every occurring line. The established
all-line lifespan cover excludes every original line, and atomic valence
then excludes every original atom. No positivity assumption is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Classical
noncomputable section

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}

/-- All original line carriers vanish when the original rho is zero. -/
theorem RealScaleRegularFClauses.lineCount_eq_zero_of_rho_zero
    (source : RealScaleRegularFClauses scales Gamma ell M) (zero : M.definition71Rho = 0) :
    M.data.incidence.lineCount = 0 := by
  have crossings (layer : AtomLayer M.data.layers.bounds) :
      (M.data.layers.linesCrossingAt layer).card = 0 := by
    have single := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (AtomLayer M.data.layers.bounds))) =>
        Nat.zero_le (M.layerCrossingNumber j)) (Finset.mem_univ layer)
    have total : (∑ j, M.layerCrossingNumber j) = 0 := by
      unfold LabeledMolecule.definition71Rho at zero
      omega
    exact Nat.eq_zero_of_le_zero (single.trans_eq total)
  have occurring (layer : AtomLayer M.data.layers.bounds) : M.data.layers.linesOccurringAt layer = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro line member
    have noRoots := Finset.card_eq_zero.mp (crossings layer)
    rcases (source.roots layer).1 line member with ⟨root, rootMember, _⟩ | rootMember
    · simp only [noRoots, Finset.notMem_empty] at rootMember
    · simp only [noRoots, Finset.notMem_empty] at rootMember
  have bound := M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines source.lifespans
  have zeroBound : M.data.incidence.lineCount ≤ 0 := by
    simpa only [occurring, Finset.card_empty, Finset.sum_const_zero] using bound
  exact Nat.eq_zero_of_le_zero zeroBound

/-- Atomic bottom valence then forces the original total atom count to zero. -/
theorem RealScaleRegularFClauses.atomCount_eq_zero_of_rho_zero
    (source : RealScaleRegularFClauses scales Gamma ell M) (zero : M.definition71Rho = 0) :
    M.data.incidence.atomCount = 0 := by
  have lines := source.lineCount_eq_zero_of_rho_zero zero
  letI : IsEmpty M.data.incidence.Line := Fintype.card_eq_zero_iff.mp (by
    simpa only [Identity.card] using lines)
  letI : IsEmpty M.data.incidence.Atom := ⟨fun atom =>
    isEmptyElim (M.data.incidence.lineOfEdge
      (M.data.incidence.portEdge
        (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom).first))⟩
  simpa only [Identity.card] using Fintype.card_eq_zero (α := M.data.incidence.Atom)

end
end Boltzmann.Molecule.Section10
