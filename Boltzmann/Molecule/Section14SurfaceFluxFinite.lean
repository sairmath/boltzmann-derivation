module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceRealization

/-! # Section 14: the original finite surface flux is finite at every diameter -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- Each actual angular flux is the ofReal of a finite scalar; the
finite original reconstruction therefore never produces infinite flux. -/
theorem section14OriginalTreeSurfaceRealization_flux_ne_top (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (parameters : Fin count → Parameters) :
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters).2 ≠ ⊤ := by
  induction count generalizing base with
  | zero => exact ENNReal.one_ne_top
  | succ count ih =>
      change _ * _ ≠ ⊤
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih _ _ _)

end
end Boltzmann.Molecule.LabeledMolecule
