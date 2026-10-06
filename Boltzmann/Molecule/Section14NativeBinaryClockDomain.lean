module

public import Boltzmann.Molecule.Section14OriginalBinaryClockDomain
public import Boltzmann.Molecule.Section14SignedAngularClocks
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates

/-! # Proposition 14.4: whole actual native original D at the root split -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal BigOperators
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

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "rootPorts" => Equiv.symm (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom (R)) (presentations (R))
local notation "childAt" => M.section14OriginalChildAtSlot (R) (rootPorts)
local notation "childAtoms" => M.section14OriginalChildDescendants (R) (rootPorts)

/-- The actual one-fixed-root boundary convention preserves the whole
original real associated time domain, including every parent inequality. -/
theorem section14RootBoundary_timeDomain_iff (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes M.data.incidence) :
    times ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ↔
      times ∈ definition73RealAssociatedTimeDomain M.data.layers tau := by
  constructor
  · rintro ⟨windows, ordered⟩
    exact ⟨windows, fun parent child related => ordered parent child
      ((M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mpr related)⟩
  · rintro ⟨windows, ordered⟩
    exact ⟨windows, fun parent child related => ordered parent child
      ((M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mp related)⟩

include allDescendants in
/-- The native original surface integral's literal first-layer D and
upper clock cutoff split at the actual root clock. Both actual original
child descendant domains retain their complete parent constraints. -/
theorem section14_native_binary_clock_domain (tau : PositiveLayerWidth)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (time : ℝ) (times : Fin M.data.incidence.atomCount → ℝ) :
    let clocks := section14SignedAngularAtomTimes (M := (B).data.incidence) schedule times
    (clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧ ∀ atom, clocks atom < time) ↔
      (0 < clocks (R) ∧ clocks (R) < (tau.val : ℝ) ∧ clocks (R) < time) ∧
        ∀ (slot : Fin 2) (child : M.data.incidence.Atom),
          (childAt) slot = some child →
          clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 (clocks (R)) := by
  let clocks := section14SignedAngularAtomTimes (M := (B).data.incidence) schedule times
  have boundary := M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau clocks
  have original := M.section14_original_binary_clock_domain (R) allDescendants (rootPorts) tau singleLayer time clocks
  exact (and_congr boundary Iff.rfl).trans original

end
end Boltzmann.Molecule.LabeledMolecule
