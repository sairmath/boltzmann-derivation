module

public import Boltzmann.Molecule.Section14OriginalTreeAngularReaders
public import Boltzmann.Molecule.Section14SignedAngularClocks
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly

/-!
# Section 14: actual raw output and clock readers in angular coordinates

The terminal chart preserves the exact original top-output pair and time
at each actual atom. The full reconstructed raw clock tuple is precisely
the signed angular tuple in the ORIGINAL atom labels, so the original
whole time domain is retained literally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RegularJointBackwardAssembly

noncomputable section

/-- The existing raw reconstruction reads each complete original local
output at the same actual schedule index. -/
theorem section14_terminal_raw_output {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) (index : Fin M.atomCount) :
    (presentations (schedule.atomAt index)).kernelOutputCoordinates
      (terminalStateMeasurableEquiv schedule path presentations history) = history.2 index := by
  have coordinate := congrFun (congrArg Prod.snd
    ((definition73AtomOutputHistoryMeasurableEquiv path presentations).apply_symm_apply
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))) (schedule.atomAt index)
  change (presentations (schedule.atomAt index)).kernelOutputCoordinates
    (terminalStateMeasurableEquiv schedule path presentations history) =
      history.2 (schedule.indexOf (schedule.atomAt index)) at coordinate
  exact coordinate.trans (congrArg history.2 (schedule.indexOf_atomAt index))

namespace LabeledMolecule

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

/-- The entire actual raw clock tuple equals the signed angular clocks
in the original atom labels, pointwise for every background and tuple. -/
theorem section14OriginalTreeAngularRealization_raw_clocks (epsilon : ℝ) (base : Lines)
    (parameters : Fin M.data.incidence.atomCount → Parameters) :
    (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations
      (M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon M.data.incidence.atomCount le_rfl base parameters).1.2).2 =
      section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) := by
  let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    epsilon M.data.incidence.atomCount le_rfl base parameters
  funext atom
  obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
  have native := congrArg Prod.snd
    (section14_terminal_raw_output schedule (B).wellFormed.linePathWellFormed presentations realized.1.2 index)
  have clock := M.section14OriginalTreeAngularRealization_clock uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl base parameters index
  exact (native.trans clock).trans (section14SignedAngularAtomTimes_read schedule (fun index => (parameters index).1) index).symm

end LabeledMolecule

end

end Boltzmann.Molecule
