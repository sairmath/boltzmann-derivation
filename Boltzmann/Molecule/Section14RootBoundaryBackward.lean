module

public import Boltzmann.Molecule.Section14BackwardStateFixedPoint
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Molecule.Section14RootBoundaryGeometry

/-!
# The actual root-boundary decoration leaves the backward fiber unchanged

Before retaining the paper's one fixed root, compare the actual original
and decorated backward recursions at every complete top tuple. The four
ports, contact equations, clocks and literal top readers agree. Native
Dirac/zero alternatives therefore identify the two fibers without a
volume-exceptional input or a new associated measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory ProbabilityTheory
open Section14BackwardFixedPoint RegularJointBackwardAssembly BackwardRawTopReadback
noncomputable section

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

/-- The paper's root-end decoration preserves every actual backward fiber,
with full original phase/time state and every supplied complete top tuple. -/
theorem section14RootBoundary_backward_eq {d : ℕ}
    (originalSchedule : M.data.incidence.Definition73AtomLinearization)
    (boundarySchedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d M.data.incidence) :
    let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
    let family := fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
    backwardRegularStateKernel boundarySchedule boundary.wellFormed.linePathWellFormed family epsilon top =
      backwardRegularStateKernel originalSchedule M.wellFormed.linePathWellFormed presentations epsilon top := by
  intro boundary family
  have contact (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) (atom : M.data.incidence.Atom) :
      state ∈ (family atom).definition73RegularContactStateSet epsilon ↔
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon := Iff.rfl
  have reader (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
      originalTopReader boundary.wellFormed.linePathWellFormed state =
        originalTopReader M.wellFormed.linePathWellFormed state := by
    funext line
    exact congrArg state.1 (M.section14RootBoundary_end_readers uniqueRoot connected hasAtom line).2
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
      originalTopReader M.wellFormed.linePathWellFormed state = top ∧
        ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, tops, regular⟩ := existsState
    have originalLaw := backwardRegularStateKernel_at_contact_state originalSchedule
      M.wellFormed.linePathWellFormed presentations positive state regular
    rw [tops] at originalLaw
    have boundaryLaw := backwardRegularStateKernel_at_contact_state boundarySchedule
      boundary.wellFormed.linePathWellFormed family positive state
      (fun atom => (contact state atom).mpr (regular atom))
    rw [reader, tops] at boundaryLaw
    exact boundaryLaw.trans originalLaw.symm
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence,
        originalTopReader boundary.wellFormed.linePathWellFormed state = top ∧
          ∀ atom, state ∈ (family atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, tops, regular⟩
      rw [reader] at tops
      exact existsState ⟨state, tops, fun atom => (contact state atom).mp (regular atom)⟩
    rw [backwardRegularStateKernel_eq_zero_of_no_contact boundarySchedule
      boundary.wellFormed.linePathWellFormed family positive top absent,
      backwardRegularStateKernel_eq_zero_of_no_contact originalSchedule
      M.wellFormed.linePathWellFormed presentations positive top existsState]
    rfl

end
end Boltzmann.Molecule.LabeledMolecule
