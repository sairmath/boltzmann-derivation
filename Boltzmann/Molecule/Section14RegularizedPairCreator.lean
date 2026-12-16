module

public import Boltzmann.Molecule.Section14DownFixedCreator

/-!
# Actual paper input supplies a chronological free-end creator

The first-pair trace and its new fixed port are produced from the original
physical input. Locate a prior three-piece and the exact free port whose
ov-segment supplies that fixed port. No creator is assumed as input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

/-- The original positive-rho physical input supplies a first pair and an
actual earlier three-piece whose free end created one of its fixed ends. -/
theorem section14RegularizedData_physical_pair_creator
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ (R : output.proposition1217Run)
      (before between after : List (Finset output.Atom × Finset output.Atom))
      (S T A : Finset output.Atom) (creator : output.Atom) (fixed facing : output.Port),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = before ++ (S, {creator}) :: (between ++ (T, A) :: after) ∧
      output.PieceIsThree S {creator} ∧ output.PieceIsThirtyThreeA T A ∧
      output.portAtom fixed ∈ A ∧ output.portForm T fixed = .nonemptyEnd .fixed ∧
      output.portForm Finset.univ fixed ≠ .nonemptyEnd .fixed ∧
      output.portAtom facing = creator ∧
      output.SameMaximalOvSegment (output.portEdge fixed) (output.portEdge facing) ∧
      output.SeesAtom facing (output.portAtom fixed) ∧ output.SegmentIntact S (output.portEdge fixed) ∧
      creator ≠ output.portAtom fixed ∧
      ((RawIncidence.CutComponent.remainderOf output S).piece {creator}).IsFreePort facing := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  let boundary := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  obtain ⟨fin, current, next, R, pre, post, A, start, finish, steps, priorRun,
    _pairStep, _suffix, pair, threes, atom, inPair, fixed, newPort⟩ :=
    M.section14RegularizedData_physical_first_pair uniqueRoot connected hasAtom noLinks
      reduction presentations contacts positive
  obtain ⟨atAtom, initial, fixedNow⟩ := (output.mem_newlyFixedPortsAt _ _ _ _).mp newPort
  have pairMember : (current.remaining, A) ∈ R.steps := by
    rw [steps]; exact List.mem_append_right _ List.mem_cons_self
  have alive : output.portAtom fixed ∈ current.remaining :=
    R.piece_subset (current.remaining, A) pairMember (atAtom.symm ▸ inPair)
  have path := Section14RootSegment.incidence_linePathWellFormed root
    boundary.wellFormed.linePathWellFormed boundary.wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic root boundary.wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  obtain ⟨before, between, S, creator, facing, priorSteps, three, owner, same, sees, intact, different, free⟩ :=
    output.section14_down_fixed_port_creator path acyclic regular priorRun threes alive initial fixedNow
  refine ⟨R, before, between, post, S, current.remaining, A, creator, fixed, facing,
    start, finish, ?_, three, pair, atAtom.symm ▸ inPair, fixedNow, initial,
    owner, same, sees, intact, different, free⟩
  rw [steps, priorSteps, List.append_assoc, List.cons_append]

end
end Boltzmann.Molecule.LabeledMolecule
