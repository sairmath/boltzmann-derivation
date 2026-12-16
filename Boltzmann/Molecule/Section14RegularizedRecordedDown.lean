module

public import Boltzmann.Molecule.Section14RegularizedPairCount
public import Boltzmann.Molecule.Section14RegularizedNoFour
public import Boltzmann.Molecule.Cutting.Prop133DownCountedReplay

/-!
# The same actual DOWN execution has a chronological positive pair record

Point 5 needs the earlier cut creating a fixed end of a pair. Reuse the
published exact counted replay on the actual regularized molecule. Every
recorded entry is a step of that same run, so its forbidden-shape exclusions
and its new-fixed-port witness apply without choosing a different execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

namespace RawIncidence

private theorem recorded_reaches {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) : M.DownReaches st fin := by
  induction run with
  | nil _ => exact .refl
  | bookkeeping step _ _ ih => exact .head ⟨_, step⟩ ih
  | cut step _ _ ih => exact .head ⟨_, step⟩ ih

/-- Each entry of the literal recorded DOWN trace occurs in that execution,
with its recorded pre-cut state and its original suffix. -/
theorem section14_recorded_down_occurs {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin)
    (entry : Finset M.Atom × Finset M.Atom) (member : entry ∈ steps) :
    ∃ current next : DownState M, current.remaining = entry.1 ∧
      M.d122a_DownStepOccursIn st fin current entry.2 next := by
  induction run with
  | nil _ => exact False.elim (List.not_mem_nil member)
  | bookkeeping step _ _ ih =>
      obtain ⟨current, next, state, priorRun, cut, suffix⟩ := ih member
      exact ⟨current, next, state, .head ⟨_, step⟩ priorRun, cut, suffix⟩
  | cut step _ tail ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, _, rfl, .refl, step, recorded_reaches tail⟩
      · obtain ⟨current, next, state, priorRun, cut, suffix⟩ := ih member
        exact ⟨current, next, state, .head ⟨_, step⟩ priorRun, cut, suffix⟩

end RawIncidence
namespace LabeledMolecule

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- Positive original rho gives one complete chronological elementary DOWN
trace on the actual output, a positive actual 33A count, all three forbidden
shapes excluded, and a subsequent-cut fixed port for every actual pair. -/
theorem section14RegularizedData_physical_recorded_down
    (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ (fin : RawIncidence.DownState output) (R : output.proposition1217Run),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      output.proposition133DownRecordedRun output.initialDownState R.steps fin ∧
      1 ≤ (R.steps.countP fun entry => decide (output.PieceIsThirtyThreeA entry.1 entry.2)) ∧
      ∀ entry ∈ R.steps,
        (¬ output.PieceIsThirtyThreeB entry.1 entry.2 ∧ ¬ output.PieceIsFour entry.1 entry.2 ∧
          ¬ output.PieceIsFortyFour entry.1 entry.2) ∧
        (output.PieceIsThirtyThreeA entry.1 entry.2 →
          ∃ atom ∈ entry.2, (output.newlyFixedPortsAt Finset.univ entry.1 atom).Nonempty) := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  obtain ⟨fin, two, four, pair, run, done, positivePair⟩ :=
    M.section14RegularizedData_physical_positive_pair_count uniqueRoot connected hasAtom noLinks
      reduction presentations contacts positive
  have path := Section14RootSegment.incidence_linePathWellFormed Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := (Boundary).wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := (Boundary).wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  have invariant : output.DownInvariant output.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := output.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  obtain ⟨R, start, finish, recorded, _, pairCount, excluded⟩ :=
    output.p133_downCountedRun_elementary_replay path acyclic regular noTwo top bottom run invariant mono
  refine ⟨fin, R, start, finish.trans done, recorded, pairCount.symm ▸ positivePair, ?_⟩
  intro entry member
  obtain ⟨current, next, state, occurs⟩ := RawIncidence.section14_recorded_down_occurs recorded entry member
  have noFour := M.section14RegularizedData_down_not_four uniqueRoot connected hasAtom noLinks occurs
  rw [state] at noFour
  refine ⟨⟨(excluded entry member).1, noFour, (excluded entry member).2⟩, ?_⟩
  exact M.section14RegularizedData_physical_pair_has_new_fixed_port uniqueRoot connected hasAtom noLinks
    reduction presentations contacts

end LabeledMolecule
end
end Boltzmann.Molecule
