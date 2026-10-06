module

public import Boltzmann.Estimates.Section14FirstRemainderCollisionPins
public import Boltzmann.Estimates.Section14FirstCutInitialPins

/-!
# The next actual cut initializes inherited fixed-bottom pins from its source

The original ALL-fixed tuple of the first remainder is supplied to the
next standard copied tuple. For an inherited fixed bottom, the actual cut
retains the SAME end and projects its line to that end's actual first-R
line. The SAME C reverse source retains its supplied phase almost surely.
Thus the inherited branch of the next cut's pending-pin initialization is
derived from the source, rather than imposed for independent tuple/live
inputs. New-copy initialization and the continued prefix exchange remain
separate consumers of this physical 14.28 interface.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutInheritedPins

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment GeneralCutRaw GeneralCutFixedData GeneralCutInheritedEnds
open TerminalFixedLine Section14FirstCutInitialPins Section14FirstCutAllFixedSource
open Section14FirstRemainderCollisionPins BackwardPrefixSuccessor
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem inherited_fixed_named
    (source : MoleculeData) (sourceWf : source.WellFormed)
    (selection : Finset source.incidence.Atom)
    (edge : Definition73FixedEdge (generalCutOutputData source sourceWf selection false).incidence)
    (original : Definition73FixedEdge source.incidence)
    (tag : generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
      (generalCutOutputFixedEdge source sourceWf selection false edge) = Sum.inl original) :
    generalCutOutputFixedEdge source sourceWf selection false edge =
      (generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection).symm
        (Sum.inl original) := by
  have read := congrArg
    (generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection).symm tag
  rw [Equiv.symm_apply_apply] at read
  exact read

private theorem inherited_bottom_owner
    (source : MoleculeData) (sourceWf : source.WellFormed)
    (selection : Finset source.incidence.Atom)
    (edge : Definition73FixedEdge (generalCutOutputData source sourceWf selection false).incidence)
    (bottom : (generalCutOutputData source sourceWf selection false).incidence.IsBottomEnd edge.val)
    (original : Definition73FixedEdge source.incidence)
    (tag : generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
      (generalCutOutputFixedEdge source sourceWf selection false edge) = Sum.inl original) :
    source.incidence.IsBottomEnd original.val ∧
      outputOldLine source sourceWf selection false
        ((generalCutOutputData source sourceWf selection false).incidence.lineOfEdge edge.val) =
        source.incidence.lineOfEdge original.val := by
  let r := generalCutOutputRealization source sourceWf selection false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [Equiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (generalCutData source sourceWf selection).incidence.IsBottomEnd
      (generalCutOutputFixedEdge source sourceWf selection false edge).val := by
    change (generalCutData source sourceWf selection).incidence.IsBottomEnd
      (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  have named := inherited_fixed_named source sourceWf selection edge original tag
  have literal := (congrArg Subtype.val named).trans
    (generalCutFixedEdgeEquiv_symm_original_val
      sourceWf.linePathWellFormed sourceWf.parentAcyclic selection original)
  let originalEnd : ↥source.incidence.endEdges := ⟨original.val,
    (source.incidence.mem_endEdges _).mpr
      (Or.inr (Or.inl ((source.incidence.mem_fixedEndEdges _).mp original.property)))⟩
  have retained : (generalCutOutputFixedEdge source sourceWf selection false edge).val =
      generalCutRetainedEnd sourceWf.linePathWellFormed sourceWf.parentAcyclic selection originalEnd := by
    rw [literal]
    rfl
  have originalBottom : source.incidence.IsBottomEnd original.val := by
    rw [retained] at wholeBottom
    exact (generalCutRetainedEnd_isEndOnSide_iff sourceWf.linePathWellFormed sourceWf.parentAcyclic
      selection originalEnd .bottom).mp wholeBottom
  refine ⟨originalBottom, ?_⟩
  rw [outputOldLine_lineOfEdge]
  change (generalCutRaw sourceWf.linePathWellFormed sourceWf.parentAcyclic selection).lineOfEdge
    (r.edgeEquiv.symm edge.val).val = _
  change (r.edgeEquiv.symm edge.val).val = _ at literal
  rw [literal]
  exact generalCutRaw_untouched_lineOfEdge sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
    (originalFixedUntouched sourceWf.linePathWellFormed selection original)

/-- The inherited branch of the next standard copied tuple is pinned under
 the SAME actual C reverse source at EACH original ALL-fixed native input.
 No inherited live-pin premise is supplied by the caller. -/
theorem ae_next_cut_inherited_fixed_bottom_pin
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 =
      (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (presentations : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomBranchPresentationFamily)
    (selectedC : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d
      (generalCutOutputData data wf {schedule.atomAt last} false).incidence)
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    let selection : Finset source.incidence.Atom := {nextSchedule.atomAt nextLast}
    let target := generalCutOutputData source sourceWf selection false
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
    ∀ᵐ step ∂actualReverseLiveKernel nextSchedule sourceWf.linePathWellFormed
      presentations nextLast epsilon top,
      ∀ edge : Definition73FixedEdge target.incidence, target.incidence.IsBottomEnd edge.val →
      ∀ original : Definition73FixedEdge source.incidence,
      generalCutFixedEdgeEquiv sourceWf.linePathWellFormed sourceWf.parentAcyclic selection
        (generalCutOutputFixedEdge source sourceWf selection false edge) = Sum.inl original →
      firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal presentations fixed top step edge =
        step.2 (outputOldLine source sourceWf selection false (target.incidence.lineOfEdge edge.val)) := by
  dsimp only
  filter_upwards [ae_first_remainder_C_fixed_bottom data wf schedule last hlast fixedAreTop
    nextSchedule presentations nextLast selectedC epsilon fixed other] with step pins
  intro edge bottom original tag
  have owner := inherited_bottom_owner _ _ _ edge bottom original tag
  have named := inherited_fixed_named _ _ _ edge original tag
  change generalCutFixedPhaseFromFree _ _ _ d fixed _
    (generalCutOutputFixedEdge _ _ _ false edge) = _
  rw [named, generalCutFixedPhaseFromFree_original, owner.2]
  exact (pins original owner.1).symm

end
end Boltzmann.Molecule.Section14NextCutInheritedPins
