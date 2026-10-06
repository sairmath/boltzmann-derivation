module

public import Boltzmann.Molecule.ActualDeletedFreeEdgeEquiv
public import Boltzmann.Molecule.ActualODeletionZeroExpansion
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Actual deleted-source free-output phase pairing

The full free-output edge equivalence includes old empty edges and the two
actual replacement edges whenever they are newly empty. Incident phases
are compared on the genuine TARGET contact source; its maximal-O-class
equations also give the source bond diagonal after zero expansion, without
asserting contact regularity at the removed reference clock. Empty phases
use the literal original STAR decoder and need no regularity at all.
The final joint test keeps the complete target state and the entire sum
carrier, including the new empty parameters. No contact measure is inferred
from support, no independent root volume is introduced, and no native word
or Proposition 8.18 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreePhaseReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutLinePath RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeCutEdges ActualDeletedFreeEdgeEquiv
open ActualODeletionZeroExpansion
open scoped ENNReal

noncomputable section

private abbrev freePhase (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (edge : (generalCutOutputData data wf selection true).incidence.Edge) : PhasePoint d :=
  generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d phases
    (generalCutOutputEdgeEquiv data wf selection true edge).val

private theorem zeroExpansion_diagonal {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal deletion.sourceWellFormed.linePathWellFormed selection d
      (zeroExpansion deletion state).1 := by
  intro edgeClass first second
  let segment := canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment second.val).mp second.property
  exact deletion.targetWellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state regular ((deletion.sameMaximalOvSegment_map_iff _ _).mpr
      (source.incidence.sameMaximalOvSegment_trans
        (source.incidence.sameMaximalOvSegment_symm
          (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
        (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)))

private theorem freePhase_port (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed selection d phases)
    (port : (generalCutOutputData data wf selection true).incidence.Port) :
    freePhase data wf selection phases
      ((generalCutOutputData data wf selection true).incidence.portEdge port) =
      phases (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection true port).val) := by
  let realization := generalCutOutputRealization data wf selection true
  have mapped := realization.portEdge_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at mapped
  have decoded := (congrArg (fun edge => (realization.edgeEquiv.symm edge).val) mapped).trans
    (congrArg Subtype.val (realization.edgeEquiv.symm_apply_apply
      (realization.portEquiv.symm port).edge))
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d phases
    (realization.edgeEquiv.symm
      ((generalCutOutputData data wf selection true).incidence.portEdge port)).val = _
  rw [decoded]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic selection d
    phases diagonal (generalCutOutputPortEquiv data wf selection true port).val

private theorem freePhase_empty (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (edge : {edge : (generalCutOutputData data wf selection true).incidence.Edge //
      (generalCutOutputData data wf selection true).incidence.edgeForm edge = .emptyEnd}) :
    freePhase data wf selection phases edge.val =
      phases (freeCutEmptyOriginalEquiv data wf selection edge).val := by
  let star : Definition73StarEdge (generalCutOutputData data wf selection true).incidence :=
    ⟨edge.val, (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr edge.property))⟩
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d phases
    (generalCutOutputStarSumEquiv data wf selection (Sum.inl star)).val =
      phases (generalCutOutputOriginalStarSumEquiv data wf selection (Sum.inl star)).val
  exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic selection d phases _

variable {source target : MoleculeData}
variable (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
variable (outside : deletion.site.atom ∉ selection)

/-- Every actual free-output phase commutes on genuine target contact
states. The extra summand reads its literal first/second replacement; it
is neither removed nor represented by an independent arbitrary phase. -/
theorem free_phase_eq_of_regular {d : ℕ}
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd}) :
    freePhase target deletion.targetWellFormed (targetSelection deletion selection) state.1
      (deletedFreeCutEdgeEquiv deletion selection outside edge) =
    (match edge with
      | Sum.inl old => freePhase source deletion.sourceWellFormed selection
          (zeroExpansion deletion state).1 old
      | Sum.inr fresh => state.1 fresh.val) := by
  cases edge with
  | inl old =>
      dsimp only
      by_cases empty :
          (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm
            old = .emptyEnd
      · rw [deletedFreeCutEdgeEquiv_old_empty deletion selection outside ⟨old, empty⟩]
        have targetRead := freePhase_empty target deletion.targetWellFormed
          (targetSelection deletion selection) state.1
          (deletedFreeCutEmptyEquiv deletion selection (Sum.inl ⟨old, empty⟩))
        rw [deletedFreeCutEmptyEquiv_old_decode] at targetRead
        exact targetRead.trans (freePhase_empty source deletion.sourceWellFormed selection
          (zeroExpansion deletion state).1 ⟨old, empty⟩).symm
      · obtain ⟨port, rfl⟩ :=
          ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edge_ne_emptyEnd_iff_exists_port
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
          old).mp empty
        rw [deletedFreeCutEdgeEquiv_portEdge]
        rw [freePhase_port target deletion.targetWellFormed (targetSelection deletion selection)
          state.1 (originalAffectedBondDiagonal_of_regularContact
            deletion.targetWellFormed.linePathWellFormed (targetSelection deletion selection) d
            presentations epsilon state regular)]
        rw [freePhase_port source deletion.sourceWellFormed selection
          (zeroExpansion deletion state).1
          (zeroExpansion_diagonal deletion selection presentations epsilon state regular)]
        simp only [freeCutPortEquiv_decode, deletion.portEdge_map, zeroExpansion]
  | inr fresh =>
      rw [deletedFreeCutEdgeEquiv_new_empty]
      have targetRead := freePhase_empty target deletion.targetWellFormed
        (targetSelection deletion selection) state.1
        (deletedFreeCutEmptyEquiv deletion selection (Sum.inr fresh))
      rw [deletedFreeCutEmptyEquiv_new_decode] at targetRead
      exact targetRead

/-- One actual target-source event gives all old and new free-output
coordinates at once, preserving the full replacement/empty carrier. -/
theorem ae_joint_free_phase {d : ℕ}
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      ∀ edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge ⊕
        {edge : target.incidence.Edge //
          (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
            target.incidence.edgeForm edge = .emptyEnd},
      freePhase target deletion.targetWellFormed (targetSelection deletion selection) state.1
        (deletedFreeCutEdgeEquiv deletion selection outside edge) =
      (match edge with
        | Sum.inl old => freePhase source deletion.sourceWellFormed selection
            (zeroExpansion deletion state).1 old
        | Sum.inr fresh => state.1 fresh.val) := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    deletion.targetWellFormed.linePathWellFormed presentations epsilon] with state regular
  exact fun edge => free_phase_eq_of_regular deletion selection outside
    presentations epsilon state regular edge

/-- Actual full-joint test substitution, not a marginal/source assumption.
F retains the complete target state and all original restored clock blocks. -/
theorem lintegral_joint_free_phase {d : ℕ}
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (F : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      (((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge ⊕
        {edge : target.incidence.Edge //
          (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
            target.incidence.edgeForm edge = .emptyEnd}) → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ state, F state (fun edge =>
      freePhase target deletion.targetWellFormed (targetSelection deletion selection) state.1
        (deletedFreeCutEdgeEquiv deletion selection outside edge))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ state, F state (fun edge => match edge with
      | Sum.inl old => freePhase source deletion.sourceWellFormed selection
          (zeroExpansion deletion state).1 old
      | Sum.inr fresh => state.1 fresh.val)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  apply lintegral_congr_ae
  filter_upwards [ae_joint_free_phase deletion selection outside schedule presentations epsilon]
    with state same
  exact congrArg (F state) (funext same)

end

end Boltzmann.Molecule.ActualDeletedFreePhaseReadback
