module

public import Boltzmann.HardSphere.Section14ActualSingleOInteraction
public import Boltzmann.HardSphere.Section5ActualEdgeContactMeasurability
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight

/-!
# Original single-O contacts in their actual physical input coordinates

The actual empty-atom reduction gives the entire original piece cell and
its virtual phase at the physical initial label. The original precollision
test is therefore read at the same free input coordinates. For a sole
atom the original parent order is vacuous, so the complete ordered-contact
factor is the interaction of its actual joined pair. The genuine composed
gate producer then reads that interaction as the same closed-window
physical contact event. Strict incoming contact and endpoint nullity are
separate from this literal closed-window reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOContact

open Classical MeasureTheory Boltzmann.Molecule Section5ActualAE
open scoped NNReal

noncomputable section

/-- The actual two atom-free edge pieces read the original physical
input labels throughout their complete original closed contact window. -/
theorem actualAtomFree_edgePrecollisionAt_iff_freeInput
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    [IsEmpty molecules.first.data.incidence.Atom]
    [IsEmpty molecules.second.data.incidence.Atom]
    {initial : Definition51FullConfiguration d N}
    (context : Topological.EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (query : ℝ≥0) :
    Topological.EdgePrecollisionAt context firstEdge secondEdge query ↔
      query ≤ tau ∧ Precollisional epsilon
        (Kinetic.freeTransport (query : ℝ)
          (initial (molecules.first.particleLabel
            (molecules.first.data.incidence.lineOfEdge firstEdge))))
        (Kinetic.freeTransport (query : ℝ)
          (initial (molecules.second.particleLabel
            (molecules.second.data.incidence.lineOfEdge secondEdge)))) := by
  have firstCell (time : ℝ≥0) : time ∈ definition73OvSegmentTimeCell
      (fun atom => (context.firstReduction.reduction.events.eventTime atom : ℝ))
      (molecules.first.data.incidence.maximalOvSegmentOf firstEdge) :=
    ⟨firstEdge, molecules.first.data.incidence.mem_maximalOvSegmentOf firstEdge,
      fun atom => isEmptyElim atom, fun atom => isEmptyElim atom⟩
  have secondCell (time : ℝ≥0) : time ∈ definition73OvSegmentTimeCell
      (fun atom => (context.secondReduction.reduction.events.eventTime atom : ℝ))
      (molecules.second.data.incidence.maximalOvSegmentOf secondEdge) :=
    ⟨secondEdge, molecules.second.data.incidence.mem_maximalOvSegmentOf secondEdge,
      fun atom => isEmptyElim atom, fun atom => isEmptyElim atom⟩
  have firstZero : (0 : ℝ≥0) ∈ (context.firstEdgePiece firstEdge).times :=
    (context.firstReduction.reduction.mem_segmentPiece_iff_originalTimeCell firstEdge 0
      (by rw [molecules.first.associatedTransportTime_eq]; exact zero_le)).mpr (firstCell 0)
  have secondZero : (0 : ℝ≥0) ∈ (context.secondEdgePiece secondEdge).times :=
    (context.secondReduction.reduction.mem_segmentPiece_iff_originalTimeCell secondEdge 0
      (by rw [molecules.second.associatedTransportTime_eq]; exact zero_le)).mpr (secondCell 0)
  have firstRead := (context.firstEdgePiece firstEdge).eq_freeTransport_virtualPhase firstZero
  have secondRead := (context.secondEdgePiece secondEdge).eq_freeTransport_virtualPhase secondZero
  have firstOwner := context.firstReduction.particleLines firstEdge
  have secondOwner := context.secondReduction.particleLines secondEdge
  change (context.firstEdgePiece firstEdge).particle = _ at firstOwner
  change (context.secondEdgePiece secondEdge).particle = _ at secondOwner
  rw [firstOwner, NNReal.coe_zero, Kinetic.freeTransport_zero] at firstRead
  rw [secondOwner, NNReal.coe_zero, Kinetic.freeTransport_zero] at secondRead
  have firstPhase : (context.firstEdgePiece firstEdge).virtualPhase =
      initial (molecules.first.particleLabel
        (molecules.first.data.incidence.lineOfEdge firstEdge)) := by
    exact firstRead.symm.trans
      (moleculePartialTrajectory_zero_line hd positive Lambda Gamma molecules.first initial _)
  have secondPhase : (context.secondEdgePiece secondEdge).virtualPhase =
      initial (molecules.second.particleLabel
        (molecules.second.data.incidence.lineOfEdge secondEdge)) := by
    exact secondRead.symm.trans
      (moleculePartialTrajectory_zero_line hd positive Lambda Gamma molecules.second initial _)
  rw [Topological.edgePrecollisionAt_iff_originalCoordinates,
    firstPhase, secondPhase]
  simp only [firstCell query, secondCell query, true_and]

/-- The complete original order of a sole atom contributes no additional
condition; its own actual joined-pair interaction is the whole event. -/
theorem singleAtom_paperOrderedContactEvent_iff_joinedPair
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    [Subsingleton M.molecule.data.incidence.Atom]
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (index : Definition57ExactPaperOAtomIndexing M)
    (atom : Definition57LayerOAtom M) (initial : Definition51FullConfiguration d N) :
    Topological.paperOrderedContactEvent M boundary hd positive Lambda Gamma tau index initial ↔
      Topological.JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial
        (index.joinedPair atom) := by
  constructor
  · rintro ⟨times, _order⟩
    exact times.pairEvent (index.joinedPair atom)
  · intro event
    have events : ∀ pair, Topological.JoinedPairInteractionEvent M boundary
        hd positive Lambda Gamma tau initial pair := by
      intro pair
      obtain ⟨other, rfl⟩ := index.joinedPair_surjective pair
      simpa only [Subsingleton.elim other atom] using event
    obtain ⟨times⟩ := (Topological.paperOverlapTimeRealization_nonempty_iff_pairEvents index).mpr events
    refine ⟨times, ?_⟩
    intro first second precedes _shared
    have same : second.1.1 = first.1.1 := Subsingleton.elim _ _
    rw [same] at precedes
    exact (M.molecule.wellFormed.parentAcyclic.precedes_irrefl _ precedes).elim

section ActualContact

variable {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  [singleAtom : Subsingleton M.molecule.data.incidence.Atom]
  (index : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M)


variable [firstAtoms : IsEmpty ((joinedPairMolecules M boundary (index.joinedPair atom))).first.data.incidence.Atom]
  [secondAtoms : IsEmpty ((joinedPairMolecules M boundary (index.joinedPair atom))).second.data.incidence.Atom]
  [firstLines : Subsingleton ((joinedPairMolecules M boundary (index.joinedPair atom))).first.data.incidence.Line]
  [secondLines : Subsingleton ((joinedPairMolecules M boundary (index.joinedPair atom))).second.data.incidence.Line]

include singleAtom firstAtoms secondAtoms firstLines secondLines

/-- The sole original O ordered factor is the same literal physical
free contact event. Its actual BODY contexts are produced on the same
original physical-input conull set. -/
theorem ae_actualSingleO_paperOrderedContactEvent_iff_freeContact
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      Topological.paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index initial ↔
        ∃ query : ℝ≥0, query ≤ tau.1 ∧ Precollisional epsilon
            (Kinetic.freeTransport (query : ℝ)
              (initial (((joinedPairMolecules M boundary (index.joinedPair atom))).first.particleLabel
                (((joinedPairMolecules M boundary (index.joinedPair atom))).first.data.incidence.lineOfEdge (boundary.joinedPair (index.joinedPair atom)).firstEdge))))
            (Kinetic.freeTransport (query : ℝ)
              (initial (((joinedPairMolecules M boundary (index.joinedPair atom))).second.particleLabel
                (((joinedPairMolecules M boundary (index.joinedPair atom))).second.data.incidence.lineOfEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge)))) := by
  filter_upwards [Section14ActualSingleOInteraction.ae_singleParticlePair_edgeInteraction_iff
    hd positive Lambda Gamma cap tau.1 (joinedPairMolecules M boundary (index.joinedPair atom)),
    Section14ActualAtomFreeBody.ae_actualMoleculeEvent_atomFree ((joinedPairMolecules M boundary (index.joinedPair atom))).first hd positive Lambda Gamma tau,
    Section14ActualAtomFreeBody.ae_actualMoleculeEvent_atomFree ((joinedPairMolecules M boundary (index.joinedPair atom))).second hd positive Lambda Gamma tau]
    with initial interactions firstEvent secondEvent
  obtain ⟨firstReduction⟩ := firstEvent
  obtain ⟨secondReduction⟩ := secondEvent
  let context : Topological.EdgeContext hd positive Lambda Gamma tau.1 (joinedPairMolecules M boundary (index.joinedPair atom)) initial :=
    ⟨firstReduction.toTopological, secondReduction.toTopological⟩
  rw [singleAtom_paperOrderedContactEvent_iff_joinedPair M boundary
    hd positive Lambda Gamma tau.1 index atom initial]
  constructor
  · rintro ⟨witness⟩
    obtain ⟨query, contact⟩ := (interactions witness.context (boundary.joinedPair (index.joinedPair atom)).firstEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge).mp witness.interaction
    exact ⟨query,
      (actualAtomFree_edgePrecollisionAt_iff_freeInput witness.context (boundary.joinedPair (index.joinedPair atom)).firstEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge query).mp contact⟩
  · rintro ⟨query, contact⟩
    refine ⟨⟨context, (interactions context (boundary.joinedPair (index.joinedPair atom)).firstEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge).mpr ⟨query, ?_⟩⟩⟩
    exact (actualAtomFree_edgePrecollisionAt_iff_freeInput context (boundary.joinedPair (index.joinedPair atom)).firstEdge (boundary.joinedPair (index.joinedPair atom)).secondEdge query).mpr contact

end ActualContact
end
end Boltzmann.HardSphere.Section14ActualSingleOContact
