module

public import Boltzmann.HardSphere.Section14ActualFullSourceLeadingOInteraction
public import Boltzmann.HardSphere.Section5TracePaperPairSupport
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original ordered contacts on the full-source leading branch

The original full-source trace retains every phase and clock. Zero original
recollision number and the original strict particle cutoff are read from the
actual fixed-root paper branch, without a fixed end on this source.
The whole-domain source retains all untouched complement coordinates.
One canonical component-witness family supplies every old O interaction and
its original absolute clock. The genuine trace reader transports those SAME
timed events to the paper joined pairs. The original time domain then supplies
the literal ordering clause, without selecting another family or contact time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualFullSourceLeadingOrderedContact

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological
open scoped NNReal

noncomputable section

private def originalOrigin {ell : ℕ} (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private def originalPhysicalInitial {ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def originalAmbientInitial {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates M bounds d).symm (originalPhysicalInitial M tau input.1, input.2)

/-- On the original leading BODY support, genuine paper O contacts exist
with the SAME original absolute clocks and the literal original order.
The conull source is the original whole time domain times all untouched
complement coordinates, before any contact realization is chosen. -/
theorem ae_originalFullSourceLeading_BODY_orderedContact
    {N ell d : ℕ} {earlier : MoleculeData.Definition320TParameters}
    (base : Definition55FullOneLayerCMolecule N ell) (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {overlapSchedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G overlapSchedule M.molecule)
    (rhoZero : M.molecule.data.incidence.recollisionNumber M.molecule.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.molecule.data.incidence.lineCount < earlier.clusterCap)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (linearization : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (indexing : Definition57ExactPaperOAtomIndexing M) :
    ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
        Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
        ∂(((linearization.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume),
      let initial := originalAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input
      clusterSupportIndicator M (definition510CreationTrace_carrierBoundary M trace)
        hd positive earlier.clusterCap earlier.recollisionCap tau.1 initial ≠ 0 →
      ∃ times : PaperOverlapTimeRealization M (definition510CreationTrace_carrierBoundary M trace)
          hd positive earlier.clusterCap earlier.recollisionCap tau.1 initial indexing,
        (∀ atom : Definition57LayerOAtom M,
          (times.overlapTime atom : ℝ) + ((ell : ℝ) - 1) * (tau.1 : ℝ) = input.1.2 atom.1.1) ∧
        Definition57OverlapOrderEvent M times.overlapTime := by
  let joint := linearization.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have states : ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
      ∂((joint.restrict domain).prod volume), input.1 ∈ domain :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableDomain)
  have contacts := Section14ActualFullSourceLeadingOInteraction.ae_originalFullSourceLeading_BODY_oldO_interaction
    (earlier := earlier) base M trace rhoZero particleCap hd positive tau linearization presentations
  filter_upwards [states, contacts] with input inDomain contact
  dsimp only
  intro body
  have timeDomain : input.1.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau := inDomain
  obtain ⟨witnesses, oldContacts⟩ := contact body
  choose time clock interaction precollision using oldContacts
  let initial := originalAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input
  let boundary := definition510CreationTrace_carrierBoundary M trace
  have joinedContacts (atom : Definition57LayerOAtom M) :
      ∃ context : EdgeContext hd positive earlier.clusterCap earlier.recollisionCap tau.1
          (Section5ActualAE.joinedPairMolecules M boundary (indexing.joinedPair atom)) initial,
        EdgeInteraction context (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
            (boundary.joinedPair (indexing.joinedPair atom)).secondEdge ∧
          EdgePrecollisionAt context (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
            (boundary.joinedPair (indexing.joinedPair atom)).secondEdge (time atom.1) := by
    apply (creationTrace_joinedPairTimedEvent_iff base M trace hd positive
      earlier.clusterCap earlier.recollisionCap tau.1 initial indexing atom (time atom.1)).mpr
    exact ⟨canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet atom.1).1,
      interaction atom.1, precollision atom.1⟩
  let times : PaperOverlapTimeRealization M boundary hd positive earlier.clusterCap
      earlier.recollisionCap tau.1 initial indexing := {
    interaction := fun atom =>
      ⟨Classical.choose (joinedContacts atom), (Classical.choose_spec (joinedContacts atom)).1⟩
    overlapTime := fun atom => time atom.1
    actualPrecollision := fun atom => (Classical.choose_spec (joinedContacts atom)).2 }
  refine ⟨times, ?_, ?_⟩
  · intro atom
    exact clock atom.1
  · intro first second precedes _shared
    have less := definition73RealAssociatedTimeDomain_time_lt_of_precedes timeDomain precedes
    change time first.1 < time second.1
    apply NNReal.coe_lt_coe.mp
    have firstClock := clock first.1
    have secondClock := clock second.1
    linarith

end

end Boltzmann.HardSphere.Section14ActualFullSourceLeadingOrderedContact
