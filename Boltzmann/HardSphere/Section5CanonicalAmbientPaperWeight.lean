module

public import Boltzmann.HardSphere.Section5CanonicalAmbientEvents
public import Boltzmann.HardSphere.Section5CanonicalPaperMarginal

/-!
# The original chronological paper weight is independent of ambient size

Transport every original O clock with its order unchanged. The source
configuration conull set precedes all matching target configurations.
Native-coordinate equality is obtained by Fubini, never by evaluating a
full-space almost-everywhere assertion on a prescribed zero section.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section
local instance ambientPaperComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {d K N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (firstBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 K)
  (secondBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (tau : PositiveLayerWidth) (index : Definition57ExactPaperOAtomIndexing M)

local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels M deleted firstBounds
  (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))
local notation "secondBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels M deleted secondBounds
  (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))

private def transport_times
    {firstInput : Definition51FullConfiguration d K} {secondInput : Definition51FullConfiguration d N}
    (compare : ∀ (pair : Definition57ExactJoinedClusterEdgePair M) (time : ℝ≥0),
      (∃ context : EdgeContext hd positive Lambda Gamma tau.1 (joinedPairMolecules M firstBoundary pair) firstInput,
        EdgeInteraction context ((firstBoundary).joinedPair pair).firstEdge ((firstBoundary).joinedPair pair).secondEdge ∧
          EdgePrecollisionAt context ((firstBoundary).joinedPair pair).firstEdge
            ((firstBoundary).joinedPair pair).secondEdge time) →
      (∃ context : EdgeContext hd positive Lambda Gamma tau.1 (joinedPairMolecules M secondBoundary pair) secondInput,
        EdgeInteraction context ((secondBoundary).joinedPair pair).firstEdge ((secondBoundary).joinedPair pair).secondEdge ∧
          EdgePrecollisionAt context ((secondBoundary).joinedPair pair).firstEdge
            ((secondBoundary).joinedPair pair).secondEdge time))
    (times : PaperOverlapTimeRealization M firstBoundary hd positive Lambda Gamma tau.1 firstInput index) :
    PaperOverlapTimeRealization M secondBoundary hd positive Lambda Gamma tau.1 secondInput index := by
  have contacts (atom : Definition57LayerOAtom M) := compare (index.joinedPair atom) (times.overlapTime atom)
    ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := times.overlapTime
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

/-- The full original BODY and ordered O-contact factor agree across
ambient sizes, on one source conull set before all matching target inputs. -/
theorem ae_canonicalAmbient_paperEvent_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput ⟨M.molecule.labels line, secondBounds line⟩ =
        firstInput ⟨M.molecule.labels line, firstBounds line⟩) →
      clusterSupportIndicator M firstBoundary hd positive Lambda Gamma tau.1 firstInput *
          definition57PropositionIndicator
            (paperOrderedContactEvent M firstBoundary hd positive Lambda Gamma tau.1 index firstInput) =
        clusterSupportIndicator M secondBoundary hd positive Lambda Gamma tau.1 secondInput *
          definition57PropositionIndicator
            (paperOrderedContactEvent M secondBoundary hd positive Lambda Gamma tau.1 index secondInput) := by
  filter_upwards [ae_canonicalAmbient_body_allInputs M deleted firstBounds secondBounds hd positive Lambda Gamma,
    ae_canonicalAmbient_timedPair_allInputs M deleted firstBounds secondBounds hd positive Lambda Gamma]
    with firstInput body contacts
  intro secondInput phases
  have event : paperOrderedContactEvent M firstBoundary hd positive Lambda Gamma tau.1 index firstInput ↔
      paperOrderedContactEvent M secondBoundary hd positive Lambda Gamma tau.1 index secondInput := by
    constructor
    · rintro ⟨times, order⟩
      exact ⟨transport_times M deleted firstBounds secondBounds hd positive Lambda Gamma tau index
        (fun pair time => (contacts secondInput phases pair tau.1 time).mp) times, order⟩
    · rintro ⟨times, order⟩
      exact ⟨transport_times M deleted secondBounds firstBounds hd positive Lambda Gamma tau index
        (fun pair time => (contacts secondInput phases pair tau.1 time).mpr) times, order⟩
  rw [body secondInput phases tau.1, propext event]

/-- Read the native chronological weight from any full physical input.
Outside coordinates may be arbitrary; all original contacts are retained. -/
theorem canonicalNativePaperWeight_readback
    (initial : Definition51FullConfiguration d N) :
    canonicalNativePaperWeight M deleted secondBounds hd positive Lambda Gamma tau index
        (canonicalPhysicalInput M secondBounds initial) =
      clusterSupportIndicator M secondBoundary hd positive Lambda Gamma tau.1 initial *
        definition57PropositionIndicator
          (paperOrderedContactEvent M secondBoundary hd positive Lambda Gamma tau.1 index initial) := by
  apply body_orderedContact_input_congr M secondBoundary hd positive Lambda Gamma tau.1
  intro label member
  obtain ⟨line, equal⟩ := (M.molecule.labels.mem_labelSet _).mp member
  have labelEq : (⟨M.molecule.labels line, secondBounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext equal
  let chart := canonicalProductCoordinates M secondBounds d
  have read : canonicalPhysicalInput M secondBounds
      (chart.symm (canonicalPhysicalInput M secondBounds initial, 0)) =
        canonicalPhysicalInput M secondBounds initial :=
    (canonicalProductCoordinates_fst M secondBounds _).symm.trans
      (congrArg Prod.fst (chart.apply_symm_apply _))
  rw [← labelEq, ← canonicalPhysicalInput_line M secondBounds
    (chart.symm (canonicalPhysicalInput M secondBounds initial, 0)) line,
    read, canonicalPhysicalInput_line]

/-- The complete chronological paper multiplier is the same native
function almost everywhere, independently of the full sector size. -/
theorem ae_canonicalNativePaperWeight_ambient_eq :
    canonicalNativePaperWeight M deleted firstBounds hd positive Lambda Gamma tau index =ᵐ[volume]
      canonicalNativePaperWeight M deleted secondBounds hd positive Lambda Gamma tau index := by
  let firstChart := canonicalProductCoordinates M firstBounds d
  let secondChart := canonicalProductCoordinates M secondBounds d
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset K M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have comparisons := ((canonicalProductCoordinates_measurePreserving M firstBounds d).symm firstChart).quasiMeasurePreserving.ae
      (ae_canonicalAmbient_paperEvent_allInputs M deleted firstBounds secondBounds hd positive Lambda Gamma tau index)
  filter_upwards [Measure.ae_ae_of_ae_prod comparisons] with native good
  obtain ⟨frozen, compare⟩ := good.exists
  let source := firstChart.symm (native, frozen)
  let target := secondChart.symm (native, 0)
  have sourceRead : canonicalPhysicalInput M firstBounds source = native :=
    (canonicalProductCoordinates_fst M firstBounds source).symm.trans
      (congrArg Prod.fst (firstChart.apply_symm_apply (native, frozen)))
  have targetRead : canonicalPhysicalInput M secondBounds target = native :=
    (canonicalProductCoordinates_fst M secondBounds target).symm.trans
      (congrArg Prod.fst (secondChart.apply_symm_apply (native, 0)))
  have phases : ∀ line, target ⟨M.molecule.labels line, secondBounds line⟩ =
      source ⟨M.molecule.labels line, firstBounds line⟩ := by
    intro line
    rw [← canonicalPhysicalInput_line M secondBounds target line,
      ← canonicalPhysicalInput_line M firstBounds source line, targetRead, sourceRead]
  have equal := compare target phases
  rw [← canonicalNativePaperWeight_readback M deleted firstBounds hd positive Lambda Gamma tau index source,
    ← canonicalNativePaperWeight_readback M deleted secondBounds hd positive Lambda Gamma tau index target,
    sourceRead, targetRead] at equal
  exact equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
