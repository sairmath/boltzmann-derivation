module

public import Boltzmann.Molecule.CompletedPrescribedReduction
public import Boltzmann.Molecule.Definition73OriginalTargetPrefixGridLayers

/-!
# The actual strict prefix in the partial first layer

The authorized completion of Definition 3.17 / Footnote 6 uses one physical
layer for 0 < query <= tau. Its actual strict word retains every earlier
collision and every original physical line. The genuine associated word
reduction is relayered at the ORIGINAL tau, with all event windows [0,query]
and with its actual clock, maximal pieces and incidences unchanged.

This supplies real geometry for the corrected positive first band,
including histories with earlier collisions; zero time remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed
open Boltzmann.HardSphere Classical
open scoped NNReal
noncomputable section

private theorem castMaximalPiece_particle
    {d N : ℕ} {trajectory : RawTrajectory d N} {first last : ℝ≥0}
    (same : first = last) (piece : MaximalTrajectoryLinearPiece trajectory first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece trajectory) same)) piece).1.particle =
      piece.1.particle := by
  subst last
  rfl

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word

variable (hd : 2 ≤ d) (queryPos : 0 < query) (beforeGrid : query ≤ tau.1)

/-- The complete first-band reduction has the original width and actual
query; the auxiliary word width is used only inside its proved construction. -/
def firstBandOriginalTargetPrefixReduction :
    CompletedPrescribedTopologicalReduction
      ((Regular).strictPastCollisionWordPrescribedMoleculeData 1 (by omega) tau)
      epsilon (historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) query))
      tau.1 query := by
  let actual := definition73OriginalTargetPrefixWordReduction hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd queryPos
  let prescribed := (Regular).strictPastCollisionWordPrescribedMoleculeData 1 (by omega) tau
  refine actual.toCompletedPrescribedWithLayers prescribed.layers prescribed.links tau.1 query rfl tau.2
    (definition73OriginalTargetPrefixWordReduction_horizon hWF labels presentations
      tau hepsilon state hregular hD hinjective query queryPos)
    ((Regular).strictPastCollisionWordPrescribedMoleculeData_wellFormed 1 (by omega) tau)
    (by
      change InCompletedPrescribedLayerBand 1 tau.1 query
      exact ⟨le_rfl, by simpa using queryPos, by simpa using beforeGrid⟩) ?_
  intro atom
  rw [definition73OriginalTargetPrefixWordReduction_eventTime hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd queryPos atom]
  exact (Regular).strictPastCollisionWordPrescribedMoleculeData_layer_time 1 (by omega) tau atom

/-- The partial-first-layer construction preserves the actual strict-word
clock at every event, without rescaling physical time. -/
theorem firstBandOriginalTargetPrefixReduction_eventTime (atom : (WordRaw).Atom) :
    (firstBandOriginalTargetPrefixReduction hWF hC firstLayer labels presentations
      tau hepsilon state hregular hD hinjective query hd queryPos beforeGrid).events.eventTime atom =
        (Regular).strictPastCollisionWordAtomTime atom := by
  unfold firstBandOriginalTargetPrefixReduction
  rw [AssociatedTopologicalReduction.toCompletedPrescribedWithLayers_eventTime]
  exact definition73OriginalTargetPrefixWordReduction_eventTime hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd queryPos atom

/-- The actual first-band C-candidate, with all original physical particles. -/
def firstBandOriginalTargetPrefixCandidate :
    CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) query))
      tau.1 query where
  data := (Regular).strictPastCollisionWordPrescribedMoleculeData 1 (by omega) tau
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule Word
  reduction := firstBandOriginalTargetPrefixReduction hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd queryPos beforeGrid

local notation "WordC" => physicalCollisionWordRawIncidence_isCMolecule Word
local notation "WordLabels" => RegularTrajectoryOn.strictPastCollisionWordLineLabeling Regular
local notation "LineEquiv" => definition73OriginalTargetPrefixLineEquiv
  hWF labels presentations tau hepsilon state hregular hD hinjective query
local notation "Candidate" => firstBandOriginalTargetPrefixCandidate
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
    hd queryPos beforeGrid

/-- The genuine actual prescribed candidate has the SAME original physical
line correspondence on ALL lines, including those with no retained atom. -/
def firstBandOriginalTargetPrefixCandidate_lineRealization :
    CompletedPrescribedCandidateLineRealization labels Candidate := by
  refine { lineEquiv := LineEquiv, particleLabel_map := ?_ }
  intro segment
  have owner := (definition73OriginalTargetPrefixWordReduction_segmentPieceEquiv_spec
    hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
      hd queryPos segment).1
  have particle : ((Candidate).reduction.segmentPieceEquiv segment).1.particle =
      WordLabels ((WordRaw).lineOfEdge ((WordC).cSkeletonEdgeEquivEdge segment)) := by
    change ((firstBandOriginalTargetPrefixReduction hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query hd queryPos beforeGrid).segmentPieceEquiv segment).1.particle = _
    unfold firstBandOriginalTargetPrefixReduction
    rw [AssociatedTopologicalReduction.toCompletedPrescribedWithLayers_segmentPieceEquiv]
    exact (castMaximalPiece_particle
      (definition73OriginalTargetPrefixWordReduction_horizon hWF labels presentations tau
        hepsilon state hregular hD hinjective query queryPos) _).trans owner
  have firstEdge := (WordC).orientedCSkeletonEdge_firstEdge
    (Candidate).reduction.moleculeWellFormed.linePathWellFormed segment
  have edgeParticle :
      labels (LineEquiv ((WordRaw).lineOfEdge
        ((WordRaw).orientedCSkeletonEdge
          (Candidate).reduction.moleculeWellFormed.linePathWellFormed segment).firstEdge)) =
        WordLabels ((WordRaw).lineOfEdge ((WordC).cSkeletonEdgeEquivEdge segment)) := by
    refine (congrArg (fun edge : (WordRaw).Edge => labels (LineEquiv
      ((WordRaw).lineOfEdge edge))) firstEdge).trans ?_
    change labels (labels.symm ((physicalCollisionWordLineEquivIdentity Word).symm
      ((WordRaw).lineOfEdge ((WordC).cSkeletonEdgeEquivEdge segment)))) = _
    exact labels.apply_symm_apply _
  exact particle.trans edgeParticle.symm


end
end Boltzmann.Molecule.MoleculeData.WellFormed
