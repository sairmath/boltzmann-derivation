module

public import Boltzmann.Estimates.Section15QuantitativeActualTopPieceReadback
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalRepresentative
public import Boltzmann.Estimates.Section92QualifiedNormalizedErrorSource

/-!
# Actual truncation sources entering the Section 15 class argument

Keep the attained positive-prior source, its corrected gain, and its actual
E certificate. The published 10.1 candidates change only initial links.
Their literal incidence and layers give an incidence match between the two
top molecules, preserving the core's layer shift without a link isomorphism.
The published whole-measure zero theorem removes a NoTwo violation; the
remaining candidates have the actual Section 15 qualification and root cap.
This supplies the source predecessor of Proposition 6.3. No class rate,
caps producer, or provenance for an unattained whole class is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualTruncationSection15Source

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationClassReadback
open Section15QuantitativeTree Section15QuantitativeActualTopPieceReadback
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open scoped ENNReal NNReal

noncomputable section

private def normalizedTopEmbedding (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    TopEmbedding (TopMolecule.topMolecule original.molecule.data
      original.molecule.wellFormed).incidence
      (normalizedSource original lowest forest candidate).molecule.data where
  atomEquiv := TopMolecule.atomEquiv original.molecule.data original.molecule.wellFormed
  portEquiv := TopMolecule.portEquiv original.molecule.data original.molecule.wellFormed
  portAtom_map p := (TopMolecule.port_incidence original.molecule.data
    original.molecule.wellFormed p).1
  portSide_map p := (TopMolecule.port_incidence original.molecule.data
    original.molecule.wellFormed p).2.1
  portEdge_eq_iff := TopMolecule.portEdge_eq_iff original.molecule.data original.molecule.wellFormed
  edge_has_port := TopMolecule.exists_port_of_edge original.molecule.data original.molecule.wellFormed
  atomKind_map _ := rfl
  edgeForm_map := TopMolecule.port_edgeForm original.molecule.data original.molecule.wellFormed

private def normalizedTopMatch (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    IncidenceMatch (TopMolecule.topMolecule original.molecule.data
      original.molecule.wellFormed).incidence
      (TopMolecule.topMolecule (normalizedSource original lowest forest candidate).molecule.data
        (normalizedSource original lowest forest candidate).molecule.wellFormed).incidence :=
  (normalizedTopEmbedding original lowest forest candidate).toMatch
    (normalizedSource original lowest forest candidate).molecule.wellFormed

private theorem normalizedTopMatch_atomLayer (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (atom : (TopMolecule.topMolecule original.molecule.data original.molecule.wellFormed).incidence.Atom) :
    ((TopMolecule.topMolecule (normalizedSource original lowest forest candidate).molecule.data
      (normalizedSource original lowest forest candidate).molecule.wellFormed).layers.atomLayer
        ((normalizedTopMatch original lowest forest candidate).atomEquiv atom)).1 =
      ((TopMolecule.topMolecule original.molecule.data original.molecule.wellFormed).layers.atomLayer atom).1 := by
  change (original.molecule.data.layers.atomLayer
    (TopMolecule.atomEquiv (normalizedSource original lowest forest candidate).molecule.data
      (normalizedSource original lowest forest candidate).molecule.wellFormed
      (((normalizedTopEmbedding original lowest forest candidate).toMatch
        (normalizedSource original lowest forest candidate).molecule.wellFormed).atomEquiv atom)).1).1 = _
  rw [TopEmbedding.toMatch_atomEquiv]
  rfl

private def normalizedCoreProvenance {d : ℕ} {epsilon : ℝ} (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) (provenance : TopCoreProvenance original d epsilon) :
    TopCoreProvenance (normalizedSource original lowest forest candidate) d epsilon where
  N := provenance.N
  initial := provenance.initial
  certificate := provenance.certificate
  query := provenance.query
  regular := provenance.regular
  ell := provenance.ell
  ellPositive := provenance.ellPositive
  tau := provenance.tau
  queryBound := provenance.queryBound
  noTerminal := provenance.noTerminal
  component := provenance.component
  coreMatch := provenance.coreMatch.trans (normalizedTopMatch original lowest forest candidate)
  layerShift := provenance.layerShift
  atomLayer_shift atom := by
    change ((TopMolecule.topMolecule (normalizedSource original lowest forest candidate).molecule.data
      (normalizedSource original lowest forest candidate).molecule.wellFormed).layers.atomLayer
      ((normalizedTopMatch original lowest forest candidate).atomEquiv
        (provenance.coreMatch.atomEquiv atom))).1 = _
    rw [normalizedTopMatch_atomLayer]
    exact provenance.atomLayer_shift atom

section Actual

variable {parameters : Proposition325Parameters} {i : PositiveCumulantLayerIndex parameters.L}
  {d s : ℕ} (nextBound : i.1 + 1 ≤ parameters.L)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)

/-- The actual 10.1 candidate retains the attained source's incidence,
layers, labels and selected gain; only its initial links are normalized. -/
def actualSourceSection15Candidate
    (src : ActualPositiveTruncationSource parameters i nextBound d s)
    (candidate : Candidate (actualPositiveTruncationSourceRepresentative nextBound two src).1.molecule) :
    InitialGainMolecule :=
  let original := actualPositiveTruncationSourceRepresentative nextBound two src
  normalizedSource original.1 original.2.1.1 original.2.1.2.2.2.2.2.2.1 candidate

private theorem actualCandidate_rootCard
    (src : ActualPositiveTruncationSource parameters i nextBound d s)
    (candidate : Candidate (actualPositiveTruncationSourceRepresentative nextBound two src).1.molecule) :
    Proposition97Blueprint.rootCard (actualSourceSection15Candidate nextBound two src candidate) = s := by
  let original := actualPositiveTruncationSourceRepresentative nextBound two src
  change (original.1.molecule.data.layers.linesCrossingAt original.1.molecule.data.layers.bounds.top).card = s
  rw [original.1.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
  change original.1.molecule.data.layers.rootLineNumber = s
  rw [← original.1.molecule.labels.card_rootLabelSet, original.2.2.2]
  simp

private theorem actualCandidate_coreProvenance {Gamma : ℕ}
    (src : ActualPositiveTruncationSource parameters i nextBound d s)
    (candidate : Candidate (actualPositiveTruncationSourceRepresentative nextBound two src).1.molecule)
    (large : TopRecollisionLarge Gamma (actualSourceSection15Candidate nextBound two src candidate)) :
    Nonempty (TopCoreProvenance (actualSourceSection15Candidate nextBound two src candidate) d
      parameters.epsilon) := by
  let original := actualPositiveTruncationSourceRepresentative nextBound two src
  have originalLarge : TopRecollisionLarge Gamma original.1 := large
  obtain ⟨provenance⟩ := actualSource_topCoreProvenance nextBound two src originalLarge
  exact ⟨normalizedCoreProvenance original.1 original.2.1.1
    original.2.1.2.2.2.2.2.2.1 candidate provenance⟩

/-- Every actual source either contributes zero to its original complete
whole-class PLUS or supplies all the actual candidates required by Section
15. NoTwo, regular links and the E-core match are produced here, rather
than added as endpoint premises. The original physical tau and gain remain. -/
theorem actualSource_zero_or_section15Candidates
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|)
    (src : ActualPositiveTruncationSource parameters i nextBound d s) :
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
      (actualPositiveTruncationSourceToWholeClass nextBound two src) = 0 ∨
    ∀ candidate : Candidate (actualPositiveTruncationSourceRepresentative nextBound two src).1.molecule,
      TruncationQualified (parameters.fParameters (nextIndex i nextBound))
        (actualSourceSection15Candidate nextBound two src candidate) ∧
      Proposition97Blueprint.rootCard (actualSourceSection15Candidate nextBound two src candidate) ≤
        parameters.Lambda (i.1 + 1) ∧
      LinkQualified (actualSourceSection15Candidate nextBound two src candidate) ∧
      (TopRecollisionLarge parameters.Gamma (actualSourceSection15Candidate nextBound two src candidate) →
        Nonempty (TopCoreProvenance (actualSourceSection15Candidate nextBound two src candidate) d
          parameters.epsilon)) := by
  let original := actualPositiveTruncationSourceRepresentative nextBound two src
  by_cases noTwo : original.1.molecule.data.incidence.NoTwoOvSegments
  · right
    intro candidate
    obtain ⟨member, noTwoCandidate, links⟩ :=
      Section92QualifiedNormalizedErrorSource.actual_truncation_candidate_qualification
        (parameters.fParameters (nextIndex i nextBound)) original.1 original.2.1 noTwo candidate
    have dimension : 1 ≤ parameters.scaleDimension := by
      change parameters.scaleDimension = d at compatible
      rw [compatible]
      omega
    refine ⟨(Section15QuantitativeTreeRemoval.exactIsFTruncationErrorRepresentative_iff _ _).mp member,
      ?_, ⟨noTwoCandidate, links⟩, actualCandidate_coreProvenance nextBound two src candidate⟩
    rw [actualCandidate_rootCard]
    exact ((parameters.A_terminal_spec s).mpr logRange).trans
      ((parameters.terminal_le_A dimension nextBound).trans
        (parameters.A_le_Lambda dimension nextBound))
  · left
    let full := original.2.2.1
    let lowest := original.2.1.1.symm.le
    let labels : NormalizedLineLabeling original.1.molecule.data.incidence := Identity.equivFin
    let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) original.1.molecule.wellFormed labels
      parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let schedule := original.1.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
    let presentations := original.1.molecule.wellFormed.definition73AtomBranchPresentationFamily
    have zero := Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      original.1.molecule.data original.1.molecule.wellFormed hd full lowest labels presentations
      schedule parameters.tau parameters.epsilon parameters.epsilon_positive fA links original.1.gain noTwo
    change ENNReal.ofReal (original.1.gain.factor d parameters.epsilon) *
      schedule.definition73FullRegularAssociatedLIntegral full
        original.1.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon
        (fun state => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full lowest labels parameters.tau fA links) state)) = 0
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral at zero ⊢
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at zero
    exact (mul_left_comm _ _ _).trans zero

end Actual

end
end Boltzmann.Estimates.Section6ActualTruncationSection15Source
