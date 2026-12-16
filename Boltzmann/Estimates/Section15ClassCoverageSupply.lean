module

public import Boltzmann.Estimates.Section6ActualTruncationSection15Source

/-!
# Section 15 class coverage: the Chapter 15 inputs of a whole class

Source: arXiv:2408.07818v3, equation (3.20) (printed page 34) and the proof of
Proposition 6.3 assuming Proposition 15.1 (printed pages 178--179).

The (3.20) readback of FRONT (`Section6ActualFullTruncationClassReadback`)
bounds the truncation error by the whole-class PLUS summed over EVERY whole
truncation class of each layer.  For one class `M` the Chapter 15 class
statement consumes:

* `TruncationQualified`, the root cap `rootCard ≤ Λ_ℓ` and `LinkQualified` of
  every Proposition 10.1 candidate of `M` (when `NoTwoOvSegments` fails, the
  PLUS of `M` vanishes instead);
* in the branch `Γ < ρ(Mℓ)` only, the same-E provenance of the top
  (`TopCoreProvenance`).

FRONT's `actualSource_zero_or_section15Candidates` supplies these inputs for a
class attained by an actual positive-prior source.  Its proof reads the source
for the provenance only.  This module states that at the level of whole
classes, for every layer, the first layer `ℓ = 1` included:

* `WholeClassTopSupplied`: the provenance clause of the quotient-out
  representative of a class.  It is vacuous off the branch `Γ < ρ(Mℓ)`
  (`wholeClassTopSupplied_of_not_large`).
* `wholeClass_zero_or_section15Candidates`: every whole class with that clause
  either has PLUS zero or has a quotient-out representative whose Proposition
  10.1 candidates (`wholeClassCandidate`) all satisfy `Section15ClassInputs`,
  which is the premise list of the Chapter 15 class statement.
* `actualSourceToWholeClass_topSupplied`: every class attained by an actual
  positive-prior source has the clause.

Nonclaims: the clause is not asserted for unattained classes, and the PLUS of
an unattained class is not claimed to vanish.  No class rate, class output or
bound of a PLUS is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15ClassCoverage

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationClassReadback
open Section15QuantitativeTree Section15QuantitativeActualTopPieceReadback
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open scoped ENNReal NNReal

noncomputable section

/-! ## The provenance clause of a whole class -/

/-- **The top clause of a whole class**: in the branch `Γ < ρ(Mℓ)`, the
quotient-out representative has the same-E provenance of its top. -/
def WholeClassTopSupplied (d : ℕ) (epsilon : ℝ) (Gamma : ℕ)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (target : ActualPositiveTruncationWholeClass caps s) : Prop :=
  TopRecollisionLarge Gamma (Quotient.out target).1 →
    Nonempty (TopCoreProvenance (Quotient.out target).1 d epsilon)

/-- Off the branch `Γ < ρ(Mℓ)` (the particle-large branch) the clause is
vacuous. -/
theorem wholeClassTopSupplied_of_not_large {d : ℕ} {epsilon : ℝ} {Gamma : ℕ}
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    {target : ActualPositiveTruncationWholeClass caps s}
    (small : ¬ TopRecollisionLarge Gamma (Quotient.out target).1) :
    WholeClassTopSupplied d epsilon Gamma target :=
  fun large => absurd large small

/-- **Attained positive-prior classes have the clause**, by FRONT's same-E
provenance of the top and the top-piece readback
(`actualWholeClass_topCoreProvenance`). -/
theorem actualSourceToWholeClass_topSupplied {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {d s : ℕ}
    (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n) (Gamma : ℕ)
    (src : ActualPositiveTruncationSource parameters i nextBound d s) :
    WholeClassTopSupplied d parameters.epsilon Gamma
      (actualPositiveTruncationSourceToWholeClass nextBound two src) :=
  fun large => actualWholeClass_topCoreProvenance nextBound two src large

/-! ## The candidates of a whole class -/

/-- The inputs of the Chapter 15 class statement for one source at the layer
`ell`: the literal Definition 3.20(4) pair, the root cap, the link
qualification, and in the branch `Γ < ρ(Mℓ)` the same-E provenance of the
top. -/
def Section15ClassInputs (parameters : Proposition325Parameters) (d : ℕ)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule) : Prop :=
  TruncationQualified (parameters.fParameters ell) source ∧
    Proposition97Blueprint.rootCard source ≤ parameters.Lambda ell.1 ∧
    LinkQualified source ∧
    (TopRecollisionLarge parameters.Gamma source →
      Nonempty (TopCoreProvenance source d parameters.epsilon))

/-- The Proposition 10.1 candidate of the quotient-out representative of a
whole class: the same incidence, layers, labels and gain, with only the
initial links normalized. -/
def wholeClassCandidate {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (target : ActualPositiveTruncationWholeClass caps s)
    (candidate : Candidate (Quotient.out target).1.molecule) : InitialGainMolecule :=
  normalizedSource (Quotient.out target).1 (Quotient.out target).2.1.1
    (Quotient.out target).2.1.2.2.2.2.2.2.1 candidate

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

/-- The provenance of a top survives the Proposition 10.1 normalization, which
keeps the incidence and the layers. -/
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

/-- Every candidate of a class with root labels `[1, s]` has exactly `s` root
lines. -/
theorem wholeClassCandidate_rootCard {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (target : ActualPositiveTruncationWholeClass caps s)
    (candidate : Candidate (Quotient.out target).1.molecule) :
    Proposition97Blueprint.rootCard (wholeClassCandidate target candidate) = s := by
  let original := Quotient.out target
  change (original.1.molecule.data.layers.linesCrossingAt
    original.1.molecule.data.layers.bounds.top).card = s
  rw [original.1.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
  change original.1.molecule.data.layers.rootLineNumber = s
  rw [← original.1.molecule.labels.card_rootLabelSet, original.2.2.2]
  simp

/-- **The Chapter 15 inputs of a whole class.**  At every layer `ell` (the
first layer included), a whole class whose quotient-out representative has the
provenance clause either has PLUS zero (when `NoTwoOvSegments` fails, by the
published whole-measure zero theorem) or every Proposition 10.1 candidate of
that representative satisfies all the inputs of the Chapter 15 class
statement.  The qualification, root cap and link clauses hold for every whole
class; only the provenance uses the clause. -/
theorem wholeClass_zero_or_section15Candidates
    {parameters : Proposition325Parameters} {d s : ℕ}
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|)
    (target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s)
    (supplied : WholeClassTopSupplied d parameters.epsilon parameters.Gamma target) :
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
      target = 0 ∨
    ∀ candidate : Candidate (Quotient.out target).1.molecule,
      Section15ClassInputs parameters d ell (wholeClassCandidate target candidate) := by
  let representative := Quotient.out target
  let original := representative.1
  by_cases noTwo : original.molecule.data.incidence.NoTwoOvSegments
  · right
    intro candidate
    obtain ⟨member, noTwoCandidate, links⟩ :=
      Section92QualifiedNormalizedErrorSource.actual_truncation_candidate_qualification
        (parameters.fParameters ell) original representative.2.1 noTwo candidate
    have dimension : 1 ≤ parameters.scaleDimension := by
      change parameters.scaleDimension = d at compatible
      rw [compatible]
      omega
    have layerBound : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
    refine ⟨(Section15QuantitativeTreeRemoval.exactIsFTruncationErrorRepresentative_iff _ _).mp member,
      ?_, ⟨noTwoCandidate, links⟩, ?_⟩
    · rw [wholeClassCandidate_rootCard]
      exact ((parameters.A_terminal_spec s).mpr logRange).trans
        ((parameters.terminal_le_A dimension layerBound).trans
          (parameters.A_le_Lambda dimension layerBound))
    · intro large
      have originalLarge : TopRecollisionLarge parameters.Gamma original := large
      obtain ⟨provenance⟩ := supplied originalLarge
      exact ⟨normalizedCoreProvenance original representative.2.1.1
        representative.2.1.2.2.2.2.2.2.1 candidate provenance⟩
  · left
    let full := representative.2.2.1
    let lowest := representative.2.1.1.symm.le
    let labels : NormalizedLineLabeling original.molecule.data.incidence := Identity.equivFin
    let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) original.molecule.wellFormed labels
      parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    let schedule := original.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
    let presentations := original.molecule.wellFormed.definition73AtomBranchPresentationFamily
    have zero := Section92OriginalPlusNoTwo.original_plus_gain_lintegral_eq_zero_of_not_noTwo
      original.molecule.data original.molecule.wellFormed hd full lowest labels presentations
      schedule parameters.tau parameters.epsilon parameters.epsilon_positive fA links original.gain noTwo
    let W : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s → ℝ≥0∞ :=
      actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
        parameters.tau fA .near
    have read : W target = W (Quotient.mk _ representative) :=
      congrArg W (Quotient.out_eq target).symm
    change W target = 0
    rw [read]
    change ENNReal.ofReal (original.gain.factor d parameters.epsilon) *
      schedule.definition73FullRegularAssociatedLIntegral full
        original.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon
        (fun state => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput full lowest labels parameters.tau fA links) state)) = 0
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral at zero ⊢
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at zero
    exact (mul_left_comm _ _ _).trans zero

end
end Boltzmann.Estimates.Section15ClassCoverage
