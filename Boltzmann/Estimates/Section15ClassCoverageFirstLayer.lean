module

public import Boltzmann.Estimates.Section15ClassCoverageSupply
public import Boltzmann.Estimates.Section6ActualZeroPriorLayerTruncationClassReadback

/-!
# Section 15 class coverage: the first layer (zero prior)

Source: arXiv:2408.07818v3, equation (3.20) at `ℓ = 1` (printed page 34, the
first bad layer of (5.96)--(5.97), printed pages 59--60), and the proof of
Proposition 6.3 assuming Proposition 15.1 (printed pages 178--179).  At
`ℓ = 1` the paper argues as at every layer, with `M<ℓ` empty: `ρ' = 0`,
`Err(0) = 0`, the `s - κ` root empty ends are removed, Case 1 applies
(Proposition 15.1 on `M1`), and the particle-large branch is paid by the time
factor.

FRONT's zero-prior readback
(`actualZeroPrior_weightedPhysicalBadMass_le_wholeClassPLUSSum`) covers the
first bad layer by all full, empty-link exact-root classes
(`FirstLayerFullFiber`).  Its cover
(`ae_firstLayer_physicalBadSource_exactRootCover`) builds each class from the
root padding of the first-bad core of an actual E certificate, then forgets
the certificate.  The Chapter 15 class statement needs that certificate as the
same-E provenance of the top.  This module keeps it:

* `FirstBadPaddingProvenance`: a one-layer molecule is isomorphic to the root
  padding of the first-bad core of an actual E certificate;
* `topEmbeddingOfSingleLayer` and `topCoreProvenance_of_singleLayer_padding`:
  in a one-layer molecule every atom is a top atom and no edge crosses the
  top, so the padding isomorphism gives `TopCoreProvenance` directly, without
  a top-layer cut;
* `ae_firstLayer_physicalBadSource_provenanceCover`: FRONT's first-layer cover
  with the provenance of the covering class retained;
* `firstLayer_weightedPhysicalBadMass_le_attainedSourceClassSum`: the
  first-layer bad mass is bounded by the PLUS source weights of the attained
  classes only (`FirstLayerAttainedFiber`);
* `actualZeroPrior_weightedPhysicalBadMass_le_suppliedClassPLUSSum`: FRONT's
  zero-prior readback with the class sum restricted to the classes carrying
  the Chapter 15 provenance clause (`WholeClassTopSupplied`).

Every proof step is FRONT's: the same physical source, root-fixed placements,
initial sector law, inverse factorials, root epsilon scale and the same
whole-class PLUS.

Nonclaims: no bound of a whole-class PLUS is proved, and nothing about
Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15ClassCoverage

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.Molecule.RawIncidence
open MoleculeData Section15 Section4ActualAE
open Section6ActualFirstLayerExactRootCover Section6ActualFirstLayerAmbientTail
open Section6ActualFirstLayerTruncationMajorant Section6ActualFullTruncationCorrelationBound
open Section6ActualFirstLayerTruncationClassSum
open Section6ActualPositiveLayerTruncationClassReadback
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Section15QuantitativeTree
open scoped NNReal ENNReal BigOperators

noncomputable section

/-! ## The first-bad provenance of a one-layer molecule -/

/-- **First-bad padding provenance**: the molecule `M` is isomorphic to the
actual root padding (output layer `outputLayer`, roots `[1, s]`) of the
first-bad core of an actual E certificate, in the first layer of width
`tau`. -/
def FirstBadPaddingProvenance (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (outputLayer s : ℕ) (M : LabeledMolecule) : Prop :=
  ∃ (N : ℕ) (current : Boltzmann.Configuration d N)
    (certificate : ExtendedDynamicsCertificate epsilon current)
    (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (localBound : query ≤ tau.1) (index : Fin regular.strictPastCollisionCount),
    Nonempty (LabeledMoleculeIso
      ((regular.section15AfterEventRegular index).section15ActualRootPadding 1 le_rfl tau
        (afterEventBound certificate regular tau localBound index)
        (regular.strictPastCollisionOrderedPair index).1.1 outputLayer s) M)

/-! ## Top embeddings into a one-layer molecule -/

/-- In a one-layer molecule every atom is a top atom. -/
theorem mem_topAtoms_of_singleLayer {data : MoleculeData}
    (single : data.layers.bounds.ellLo = data.layers.bounds.ellHi) (a : data.incidence.Atom) :
    a ∈ TopMolecule.topAtoms data := by
  apply (TopMolecule.mem_top_iff data.layers a).mpr
  have bounds := Finset.mem_Icc.mp (data.layers.atomLayer a).2
  omega

/-- In a one-layer molecule no edge crosses the top layer. -/
theorem not_toyCutCrosses_of_singleLayer {data : MoleculeData}
    (single : data.layers.bounds.ellLo = data.layers.bounds.ellHi) (e : data.incidence.Edge) :
    ¬ data.incidence.ToyCutCrosses (TopMolecule.topAtoms data) e := by
  rintro ⟨-, ⟨p, -, outside⟩⟩
  exact outside (mem_topAtoms_of_singleLayer single _)

/-- **An incidence embedding into a one-layer molecule is a top embedding**,
when every edge carries a port: all atoms and ports are top ones and every
edge keeps its form. -/
def topEmbeddingOfSingleLayer {X : RawIncidence} {data : MoleculeData}
    (single : data.layers.bounds.ellLo = data.layers.bounds.ellHi)
    (μ : Section15QuantitativeTree.IncidenceEmbedding X data.incidence)
    (hport : ∀ e, ∃ p, X.portEdge p = e) : TopEmbedding X data where
  atomEquiv := μ.atomEquiv.trans (Equiv.subtypeUnivEquiv (mem_topAtoms_of_singleLayer single)).symm
  portEquiv := μ.portEquiv.trans (Equiv.subtypeUnivEquiv
    (fun p => mem_topAtoms_of_singleLayer single (data.incidence.portAtom p))).symm
  portAtom_map p := by
    change μ.atomEquiv (X.portAtom p) = data.incidence.portAtom (μ.portEquiv p)
    exact (μ.portAtom_map p).symm
  portSide_map p := (μ.portSide_map p).symm
  portEdge_eq_iff p q := by
    change X.portEdge p = X.portEdge q ↔
      data.incidence.portEdge (μ.portEquiv p) = data.incidence.portEdge (μ.portEquiv q)
    rw [μ.portEdge_map, μ.portEdge_map]
    exact μ.edgeMap_injective.eq_iff.symm
  edge_has_port := hport
  atomKind_map a := μ.atomKind_map a
  edgeForm_map p := by
    rw [ite_eq_right (not_toyCutCrosses_of_singleLayer single _)]
    change X.edgeForm (X.portEdge p) = data.incidence.edgeForm (data.incidence.portEdge (μ.portEquiv p))
    rw [μ.portEdge_map, μ.edgeForm_map]

/-- **The same-E core provenance of a one-layer source.**  If the molecule of
a one-layer source is the root padding of the first-bad core of an actual E
certificate, the core embeds in it and matches its top `N₂`, with every atom
layer shifted by `ℓ_hi - 1`. -/
theorem topCoreProvenance_of_singleLayer_padding {d N : ℕ} {epsilon : ℝ}
    {current : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon current) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (index : Fin regular.strictPastCollisionCount)
    {source : InitialGainMolecule} (outputLayer s : ℕ)
    (padding : LabeledMoleculeIso
      ((regular.section15AfterEventRegular index).section15ActualRootPadding 1 le_rfl tau
        (afterEventBound certificate regular tau localBound index)
        (regular.strictPastCollisionOrderedPair index).1.1 outputLayer s) source.molecule)
    (single : source.molecule.data.layers.bounds.ellLo = source.molecule.data.layers.bounds.ellHi)
    (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (hT : (TopMolecule.topAtoms source.molecule.data).Nonempty) :
    Nonempty (TopCoreProvenance source d epsilon) := by
  let core := firstBadCore certificate regular tau localBound index
  let μ : Section15QuantitativeTree.IncidenceEmbedding core.data.incidence
      source.molecule.data.incidence :=
    (section15RootPaddingEmbedding core outputLayer (paperParticleLabelSet s)
      (firstBadCore_noLinks certificate regular tau localBound index)).transIso
        padding.dataIso.incidenceIso
  have hatom : Nonempty core.data.incidence.Atom := by
    obtain ⟨x, _⟩ := hT
    exact ⟨μ.atomEquiv.symm x⟩
  obtain ⟨atom⟩ := hatom
  have hnoEmpty : core.data.incidence.emptyEndEdges = ∅ :=
    core.data.incidence.section15_native_connected_no_empty core.wellFormed.linePathWellFormed
      core.wellFormed.atomsHaveTwoBottomPorts
      (ComponentRestrictionConstruction.section15Component_singleton_native _ _) atom
  let E : TopEmbedding core.data.incidence source.molecule.data :=
    topEmbeddingOfSingleLayer single μ
      (exists_port_of_noEmpty core.wellFormed.linePathWellFormed hnoEmpty)
  have hhi : 1 ≤ source.molecule.data.layers.bounds.ellHi :=
    lowest.trans source.molecule.data.layers.bounds.nonempty
  refine ⟨{
    N := N
    initial := current
    certificate := certificate
    query := regular.section15AfterEventQuery index
    regular := regular.section15AfterEventRegular index
    ell := 1
    ellPositive := le_rfl
    tau := tau
    queryBound := afterEventBound certificate regular tau localBound index
    noTerminal := regular.section15AfterEventQuery_noCollision index
    component := RawIncidence.moleculeComponentOfLine _
      (MoleculeData.WellFormed.lineEndWellFormed
        ((regular.section15AfterEventRegular index).strictPastCollisionWordMoleculeData_wellFormed
          1 le_rfl tau (afterEventBound certificate regular tau localBound index)))
      (physicalCollisionWordLineEquivIdentity
        (regular.section15AfterEventRegular index).strictPastCollisionOrderedPairs
        (regular.strictPastCollisionOrderedPair index).1.1)
    coreMatch := E.toMatch source.molecule.wellFormed
    layerShift := source.molecule.data.layers.bounds.ellHi - 1
    atomLayer_shift := ?_ }⟩
  intro a
  have htop : (E.atomEquiv a).1 ∈ TopMolecule.topAtoms source.molecule.data := (E.atomEquiv a).2
  have hlayer := (TopMolecule.mem_top_iff source.molecule.data.layers _).mp htop
  have hcore := Finset.mem_Icc.mp (core.data.layers.atomLayer a).2
  change 1 ≤ _ ∧ _ ≤ 1 at hcore
  change (source.molecule.data.layers.atomLayer (TopMolecule.atomEquiv source.molecule.data
    source.molecule.wellFormed ((E.toMatch source.molecule.wellFormed).atomEquiv a)).1).1 =
      (core.data.layers.atomLayer a).1 + (source.molecule.data.layers.bounds.ellHi - 1)
  rw [TopEmbedding.toMatch_atomEquiv, hlayer]
  omega

/-! ## The first-layer cover with its provenance -/

/-- **FRONT's first-layer cover, provenance retained.**  On one original
input conull set, the first physical bad event has an actual root-fixed
ambient injection into a full, empty-link member of the exact-root truncation
fiber whose out representative is isomorphic to the root padding of the
first-bad core of the SAME E certificate. -/
theorem ae_firstLayer_physicalBadSource_provenanceCover
    {d N : ℕ} {epsilon : ℝ} (dimension : 2 ≤ d) (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (tau : PositiveLayerWidth) (_localBound : query ≤ tau.1)
        (parameters : Definition320Parameters) (_first : parameters.ell = 1)
        (_lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
        (_gammaPositive : 1 ≤ parameters.recollisionCap)
        (s : ℕ) (_rootBound : s ≤ parameters.clusterCap parameters.ell)
        (_ambientRoots : s ≤ N),
        initial ∈ Section15.section15PhysicalBadWordSource positive (section15PhysicalSectorLabels N)
          (parameters.clusterCap parameters.ell) parameters.recollisionCap (query : ℝ) →
        ∃ fiber : Section15ExactTruncationRootFiber parameters (paperParticleLabelSet s),
          let M := (Quotient.out fiber.1).1
          M.data.IsFull ∧ M.data.incidence.linkCount = 0 ∧
          FirstBadPaddingProvenance d epsilon tau parameters.ell s M ∧
          ∃ placement : RootFixedPlacement N M,
            (fun internal => initial (placement.1 (Identity.equivFin.symm internal))) ∈
              definition73PhysicalLabeledReductionTimeSet M.data epsilon tau Identity.equivFin
                (definition73RealAssociatedTimeDomain M.data.layers tau) := by
  filter_upwards [section6_ae_firstLayer_physicalBadSource dimension positive] with initial source
  intro certificate query regular tau localBound parameters first lambdaPositive gammaPositive
    s rootBound ambientRoots bad
  obtain ⟨index, _prior, exactClass, roots, physical⟩ := source certificate query regular tau localBound
    parameters first lambdaPositive gammaPositive s rootBound ambientRoots bad
  let early := regular.section15AfterEventRegular index
  let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
    simpa only [Nat.cast_one, one_mul] using
      (regular.section15AfterEventQuery_lt_query index).le.trans localBound
  let particle := (regular.strictPastCollisionOrderedPair index).1.1
  let padded := early.section15ActualRootPadding 1 le_rfl tau earlyBound particle parameters.ell s
  let fiber : Section15ExactTruncationRootFiber parameters (paperParticleLabelSet s) :=
    ⟨Quotient.mk _ ⟨padded, exactClass⟩, roots⟩
  let M := (Quotient.out fiber.1).1
  have represented : (Quotient.mk _ ⟨padded, exactClass⟩ : ExactDefinition320FTruncationError parameters) =
      Quotient.mk _ (Quotient.out fiber.1) := (Quotient.out_eq fiber.1).symm
  obtain ⟨iso⟩ : Nonempty (LabeledMoleculeIso padded M) := Quotient.exact represented
  let particles := finCongr iso.dataIso.definition73LineCount_eq
  let labels : NormalizedLineLabeling padded.data.incidence :=
    iso.dataIso.incidenceIso.lineEquiv.trans (Identity.equivFin.trans particles.symm)
  let original := certificate.section15ActualRootPaddingParticle early 1 le_rfl tau earlyBound
    particle parameters.ell s ambientRoots
  let placement : RootFixedPlacement N M :=
    ⟨iso.dataIso.incidenceIso.lineEquiv.symm.toEmbedding.trans original, by
      intro line root
      have originalRoot : padded.data.layers.IsRootLine (iso.dataIso.incidenceIso.lineEquiv.symm line) :=
        (iso.dataIso.symm.isRootLine_iff line).mpr root
      have named := iso.rootLabel_map (iso.dataIso.incidenceIso.lineEquiv.symm line) originalRoot
      rw [Equiv.apply_symm_apply] at named
      exact (certificate.section15ActualRootPaddingParticle_label early 1 le_rfl tau earlyBound
        particle parameters.ell s ambientRoots _).trans named.symm⟩
  have full : padded.data.IsFull := by
    unfold padded RegularTrajectoryOn.section15ActualRootPadding
    exact section15WordComponentRootPadding_full _ _ _ _ _ _ _ _ _ _
  have noLinks : padded.data.incidence.linkCount = 0 := by
    change (section15RootPadding _ _ _ _).data.incidence.linkCount = 0
    exact (section15RootPadding_raw_counts _ _ _ _).2.2
  have linkCount : padded.data.incidence.linkCount = M.data.incidence.linkCount := by
    simpa only [Identity.card] using Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv
  have provenance : FirstBadPaddingProvenance d epsilon tau parameters.ell s M :=
    ⟨N, initial, certificate, query, regular, localBound, index, ⟨iso⟩⟩
  refine ⟨fiber, iso.dataIso.isFull_iff.mpr full, linkCount.symm.trans noLinks, provenance,
    placement, ?_⟩
  have moved := physicalLabeledReductionSource_iso iso.dataIso M.wellFormed tau labels Identity.equivFin
    particles (by intro line; simp only [labels, Equiv.trans_apply, Equiv.apply_symm_apply])
    _ (physical labels)
  convert moved using 1
  funext internal
  simp only [placement, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    labels, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

/-! ## The first-layer bad mass over the attained classes -/

/-- **The attained first-layer classes**: FRONT's full, empty-link exact-root
classes whose out representative is the root padding of the first-bad core
of an actual E certificate. -/
abbrev FirstLayerAttainedFiber (d : ℕ) (parameters : Proposition325Parameters) (s : ℕ) :=
  {fiber : FirstLayerFullFiber parameters s //
    FirstBadPaddingProvenance d parameters.epsilon parameters.tau 1 s (Quotient.out fiber.1.1).1}

private def representative {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) : LabeledMolecule :=
  (Quotient.out fiber.1.1).1

private theorem representative_roots {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    (representative fiber).labels.rootLabelSet (representative fiber).data.layers =
      paperParticleLabelSet s := (section15ExactTruncationRootFiber_out fiber.1).2

private theorem representative_singleLayer {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    Definition57IsSingleLayerAt 1 (representative fiber) := by
  have exactClass := (section15ExactTruncationRootFiber_out fiber.1).1
  exact ⟨exactClass.1, exactClass.2.1⟩

private theorem representative_count {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    (representative fiber).data.incidence.lineCount =
      s + (representative fiber).data.layers.nonrootLineNumber := by
  have count := (representative fiber).data.layers.rootLineNumber_add_nonrootLineNumber
  rw [rootLineNumber_eq_of_rootLabelSet_eq_Icc _ s (representative_roots fiber),
    (representative fiber).data.incidence.particleLineNumber_eq_lineCount] at count
  exact count.symm

private def physicalEvent {d : ℕ} (parameters : Proposition325Parameters) (M : LabeledMolecule) :
    Set (Configuration d M.data.incidence.lineCount) :=
  definition73PhysicalLabeledReductionTimeSet M.data parameters.epsilon parameters.tau
    Identity.equivFin (definition73RealAssociatedTimeDomain M.data.layers parameters.tau)

private def prefixMass {d q : ℕ} (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d)
    (event : Set (Configuration d q)) (N : ℕ) : ℝ≥0∞ :=
  if support : q ≤ N then
    ∫⁻ initial : Configuration d N in
      {initial | (fun particle => initial (Fin.castLE support particle)) ∈ event},
      initialSectorDensity epsilon f0 initial
  else 0

private theorem prefixMass_add {d q : ℕ} (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d)
    (event : Set (Configuration d q)) (N : ℕ) :
    prefixMass epsilon f0 event (q + N) =
      ∫⁻ initial : Configuration d (q + N) in
        {initial | (fun particle => initial (Fin.castAdd N particle)) ∈ event},
        initialSectorDensity epsilon f0 initial := by
  rw [prefixMass, dite_eq_left (Nat.le_add_right q N)]
  rfl

private def placementEvent {d N : ℕ} (parameters : Proposition325Parameters)
    (M : LabeledMolecule) (placement : RootFixedPlacement N M) : Set (Configuration d N) :=
  {initial | (fun particle => initial (placement.1 (Identity.equivFin.symm particle))) ∈
    physicalEvent parameters M}

private theorem placement_mass_eq_prefixMass
    {d N : ℕ} (parameters : Proposition325Parameters) (f0 : OneParticleProbabilityDensity d)
    (M : LabeledMolecule) (placement : RootFixedPlacement N M) :
    (∫⁻ initial : Configuration d N in placementEvent parameters M placement,
      initialSectorDensity parameters.epsilon f0 initial) =
      prefixMass parameters.epsilon f0 (physicalEvent parameters M) N := by
  have support : M.data.incidence.lineCount ≤ N := by
    simpa only [Identity.card, Fintype.card_fin] using
      Fintype.card_le_of_injective placement.1 placement.1.injective
  let prefixEmbedding : Fin M.data.incidence.lineCount ↪ Fin N :=
    ⟨Fin.castLE support, Fin.castLE_injective support⟩
  let selected : Fin M.data.incidence.lineCount ↪ Fin N :=
    Identity.equivFin.symm.toEmbedding.trans placement.1
  obtain ⟨permutation, agrees⟩ := Equiv.Perm.exists_extending_pair
    prefixEmbedding selected prefixEmbedding.injective selected.injective
  let chart := configurationRelabelMeasurableEquiv (d := d) permutation
  have preserved : MeasurePreserving chart volume volume :=
    (measurePreserving_relabelConfiguration (d := d) permutation).congr chart.measurable
      (Filter.Eventually.of_forall (fun initial =>
        (configurationRelabelMeasurableEquiv_apply permutation initial).symm))
  let event : Set (Configuration d N) :=
    {initial | (fun particle => initial (prefixEmbedding particle)) ∈ physicalEvent parameters M}
  have preimage : chart ⁻¹' event = placementEvent parameters M placement := by
    ext initial
    change (fun particle => chart initial (prefixEmbedding particle)) ∈ physicalEvent parameters M ↔ _
    have same : (fun particle => chart initial (prefixEmbedding particle)) =
        fun particle => initial (placement.1 (Identity.equivFin.symm particle)) := by
      funext particle
      rw [configurationRelabelMeasurableEquiv_apply, relabelConfiguration_apply, agrees]
      rfl
    rw [same]
    rfl
  have density (initial : Configuration d N) :
      initialSectorDensity parameters.epsilon f0 (chart initial) =
        initialSectorDensity parameters.epsilon f0 initial := by
    rw [configurationRelabelMeasurableEquiv_apply]
    exact permutationInvariant_initialSectorDensity parameters.epsilon f0 permutation initial
  rw [prefixMass, dite_eq_left support, ← preimage]
  calc
    _ = ∫⁻ initial : Configuration d N in chart ⁻¹' event,
        initialSectorDensity parameters.epsilon f0 (chart initial) :=
      lintegral_congr (fun initial => (density initial).symm)
    _ = _ := preserved.setLIntegral_comp_preimage_emb chart.measurableEmbedding _ event

private theorem placement_sum_eq_card_prefixMass
    {d s n : ℕ} (parameters : Proposition325Parameters) (f0 : OneParticleProbabilityDensity d)
    (fiber : FirstLayerFullFiber parameters s) :
    (∑' placement : RootFixedPlacement (s + n) (representative fiber),
      ∫⁻ initial : Configuration d (s + n) in
        placementEvent parameters (representative fiber) placement,
        initialSectorDensity parameters.epsilon f0 initial) =
      ((representative fiber).data.layers.nonrootLineNumber.factorial : ℝ≥0∞) *
        (n.choose (representative fiber).data.layers.nonrootLineNumber : ℝ≥0∞) *
        prefixMass parameters.epsilon f0 (physicalEvent parameters (representative fiber)) (s + n) := by
  letI := Fintype.ofFinite (RootFixedPlacement (s + n) (representative fiber))
  simp_rw [placement_mass_eq_prefixMass]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, rootFixedPlacement_card _ (representative_roots fiber),
    Nat.cast_mul, mul_assoc]

/-- FRONT's first-layer placement cover, restricted to the attained
classes. -/
private theorem firstLayer_badMass_le_attainedPlacementSum
    {d s n : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (rootBound : s ≤ parameters.Lambda 1) (f0 : OneParticleProbabilityDensity d) :
    (∫⁻ initial : Configuration d (s + n) in
      section15PhysicalBadWordSource parameters.epsilon_positive
        (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
        (parameters.tau.1 : ℝ), initialSectorDensity parameters.epsilon f0 initial) ≤
      ∑' fiber : FirstLayerAttainedFiber d parameters s,
        ∑' placement : RootFixedPlacement (s + n) (representative fiber.1),
          ∫⁻ initial : Configuration d (s + n) in
            placementEvent parameters (representative fiber.1) placement,
            initialSectorDensity parameters.epsilon f0 initial := by
  let extended := alexanderExtendedInvariantRegularRealization (N := s + n)
    hd parameters.epsilon_positive
  let event (source : Σ fiber : FirstLayerAttainedFiber d parameters s,
      RootFixedPlacement (s + n) (representative fiber.1)) : Set (Configuration d (s + n)) :=
    placementEvent parameters (representative source.1.1) source.2
  have cover : section15PhysicalBadWordSource parameters.epsilon_positive
      (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
      (parameters.tau.1 : ℝ) ≤ᵐ[volume] ⋃ source, event source := by
    filter_upwards [ae_firstLayer_physicalBadSource_provenanceCover hd parameters.epsilon_positive,
      measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null] with initial source outside
    intro bad
    let certificate : ExtendedDynamicsCertificate parameters.epsilon initial :=
      extended.certificate initial outside
    obtain ⟨fiber, full, noLinks, provenance, placement, member⟩ := source certificate
      parameters.tau.1 (certificate.regularTrajectoryOn parameters.tau.1) parameters.tau le_rfl
      (parameters.fParameters (firstLayerIndex parameters)) rfl
      (by exact (by omega : 1 ≤ 2).trans (two 1 le_rfl parameters.L_positive))
      parameters.Gamma_positive s rootBound (by change s ≤ s + n; omega) bad
    exact Set.mem_iUnion.mpr ⟨⟨⟨⟨fiber, full, noLinks⟩, provenance⟩, placement⟩, member⟩
  calc
    _ ≤ ∫⁻ initial : Configuration d (s + n) in ⋃ source, event source,
        initialSectorDensity parameters.epsilon f0 initial := lintegral_mono_set' cover
    _ ≤ ∑' source, ∫⁻ initial : Configuration d (s + n) in event source,
        initialSectorDensity parameters.epsilon f0 initial := lintegral_iUnion_le _ _
    _ = _ := by
      simpa only [event] using (ENNReal.tsum_sigma
        (fun (fiber : FirstLayerAttainedFiber d parameters s)
          (placement : RootFixedPlacement (s + n) (representative fiber.1)) =>
          ∫⁻ initial : Configuration d (s + n) in
            placementEvent parameters (representative fiber.1) placement,
            initialSectorDensity parameters.epsilon f0 initial))

private theorem class_ambientSeries_le_sourceWeight
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fiber : FirstLayerFullFiber parameters s) :
    (∑' n : ℕ, inverseFactorial n * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
      ∑' placement : RootFixedPlacement (s + n) (representative fiber),
        ∫⁻ initial : Configuration d (s + n) in
          placementEvent parameters (representative fiber) placement,
          initialSectorDensity parameters.epsilon f0 initial) ≤
      firstLayerAssociatedPLUSSourceWeight parameters f0 fiber := by
  let M := representative fiber
  let m := M.data.layers.nonrootLineNumber
  let row (n : ℕ) := inverseFactorial n * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
    ((m.factorial : ℝ≥0∞) * (n.choose m : ℝ≥0∞) *
      prefixMass parameters.epsilon f0 (physicalEvent parameters M) (s + n))
  have count : M.data.incidence.lineCount = s + m := representative_count fiber
  have unsupported : ∀ n < m, row n = 0 := by
    intro n small
    simp only [row, Nat.choose_eq_zero_of_lt small, Nat.cast_zero, mul_zero, zero_mul]
  have shift : (∑' n, row n) = ∑' N, row (m + N) := by
    have formula := Summable.sum_add_tsum_nat_add' (f := row) (k := m)
      (ENNReal.summable (f := fun N => row (N + m)))
    have zero : ∑ n ∈ Finset.range m, row n = 0 :=
      Finset.sum_eq_zero (fun n member => unsupported n (Finset.mem_range.mp member))
    rw [zero, zero_add] at formula
    simpa only [Nat.add_comm] using formula.symm
  have tail := firstLayer_physicalSource_ambientTail_le_associatedPLUSWeight
    parameters hd two f0 finite M s m (representative_roots fiber) fiber.2.1
    (representative_singleLayer fiber) fiber.2.2 count Identity.equivFin
    (AdmissibleInitialLinkFactor.ofBoundary M.wellFormed Identity.equivFin
      parameters.epsilon (fun _ => .near))
    M.wellFormed.definition73AtomBranchPresentationFamily
    M.wellFormed.parentAcyclic.definition73AtomLinearization
  have shiftedRow (N : ℕ) : row (m + N) =
      (m.factorial : ℝ≥0∞) *
        (inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
          (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          ∫⁻ initial : Configuration d (M.data.incidence.lineCount + N) in
            {initial | (fun particle => initial (Fin.castAdd N particle)) ∈ physicalEvent parameters M},
            initialSectorDensity parameters.epsilon f0 initial) := by
    have ambient : s + (m + N) = M.data.incidence.lineCount + N := by omega
    dsimp only [row]
    rw [ambient, prefixMass_add]
    ac_rfl
  calc
    _ = ∑' n, row n := by
      apply tsum_congr
      intro n
      rw [placement_sum_eq_card_prefixMass]
    _ = ∑' N, row (m + N) := shift
    _ = (m.factorial : ℝ≥0∞) *
        ∑' N : ℕ, inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
          (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          ∫⁻ initial : Configuration d (M.data.incidence.lineCount + N) in
            {initial | (fun particle => initial (Fin.castAdd N particle)) ∈ physicalEvent parameters M},
            initialSectorDensity parameters.epsilon f0 initial := by
      simp_rw [shiftedRow]
      rw [ENNReal.tsum_mul_left]
    _ ≤ (m.factorial : ℝ≥0∞) *
        (inverseFactorial m * firstLayerAssociatedPLUSSourceWeight parameters f0 fiber) := by
      have weighted := mul_le_mul_right tail (m.factorial : ℝ≥0∞)
      exact weighted.trans_eq (by
        dsimp only [firstLayerAssociatedPLUSSourceWeight]
        ac_rfl)
    _ = _ := by
      rw [← mul_assoc, inverseFactorial, ENNReal.mul_inv_cancel]
      · exact one_mul _
      · exact_mod_cast Nat.factorial_ne_zero m
      · exact ENNReal.natCast_ne_top _

/-- **The first-layer bad mass over the attained classes.**  FRONT's
`firstLayer_weightedPhysicalBadMass_le_associatedPLUSSourceClassSum` with the
source-class sum restricted to the classes that are root paddings of
first-bad cores of actual E certificates.  Same physical source, ambient
sectors, inverse tail factorials, root epsilon factor and spectators. -/
theorem firstLayer_weightedPhysicalBadMass_le_attainedSourceClassSum
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (rootBound : s ≤ parameters.Lambda 1) :
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      (∑' n : ℕ, inverseFactorial n *
        ∫⁻ initial : Configuration d (s + n) in
          section15PhysicalBadWordSource parameters.epsilon_positive
            (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
            (parameters.tau.1 : ℝ), initialSectorDensity parameters.epsilon f0 initial) ≤
      ∑' fiber : FirstLayerAttainedFiber d parameters s,
        firstLayerAssociatedPLUSSourceWeight parameters f0 fiber.1 := by
  rw [ENNReal.ofReal_pow parameters.epsilon_positive.le, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n : ℕ, ∑' fiber : FirstLayerAttainedFiber d parameters s,
        inverseFactorial n * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          ∑' placement : RootFixedPlacement (s + n) (representative fiber.1),
            ∫⁻ initial : Configuration d (s + n) in
              placementEvent parameters (representative fiber.1) placement,
              initialSectorDensity parameters.epsilon f0 initial := by
      apply ENNReal.tsum_le_tsum
      intro n
      have bound := firstLayer_badMass_le_attainedPlacementSum (n := n) parameters hd two
        rootBound f0
      have weighted := mul_le_mul_right bound
        ((ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) * inverseFactorial n)
      calc
        _ = ((ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) * inverseFactorial n) *
            (∫⁻ initial : Configuration d (s + n) in
              section15PhysicalBadWordSource parameters.epsilon_positive
                (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
                (parameters.tau.1 : ℝ), initialSectorDensity parameters.epsilon f0 initial) := by
          ac_rfl
        _ ≤ _ := by
          apply weighted.trans_eq
          rw [ENNReal.tsum_mul_left]
          ac_rfl
    _ = ∑' fiber : FirstLayerAttainedFiber d parameters s, ∑' n : ℕ,
        inverseFactorial n * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          ∑' placement : RootFixedPlacement (s + n) (representative fiber.1),
            ∫⁻ initial : Configuration d (s + n) in
              placementEvent parameters (representative fiber.1) placement,
              initialSectorDensity parameters.epsilon f0 initial := ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum (fun fiber =>
      class_ambientSeries_le_sourceWeight parameters hd two f0 finite fiber.1)

/-! ## The zero-prior readback over supplied classes -/

private def zeroPriorWholeRepresentative {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    ActualPositiveTruncationWholeRepresentative (parameters.fParameters (firstLayerIndex parameters)) s :=
  ⟨InitialGainMolecule.ofMolecule (representative fiber),
    (InitialGainMolecule.ofMolecule_exactIsFTruncationErrorRepresentative _ _).mpr
      (section15ExactTruncationRootFiber_out fiber.1).1,
    fiber.2.1, (section15ExactTruncationRootFiber_out fiber.1).2⟩

private def zeroPriorSourceToWholeClass {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    ActualPositiveTruncationWholeClass (parameters.fParameters (firstLayerIndex parameters)) s :=
  Quotient.mk _ (zeroPriorWholeRepresentative fiber)

private theorem zeroPriorSourceToWholeClass_injective
    {parameters : Proposition325Parameters} {s : ℕ} :
    Function.Injective (zeroPriorSourceToWholeClass (parameters := parameters) (s := s)) := by
  intro first second equal
  obtain ⟨iso⟩ : InitialGainMoleculeEquivalent
      (zeroPriorWholeRepresentative first).1 (zeroPriorWholeRepresentative second).1 :=
    Quotient.exact equal
  apply Subtype.ext
  apply Subtype.ext
  calc
    first.1.1 = Quotient.mk _ (Quotient.out first.1.1) := (Quotient.out_eq first.1.1).symm
    _ = Quotient.mk _ (Quotient.out second.1.1) := Quotient.sound ⟨iso.moleculeIso⟩
    _ = second.1.1 := Quotient.out_eq second.1.1

private theorem zeroPrior_sourceWeight_eq_rootScale_wholeClassPLUS
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fiber : FirstLayerFullFiber parameters s) :
    firstLayerAssociatedPLUSSourceWeight parameters f0 fiber =
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
          parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
          (zeroPriorSourceToWholeClass fiber) := by
  have original := firstLayerAssociatedPLUSSourceWeight_eq_fullRegularAssociatedLIntegral
    parameters hd two f0 finite fiber
  dsimp only at original
  rw [original]
  congr 1
  symm
  change ENNReal.ofReal ((zeroPriorWholeRepresentative fiber).1.gain.factor d parameters.epsilon) * _ = _
  have factor_one : (zeroPriorWholeRepresentative fiber).1.gain.factor d parameters.epsilon = 1 := by
    change (InitialGainSet.empty (representative fiber).data).factor d parameters.epsilon = 1
    exact InitialGainSet.empty_factor _ _ _
  rw [factor_one, ENNReal.ofReal_one, one_mul]
  rfl

/-- **Attained first-layer classes have the provenance clause.**  The class
of an attained first-layer fiber is a one-layer class whose out
representative is isomorphic to the root padding of a first-bad core. -/
private theorem zeroPriorSourceToWholeClass_topSupplied
    {d : ℕ} {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerAttainedFiber d parameters s) :
    WholeClassTopSupplied d parameters.epsilon parameters.Gamma
      (zeroPriorSourceToWholeClass fiber.1) := by
  intro large
  let target := zeroPriorSourceToWholeClass fiber.1
  let out := Quotient.out target
  obtain ⟨iso⟩ : InitialGainMoleculeEquivalent (zeroPriorWholeRepresentative fiber.1).1 out.1 :=
    Quotient.exact (Quotient.out_eq target).symm
  obtain ⟨N, current, certificate, query, regular, localBound, index, ⟨padding⟩⟩ := fiber.2
  have lowest : out.1.molecule.data.layers.bounds.ellLo = 1 := out.2.1.1
  have highest : out.1.molecule.data.layers.bounds.ellHi = 1 := out.2.1.2.1
  exact topCoreProvenance_of_singleLayer_padding certificate regular parameters.tau localBound
    index 1 s (padding.trans iso.moleculeIso) (lowest.trans highest.symm) lowest.symm.le
    (topAtoms_nonempty_of_large large)

private theorem zeroPrior_root_le_firstLambda
    {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (s : ℕ) (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    s ≤ parameters.Lambda 1 := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    rw [compatible]
    omega
  exact ((parameters.A_terminal_spec s).mpr logRange).trans
    ((parameters.terminal_le_A dimension parameters.L_positive).trans
      (parameters.A_le_Lambda dimension parameters.L_positive))

/-- **The zero-prior readback over the supplied classes.**  FRONT's
`actualZeroPrior_weightedPhysicalBadMass_le_wholeClassPLUSSum` with the class
sum restricted to the first-layer classes that carry the Chapter 15
provenance clause.  The first bad layer, its physical initial-sector
normalization, the ambient volume, all factorials and the root epsilon scale
are FRONT's. -/
theorem actualZeroPrior_weightedPhysicalBadMass_le_suppliedClassPLUSSum
    {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
    let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
    rootScale * (∑' n : ℕ, inverseFactorial n *
      ∫⁻ current : Configuration d (s + n) in
        section15PhysicalBadWordSource parameters.epsilon_positive
          (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
          (parameters.tau.1 : ℝ),
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 0 f0 (s + n) current|) ≤
      rootScale * (∑' target : ActualPositiveTruncationWholeClass
        (parameters.fParameters (firstLayerIndex parameters)) s,
        {target | WholeClassTopSupplied d parameters.epsilon parameters.Gamma target}.indicator
          W target) := by
  dsimp only
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let W : ActualPositiveTruncationWholeClass (parameters.fParameters (firstLayerIndex parameters)) s →
      ℝ≥0∞ :=
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
  let supplied : Set (ActualPositiveTruncationWholeClass
      (parameters.fParameters (firstLayerIndex parameters)) s) :=
    {target | WholeClassTopSupplied d parameters.epsilon parameters.Gamma target}
  let attainedClass (fiber : FirstLayerAttainedFiber d parameters s) :=
    zeroPriorSourceToWholeClass fiber.1
  have attainedInjective : Function.Injective attainedClass := fun first second equal =>
    Subtype.ext (zeroPriorSourceToWholeClass_injective equal)
  have initialRead (N : ℕ) (current : Configuration d N) :
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
        parameters.Gamma parameters.tau.1 0 f0 N current| =
      initialSectorDensity parameters.epsilon f0 current := by
    change ENNReal.ofReal |(initialSectorDensity parameters.epsilon f0 current).toReal| = _
    rw [abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (section4_initialSectorDensity_ne_top
        parameters.epsilon_positive f0 finite current)]
  have original := firstLayer_weightedPhysicalBadMass_le_attainedSourceClassSum
    parameters hd two f0 finite s (zeroPrior_root_le_firstLambda parameters compatible hd s logRange)
  have sameWeight (fiber : FirstLayerAttainedFiber d parameters s) :
      W (attainedClass fiber) = supplied.indicator W (attainedClass fiber) :=
    (Set.indicator_of_mem (zeroPriorSourceToWholeClass_topSupplied fiber) W).symm
  have classBound : (∑' fiber : FirstLayerAttainedFiber d parameters s,
      supplied.indicator W (attainedClass fiber)) ≤
      ∑' target : ActualPositiveTruncationWholeClass
        (parameters.fParameters (firstLayerIndex parameters)) s, supplied.indicator W target :=
    ENNReal.tsum_comp_le_tsum_of_injective attainedInjective (supplied.indicator W)
  calc
    _ ≤ ∑' fiber : FirstLayerAttainedFiber d parameters s,
        firstLayerAssociatedPLUSSourceWeight parameters f0 fiber.1 := by
      simpa only [initialRead] using original
    _ = ∑' fiber : FirstLayerAttainedFiber d parameters s,
        rootScale * supplied.indicator W (attainedClass fiber) := by
      apply tsum_congr
      intro fiber
      rw [← sameWeight fiber]
      exact zeroPrior_sourceWeight_eq_rootScale_wholeClassPLUS parameters hd two f0 finite fiber.1
    _ = rootScale * (∑' fiber : FirstLayerAttainedFiber d parameters s,
        supplied.indicator W (attainedClass fiber)) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl classBound

end
end Boltzmann.Estimates.Section15ClassCoverage
