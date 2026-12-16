module

public import Boltzmann.Estimates.Section6ActualFirstLayerExactRootCover
public import Boltzmann.Estimates.Section6ActualFirstLayerAmbientTail
public import Boltzmann.Estimates.Section6ActualFullTruncationCorrelationBound
public import Mathlib.Logic.Equiv.Fintype

/-!
# The original first-layer bad mass in its finite actual PLUS source classes

The uniform original-input cover, true root-fixed injection cardinality,
permutation symmetry of the original sector law, and the retained spectator
normalization are combined here. The complete ambient tail remains in the
left side. The right side is the SAME finite corrected exact-root quotient,
restricted to its full representatives with empty initial links, with its
actual approved-PLUS physical source weight. Its coefficient is one.

This is an actual source functional, not an identification with an independent
legacy geometric class norm. Every root spectator is retained. The factor two
belongs to the previously proved original error-to-bad-mass estimate and is
inserted only in the final actual signed-correlation consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstLayerTruncationClassSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Section6ActualFirstLayerExactRootCover Section6ActualFirstLayerAmbientTail
open Section6ActualFirstLayerTruncationMajorant Section6ActualFullTruncationCorrelationBound
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The literal first positive layer in the original parameter family. -/
def firstLayerIndex (parameters : Proposition325Parameters) :
    PositiveCumulantLayerIndex parameters.L :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, parameters.L_positive⟩⟩

/-- Only the full, empty-link classes actually supplied by the first bad
history. The carrier is a subtype of the SAME corrected exact-root quotient. -/
abbrev FirstLayerFullFiber (parameters : Proposition325Parameters) (s : ℕ) :=
  {fiber : Section15ExactTruncationRootFiber
      (parameters.fParameters (firstLayerIndex parameters)) (paperParticleLabelSet s) //
    (Quotient.out fiber.1).1.data.IsFull ∧
      (Quotient.out fiber.1).1.data.incidence.linkCount = 0}

instance firstLayerFullFiber_finite (parameters : Proposition325Parameters) (s : ℕ) :
    Finite (FirstLayerFullFiber parameters s) := by
  letI := section15ExactTruncationRootFiber_finite
    (parameters.fParameters (firstLayerIndex parameters)) (paperParticleLabelSet s)
  infer_instance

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

/-- The actual normalized full PLUS source functional on each finite
quotient-out representative. No independent geometric oracle is used. -/
def firstLayerAssociatedPLUSSourceWeight {d : ℕ} (parameters : Proposition325Parameters)
    (f0 : OneParticleProbabilityDensity d) {s : ℕ} (fiber : FirstLayerFullFiber parameters s) :
    ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d (representative fiber).data parameters.epsilon) *
    ∫⁻ initial : Configuration d (representative fiber).data.incidence.lineCount in
      physicalEvent parameters (representative fiber), productDensity f0 initial

/-- This source weight is precisely the original root-scaled full regular
associated integral with the approved PLUS input and the original fA(0)=f0.
This functional uses the corrected empty initial-gain-set branch;
empty links alone do not remove nonempty isolated-gain weights. -/
theorem firstLayerAssociatedPLUSSourceWeight_eq_fullRegularAssociatedLIntegral
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    {s : ℕ} (fiber : FirstLayerFullFiber parameters s) :
    let M := representative fiber
    let single := representative_singleLayer fiber
    let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) M.wellFormed
      Identity.equivFin parameters.epsilon (fun _ => .near)
    let presentations := M.wellFormed.definition73AtomBranchPresentationFamily
    let schedule := M.wellFormed.parentAcyclic.definition73AtomLinearization
    firstLayerAssociatedPLUSSourceWeight parameters f0 fiber =
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        schedule.definition73FullRegularAssociatedLIntegral fiber.2.1
          M.wellFormed.linePathWellFormed presentations parameters.epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput fiber.2.1 single.1.symm.le
              Identity.equivFin parameters.tau
              (actualMeasurableLayerApproximation parameters hd two f0 finite) links) input)) := by
  dsimp only
  exact (firstLayer_rootWeighted_fullRegularAssociatedLIntegral_eq_physicalSource
    parameters hd two f0 finite (representative fiber) s (representative_roots fiber)
    fiber.2.1 (representative_singleLayer fiber).1 (representative_singleLayer fiber).2
    fiber.2.2 Identity.equivFin
    (AdmissibleInitialLinkFactor.ofBoundary (representative fiber).wellFormed Identity.equivFin
      parameters.epsilon (fun _ => .near))
    (representative fiber).wellFormed.definition73AtomBranchPresentationFamily
    (representative fiber).wellFormed.parentAcyclic.definition73AtomLinearization).symm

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

/-- An actual arbitrary injection has exactly the same mass as the literal
prefix injection under the original symmetric law. The proof extends the
two finite injections to a genuine full particle permutation and reuses its
published volume preservation; it does not assume a marginal source law. -/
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

private theorem firstLayer_badMass_le_placementSum
    {d s n : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (rootBound : s ≤ parameters.Lambda 1) (f0 : OneParticleProbabilityDensity d) :
    (∫⁻ initial : Configuration d (s + n) in
      section15PhysicalBadWordSource parameters.epsilon_positive
        (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
        (parameters.tau.1 : ℝ), initialSectorDensity parameters.epsilon f0 initial) ≤
      ∑' fiber : FirstLayerFullFiber parameters s,
        ∑' placement : RootFixedPlacement (s + n) (representative fiber),
          ∫⁻ initial : Configuration d (s + n) in
            placementEvent parameters (representative fiber) placement,
            initialSectorDensity parameters.epsilon f0 initial := by
  let extended := alexanderExtendedInvariantRegularRealization (N := s + n)
    hd parameters.epsilon_positive
  let event (source : Σ fiber : FirstLayerFullFiber parameters s,
      RootFixedPlacement (s + n) (representative fiber)) : Set (Configuration d (s + n)) :=
    placementEvent parameters (representative source.1) source.2
  have cover : section15PhysicalBadWordSource parameters.epsilon_positive
      (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
      (parameters.tau.1 : ℝ) ≤ᵐ[volume] ⋃ source, event source := by
    filter_upwards [ae_firstLayer_physicalBadSource_exactRootCover hd parameters.epsilon_positive,
      measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null] with initial source outside
    intro bad
    let certificate : ExtendedDynamicsCertificate parameters.epsilon initial :=
      extended.certificate initial outside
    obtain ⟨fiber, full, noLinks, placement, member⟩ := source certificate parameters.tau.1
      (certificate.regularTrajectoryOn parameters.tau.1) parameters.tau le_rfl
      (parameters.fParameters (firstLayerIndex parameters)) rfl
      (by exact (by omega : 1 ≤ 2).trans (two 1 le_rfl parameters.L_positive))
      parameters.Gamma_positive s rootBound (by change s ≤ s + n; omega) bad
    exact Set.mem_iUnion.mpr ⟨⟨⟨fiber, full, noLinks⟩, placement⟩, member⟩
  calc
    _ ≤ ∫⁻ initial : Configuration d (s + n) in ⋃ source, event source,
        initialSectorDensity parameters.epsilon f0 initial := lintegral_mono_set' cover
    _ ≤ ∑' source, ∫⁻ initial : Configuration d (s + n) in event source,
        initialSectorDensity parameters.epsilon f0 initial := lintegral_iUnion_le _ _
    _ = _ := by
      simpa only [event] using (ENNReal.tsum_sigma
        (fun (fiber : FirstLayerFullFiber parameters s)
          (placement : RootFixedPlacement (s + n) (representative fiber)) =>
          ∫⁻ initial : Configuration d (s + n) in
            placementEvent parameters (representative fiber) placement,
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

/-- The complete original first-layer weighted physical bad mass is bounded
by its SAME finite exact-root full approved-PLUS source sum with coefficient
one. All ambient sectors, literal inverse tail factorials, original root
epsilon factor and spectators are retained. Neither a source realization,
per-class estimate nor a requested small rate is a hypothesis. -/
theorem firstLayer_weightedPhysicalBadMass_le_associatedPLUSSourceClassSum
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
      ∑' fiber : FirstLayerFullFiber parameters s,
        firstLayerAssociatedPLUSSourceWeight parameters f0 fiber := by
  rw [ENNReal.ofReal_pow parameters.epsilon_positive.le, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n : ℕ, ∑' fiber : FirstLayerFullFiber parameters s,
        inverseFactorial n * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          ∑' placement : RootFixedPlacement (s + n) (representative fiber),
            ∫⁻ initial : Configuration d (s + n) in
              placementEvent parameters (representative fiber) placement,
              initialSectorDensity parameters.epsilon f0 initial := by
      apply ENNReal.tsum_le_tsum
      intro n
      have bound := firstLayer_badMass_le_placementSum (n := n) parameters hd two rootBound f0
      have weighted := mul_le_mul_right bound
        ((ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) * inverseFactorial n)
      calc
        _ = ((ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) * inverseFactorial n) *
            (∫⁻ initial : Configuration d (s + n) in
              section15PhysicalBadWordSource parameters.epsilon_positive
                (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
                (parameters.tau.1 : ℝ), initialSectorDensity parameters.epsilon f0 initial) := by ac_rfl
        _ ≤ _ := by
          apply weighted.trans_eq
          rw [ENNReal.tsum_mul_left]
          ac_rfl
    _ = ∑' fiber : FirstLayerFullFiber parameters s, ∑' n : ℕ,
        inverseFactorial n * (ENNReal.ofReal parameters.epsilon) ^ (s * (d - 1)) *
          ∑' placement : RootFixedPlacement (s + n) (representative fiber),
            ∫⁻ initial : Configuration d (s + n) in
              placementEvent parameters (representative fiber) placement,
              initialSectorDensity parameters.epsilon f0 initial := ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum (fun fiber =>
      class_ambientSeries_le_sourceWeight parameters hd two f0 finite fiber)

/-- A complete actual L1 consumer at one layer: the original signed error
correlation is bounded by twice the finite SAME actual PLUS source sum.
The two is exactly the original E-minus-T bad-mass factor, not a class
counting or spectator-normalization loss. -/
theorem actualFirstLayerErrorCorrelation_lintegral_le_associatedPLUSSourceClassSum
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (oneLayer : parameters.L = 1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (rootBound : s ≤ parameters.Lambda 1) :
    (∫⁻ head : Configuration d s, ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
      (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda parameters.Gamma
        parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
      2 * ∑' fiber : FirstLayerFullFiber parameters s,
        firstLayerAssociatedPLUSSourceWeight parameters f0 fiber := by
  have actual := actualErrorCorrelation_lintegral_le_physicalBadMass parameters hd two f0 s
  have initial (N : ℕ) (point : Configuration d N) :
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
        parameters.Gamma parameters.tau.1 0 f0 N point| =
      initialSectorDensity parameters.epsilon f0 point := by
    change ENNReal.ofReal |(initialSectorDensity parameters.epsilon f0 point).toReal| = _
    rw [abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (section4_initialSectorDensity_ne_top
        parameters.epsilon_positive f0 finite point)]
  have same : (∑' n : ℕ, inverseFactorial n * ∑ i : Fin parameters.L,
      ∫⁻ point : Configuration d (s + n) in
        section15PhysicalBadWordSource parameters.epsilon_positive
          (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1)) parameters.Gamma
          (parameters.tau.1 : ℝ), ENNReal.ofReal |actualTruncatedInitialSector hd
            parameters.epsilon_positive parameters.Lambda parameters.Gamma parameters.tau.1
              i.1 f0 (s + n) point|) =
      ∑' n : ℕ, inverseFactorial n * ∫⁻ point : Configuration d (s + n) in
        section15PhysicalBadWordSource parameters.epsilon_positive
          (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
          (parameters.tau.1 : ℝ), initialSectorDensity parameters.epsilon f0 point := by
    rw [oneLayer]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, initial]
  rw [same, mul_assoc] at actual
  exact actual.trans (mul_le_mul_right
    (firstLayer_weightedPhysicalBadMass_le_associatedPLUSSourceClassSum
      parameters hd two f0 finite s rootBound) 2)

end
end Boltzmann.Estimates.Section6ActualFirstLayerTruncationClassSum
