module

public import Boltzmann.HardSphere.Section5PrescribedReplayRawLIntegral
public import Boltzmann.HardSphere.Section5SourcePieceAllOStages
public import Boltzmann.HardSphere.Section5SourcePieceOperators
public import Boltzmann.Molecule.RawComposedFiberEquivalence
public import Boltzmann.Molecule.RawFiberPartitionProductTransferIntegral

/-!
# Original source-piece causal stages preserve complete joint input mass

The actual AllO piece updates are transported through their real selected
coordinate charts and the existing physical collision-word partition.
Complementary phases remain coupled to the original input. Full raw
predecessor sums retain every initial point. This is the mass law consumed
by the supported geometric-to-causal comparison for Proposition 6.3;
no unconditional equality of the two governing rules is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationStageIntegral
open Classical MeasureTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open Section15StructuralEngine Section5SourcePieceOperators Section5SourcePieceStages
open scoped NNReal ENNReal BigOperators
noncomputable section

private instance phase_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

-- The same product branch lift already used by the signed transfer,
-- now consumed by the existing nonnegative full-branch theorem.
private theorem productFiber_lintegral
    {α β R : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace R]
    (μ : Measure α) (ν : Measure β) (ρ : Measure R)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (selected : α → β) (good : Set α) (goodFull : μ goodᶜ = 0)
    (branches : ℕ → PartialEquiv α β)
    (data : ∀ index, Measurable (branches index) ∧ Measurable (branches index).symm ∧
      MeasurableSet (branches index).source ∧ MeasurableSet (branches index).target)
    (inverse : ∀ index, MeasurePreserving (branches index).symm
      (ν.restrict (branches index).target) (μ.restrict (branches index).source))
    (disjoint : Pairwise (fun first second => Disjoint (branches first).source (branches second).source))
    (union : (⋃ index : ℕ, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source → branches index initial = selected initial)
    (discardedImageNull : ν (selected '' goodᶜ) = 0)
    (weight : α × R → ℝ≥0∞) (measurable : AEMeasurable weight (μ.prod ρ)) :
    let update := fun initial : α × R => (selected initial.1, initial.2)
    AEMeasurable (fun output => ∑' initial : {initial // update initial = output}, weight initial.1) (ν.prod ρ) ∧
      (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1 ∂(ν.prod ρ)) =
        ∫⁻ initial, weight initial ∂(μ.prod ρ) := by
  let update := fun initial : α × R => (selected initial.1, initial.2)
  let whole : Set (α × R) := good ×ˢ univ
  let lifted := fun index => (branches index).prod (PartialEquiv.refl R)
  have complement : wholeᶜ = goodᶜ ×ˢ (univ : Set R) := by
    ext point
    simp only [whole, mem_compl_iff, mem_prod, mem_univ, and_true]
  have wholeFull : (μ.prod ρ) wholeᶜ = 0 := by
    rw [complement, Measure.prod_prod, goodFull, zero_mul]
  have liftedData (index : ℕ) : Measurable (lifted index) ∧ Measurable (lifted index).symm ∧
      MeasurableSet (lifted index).source ∧ MeasurableSet (lifted index).target := by
    refine ⟨?_, ?_, (data index).2.2.1.prod MeasurableSet.univ,
      (data index).2.2.2.prod MeasurableSet.univ⟩
    · exact ((data index).1.comp measurable_fst).prodMk measurable_snd
    · exact ((data index).2.1.comp measurable_fst).prodMk measurable_snd
  have liftedInverse (index : ℕ) : MeasurePreserving (lifted index).symm
      ((ν.prod ρ).restrict (lifted index).target) ((μ.prod ρ).restrict (lifted index).source) := by
    change MeasurePreserving (Prod.map (branches index).symm id)
      ((ν.prod ρ).restrict ((branches index).target ×ˢ univ))
      ((μ.prod ρ).restrict ((branches index).source ×ˢ univ))
    rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ]
    exact (inverse index).prod (MeasurePreserving.id ρ)
  have liftedDisjoint : Pairwise (fun first second =>
      Disjoint (lifted first).source (lifted second).source) := by
    intro first second different
    apply Set.disjoint_left.mpr
    intro point inFirst inSecond
    exact Set.disjoint_left.mp (disjoint different) inFirst.1 inSecond.1
  have liftedUnion : (⋃ index : ℕ, (lifted index).source) = whole := by
    ext point
    change (point ∈ ⋃ index : ℕ, (branches index).source ×ˢ (univ : Set R)) ↔ point ∈ good ×ˢ univ
    simp only [mem_iUnion, mem_prod, mem_univ, and_true]
    exact (Set.mem_iUnion.symm.trans (by rw [union]))
  have liftedAgrees (index : ℕ) (initial : α × R) (inside : initial ∈ (lifted index).source) :
      lifted index initial = update initial := by
    exact Prod.ext (agrees index initial.1 inside.1) rfl
  have discardedNull : (ν.prod ρ) (update '' wholeᶜ) = 0 := by
    apply measure_mono_null (t := (selected '' goodᶜ) ×ˢ (univ : Set R)) ?_ ?_
    · rintro output ⟨initial, outside, rfl⟩
      have nativeOutside : initial.1 ∈ goodᶜ := by
        rw [complement] at outside
        exact outside.1
      exact ⟨⟨initial.1, nativeOutside, rfl⟩, mem_univ _⟩
    · rw [Measure.prod_prod, discardedImageNull, zero_mul]
  exact rawFiber_aemeasurable_and_lintegral_of_full_branchPartition
    (μ.prod ρ) (ν.prod ρ) update whole wholeFull lifted
    (fun index => (liftedData index).2.2.1)
    (fun index => (liftedData index).2.2.2) liftedInverse
    liftedDisjoint liftedUnion liftedAgrees discardedNull weight measurable

private theorem causalProductFiber_lintegral
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {data : MoleculeData} {d : ℕ} (wf : data.WellFormed) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0)
    (weight : Configuration d data.incidence.lineCount × R → ℝ≥0∞)
    (measurable : AEMeasurable weight volume) :
    let replay := alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning labels)
    let update := fun initial : Configuration d data.incidence.lineCount × R =>
      (replay.flowMap query initial.1, initial.2)
    AEMeasurable (fun output => ∑' initial : {initial // update initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1) =
        ∫⁻ initial, weight initial := by
  letI : SigmaFinite (volume : Measure (Configuration d data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  let replay := alexanderModifiedDynamicsRegularRealization hd positive (section5CausalReplayGoverning labels)
  have finite : ∀ initial (outside : initial ∉ replay.asAERealization.exceptional),
      (collisionTimesUpTo epsilon (replay.asAERealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside
    exact ((replay.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside query).collisionTimesFinite
  have mapEq : replay.asAERealization.flowMap query = replay.flowMap query :=
    funext (replay.asAERealization_flowMap query)
  have mapMeasurable : AEMeasurable (replay.asAERealization.flowMap query) volume := by
    rw [mapEq]
    exact aemeasurable_section5CausalReplayFlowMap wf hd positive labels query
  obtain ⟨good, gates, _goodMeasurable, goodFull, _goodSubset, _gatesMeasurable,
      disjoint, union, properties⟩ :=
    replay.asAERealization.exists_measurable_wordPartition_of_aemeasurable_of_finiteCollisions
      (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive query
      labels finite mapMeasurable
  let branches := fun index =>
    (definition73PhysicalCollisionWordBranch (d := d) positive labels 0 (query : ℝ)
      (definition73CollisionWordNatEnumeration data.incidence index)).restr (gates index)
  have result := productFiber_lintegral volume volume volume
    (replay.asAERealization.flowMap query) good goodFull branches
    (fun index => ⟨(properties index).1, (properties index).2.1,
      (properties index).2.2.1, (properties index).2.2.2.1⟩)
    (fun index => (properties index).2.2.2.2.2.1)
    disjoint union (fun index => (properties index).2.2.2.2.2.2)
    (replay.asAERealization.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive
      query finite goodᶜ goodFull) weight measurable
  rw [mapEq] at result
  exact result

private theorem chartFiber_lintegral
    {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    (chart : X ≃ᵐ Y) (preserving : MeasurePreserving chart volume volume)
    (update : X → X) (selected : Y → Y)
    (commutes : ∀ initial, chart (update initial) = selected (chart initial))
    (law : ∀ weight : Y → ℝ≥0∞, AEMeasurable weight volume →
      AEMeasurable (fun output => ∑' initial : {initial // selected initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // selected initial = output}, weight initial.1) = ∫⁻ initial, weight initial)
    (weight : X → ℝ≥0∞) (measurable : AEMeasurable weight volume) :
    AEMeasurable (fun output => ∑' initial : {initial // update initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1) = ∫⁻ initial, weight initial := by
  let pairedWeight := fun input : Y => weight (chart.symm input)
  have pairedMeasurable : AEMeasurable pairedWeight volume :=
    measurable.comp_quasiMeasurePreserving (MeasurePreserving.symm chart preserving).quasiMeasurePreserving
  obtain ⟨outputMeasurable, integral⟩ := law pairedWeight pairedMeasurable
  have pointwise (output : X) :
      (∑' initial : {initial // update initial = output}, weight initial.1) =
        ∑' initial : {initial // selected initial = chart output}, pairedWeight initial.1 := by
    let fiber : {initial // update initial = output} ≃ {initial // selected initial = chart output} :=
      { toFun := fun initial => ⟨chart initial.1, (commutes initial.1).symm.trans (congrArg chart initial.2)⟩
        invFun := fun initial => ⟨chart.symm initial.1, chart.injective (by
          rw [commutes, chart.apply_symm_apply]
          exact initial.2)⟩
        left_inv := fun initial => Subtype.ext (chart.symm_apply_apply initial.1)
        right_inv := fun initial => Subtype.ext (chart.apply_symm_apply initial.1) }
    calc
      (∑' initial : {initial // update initial = output}, weight initial.1) =
          ∑' initial : {initial // update initial = output}, pairedWeight (fiber initial).1 := by
        apply tsum_congr
        intro initial
        exact congrArg weight (chart.symm_apply_apply initial.1).symm
      _ = _ := fiber.tsum_eq (fun initial => pairedWeight initial.1)
  refine ⟨(outputMeasurable.comp_quasiMeasurePreserving preserving.quasiMeasurePreserving).congr
    (Filter.Eventually.of_forall (fun output => (pointwise output).symm)), ?_⟩
  calc
    (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1) =
        ∫⁻ output, ∑' initial : {initial // selected initial = chart output}, pairedWeight initial.1 :=
      lintegral_congr pointwise
    _ = ∫⁻ output, ∑' initial : {initial // selected initial = output}, pairedWeight initial.1 :=
      preserving.lintegral_comp_emb chart.measurableEmbedding
        (fun output : Y => ∑' initial : {initial // selected initial = output}, pairedWeight initial.1)
    _ = ∫⁻ initial, pairedWeight initial := integral
    _ = ∫⁻ initial, weight initial :=
      (MeasurePreserving.symm chart preserving).lintegral_comp_emb chart.symm.measurableEmbedding weight

private theorem injectedFiber_lintegral
    {data : MoleculeData} (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (update : Configuration d N → Configuration d N)
    (updated : ∀ phases particle, update phases (embedding particle) =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory
        (fun p => phases (embedding p)) query particle)
    (unchanged : ∀ phases particle, particle ∉ range embedding → update phases particle = phases particle)
    (weight : Configuration d N → ℝ≥0∞) (measurable : AEMeasurable weight volume) :
    AEMeasurable (fun output => ∑' initial : {initial // update initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1) = ∫⁻ initial, weight initial := by
  let selected : Fin N → Prop := fun particle => particle ∈ range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) selected
  letI : Fintype (range embedding) := Subtype.fintype selected
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  letI : Fintype {p : Fin N // ¬selected p} := Subtype.fintype (fun p => ¬selected p)
  letI : MeasureSpace ({p : Fin N // ¬selected p} → PhasePoint d) := MeasureSpace.pi
  letI : MeasureSpace (Configuration d data.incidence.lineCount × ({p : Fin N // ¬selected p} → PhasePoint d)) :=
    Measure.prod.measureSpace
  letI : SigmaFinite (volume : Measure ({p : Fin N // ¬selected p} → PhasePoint d)) := Measure.pi.sigmaFinite _
  let chart := split.trans (rename.prodCongr (MeasurableEquiv.refl ({p : Fin N // ¬selected p} → PhasePoint d)))
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => (volume : Measure (PhasePoint d))) selected
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  have chartPreserving : MeasurePreserving chart volume volume :=
    (renamePreserving.prod (MeasurePreserving.id (volume : Measure ({p : Fin N // ¬selected p} → PhasePoint d)))).comp splitPreserving
  have first (phases : Configuration d N) (particle : Fin data.incidence.lineCount) :
      (chart phases).1 particle = phases (embedding particle) := by
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm ((split phases).1) (index particle)
    rw [Equiv.symm_apply_apply] at read
    exact read
  have chartUpdated (phases : Configuration d N) : chart (update phases) =
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).flowMap query (chart phases).1, (chart phases).2) := by
    apply Prod.ext
    · funext particle
      rw [first, updated]
      have inputEq : (fun p => phases (embedding p)) = (chart phases).1 := by
        funext p
        exact (first phases p).symm
      rw [inputEq]
      rfl
    · funext particle
      exact unchanged phases particle.1 particle.2
  exact chartFiber_lintegral chart chartPreserving update _ chartUpdated
    (fun weight measurable => causalProductFiber_lintegral wf hd positive labels query weight measurable)
    weight measurable

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The genuine complete source-piece update preserves arbitrary coupled
nonnegative input mass through all its original predecessors. -/
theorem sourcePieceAllOUpdate_rawFiber_lintegral
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (weight : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ≥0∞)
    (measurable : AEMeasurable weight volume) :
    AEMeasurable (fun output => ∑' initial : {initial //
      sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial //
        sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau initial = output}, weight initial.1) =
        ∫⁻ initial, weight initial := by
  let embedding : Fin deleted.target.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))), by
      intro first second equal
      exact pieceLabels.symm.injective (deleted.deletion.lineEquiv.symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal)))⟩
  apply injectedFiber_lintegral deleted.deletion.target_wellFormed pieceLabels hd positive tau.1 embedding
    (sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau) _ _ weight measurable
  · intro phases particle
    let original := deleted.deletion.lineEquiv.symm (pieceLabels.symm particle)
    have occurs := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece original).2
    change sourcePieceAllOUpdate sequence piece deleted labels pieceLabels hd positive tau phases
      (labels (equation588PieceLineToCandidateRaw sequence piece original)) = _
    unfold sourcePieceAllOUpdate
    simp only [Equiv.symm_apply_apply]
    erw [dite_eq_left occurs]
    have read : (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨equation588PieceLineToCandidateRaw sequence piece original, occurs⟩ = original :=
      (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm_apply_apply original
    rw [read]
    simp only [original, Equiv.apply_symm_apply]
    rfl
  · intro phases particle absent
    unfold sourcePieceAllOUpdate
    split
    · rename_i occurs
      exfalso
      apply absent
      let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨labels.symm particle, occurs⟩
      refine ⟨pieceLabels (deleted.deletion.lineEquiv original), ?_⟩
      change labels (equation588PieceLineToCandidateRaw sequence piece
        (deleted.deletion.lineEquiv.symm (pieceLabels.symm
          (pieceLabels (deleted.deletion.lineEquiv original))))) = particle
      simp only [Equiv.symm_apply_apply]
      have read := congrArg Subtype.val
        ((equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).apply_symm_apply
          ⟨labels.symm particle, occurs⟩)
      exact (congrArg labels read).trans (labels.apply_symm_apply particle)
    · rfl

private def rawMassLaw {X : Type*} [MeasureSpace X] (update : X → X) : Prop :=
  ∀ (weight : X → ℝ≥0∞), AEMeasurable weight volume →
    AEMeasurable (fun output => ∑' initial : {initial // update initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // update initial = output}, weight initial.1) = ∫⁻ initial, weight initial

private theorem equivRawMassLaw
    {X : Type*} [MeasureSpace X] (chart : X ≃ᵐ X)
    (preserving : MeasurePreserving chart volume volume) : rawMassLaw chart := by
  intro weight measurable
  have pointwise (output : X) :
      (∑' initial : {initial // chart initial = output}, weight initial.1) = weight (chart.symm output) := by
    let entry : {initial // chart initial = output} := ⟨chart.symm output, chart.apply_symm_apply output⟩
    apply tsum_eq_single entry
    intro initial different
    exfalso
    apply different
    apply Subtype.ext
    exact chart.injective (initial.2.trans (chart.apply_symm_apply output).symm)
  refine ⟨(measurable.comp_quasiMeasurePreserving
    (MeasurePreserving.symm chart preserving).quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall (fun output => (pointwise output).symm)), ?_⟩
  rw [lintegral_congr pointwise]
  exact (MeasurePreserving.symm chart preserving).lintegral_comp_emb chart.symm.measurableEmbedding weight

private theorem composedRawMassLaw
    {X : Type*} [MeasureSpace X] (first second : X → X)
    (firstLaw : rawMassLaw first) (secondLaw : rawMassLaw second) :
    rawMassLaw (fun initial => second (first initial)) := by
  intro weight measurable
  let middleWeight := fun middle => ∑' initial : {initial // first initial = middle}, weight initial.1
  obtain ⟨middleMeasurable, middleIntegral⟩ := firstLaw weight measurable
  obtain ⟨outputMeasurable, outputIntegral⟩ := secondLaw middleWeight middleMeasurable
  have pointwise (output : X) :
      (∑' initial : {initial // second (first initial) = output}, weight initial.1) =
        ∑' middle : {middle // second middle = output}, middleWeight middle.1 := by
    calc
      (∑' initial : {initial // second (first initial) = output}, weight initial.1) =
          ∑' entry : (Σ middle : {middle // second middle = output}, {initial // first initial = middle.1}),
            weight entry.2.1 :=
        (rawComposedFiberEquivSigma first second output).tsum_eq (fun entry => weight entry.2.1)
      _ = _ := ENNReal.tsum_sigma' _
  exact ⟨outputMeasurable.congr (Filter.Eventually.of_forall (fun output => (pointwise output).symm)),
    (lintegral_congr pointwise).trans (outputIntegral.trans middleIntegral)⟩

private theorem foldRawMassLaw
    {X : Type*} [MeasureSpace X] (flows : List (X → X))
    (each : ∀ flow ∈ flows, rawMassLaw flow) :
    rawMassLaw (fun initial => flows.foldl (fun state flow => flow state) initial) := by
  induction flows with
  | nil => exact equivRawMassLaw (MeasurableEquiv.refl X) (MeasurePreserving.id volume)
  | cons flow flows ih =>
    exact composedRawMassLaw flow _ (each flow List.mem_cons_self)
      (ih (fun next inside => each next (List.mem_cons_of_mem flow inside)))

/-- The original T1 followed by every actual ordered piece update transports
all original predecessors and any coupled nonnegative input mass exactly. -/
theorem equation594SourcePieceAllOStage_rawFiber_lintegral
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count ≤ ell.1)
    (weight : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ≥0∞)
    (measurable : AEMeasurable weight volume) :
    AEMeasurable (fun output => ∑' initial : {initial //
      equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded initial = output},
      weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial //
        equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded initial = output},
        weight initial.1) = ∫⁻ initial, weight initial := by
  let atIndex := fun index : Fin count =>
    (⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ : PositiveCumulantLayerIndex ell.1)
  let flows := List.ofFn (fun index : Fin count =>
    sourcePieceAllOUpdate sequence (atIndex index) (deleted (atIndex index)) labels
      (pieceLabels (atIndex index)) hd positive tau)
  have each : ∀ flow ∈ flows, rawMassLaw flow := by
    intro flow inside
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inside
    exact fun weight measurable => sourcePieceAllOUpdate_rawFiber_lintegral
      sequence (atIndex index) (deleted (atIndex index)) labels (pieceLabels (atIndex index))
        hd positive tau weight measurable
  have shearPreserving : MeasurePreserving (equation593InitialShearMeasurableEquiv (d := d) labels (tau.1 : ℝ))
      volume volume := by
    exact volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593InitialShearDuration _ (tau.1 : ℝ) (labels.symm particle))
  have first := equivRawMassLaw (equation593InitialShearMeasurableEquiv (d := d) labels (tau.1 : ℝ)) shearPreserving
  have law := composedRawMassLaw _ _ first (foldRawMassLaw flows each)
  exact law weight measurable

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationStageIntegral
