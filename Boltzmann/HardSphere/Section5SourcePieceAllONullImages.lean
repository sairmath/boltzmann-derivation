module

public import Boltzmann.HardSphere.Section5SourcePieceAllOStagesAE
public import Boltzmann.Molecule.PhysicalCollisionWordNullImage

/-!
# Null images of actual source-piece prefix maps

The exact inverse volume law on each physical collision-word branch,
with identity on every complementary coordinate, preserves outer-null
images. The pointwise finite-word cover and stationary exceptional
fallback give this for each genuine selected source-piece update.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceNullImages
open Classical Boltzmann.Molecule MeasureTheory MeasureTheory.Measure Set
open Section5SourcePieceStages
open scoped NNReal
noncomputable section

instance phase_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private theorem volume_replay_prod_image_of_null
    {R : Type*} [MeasureSpace R] [SFinite (volume : Measure R)]
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (bad : Set (Configuration d data.incidence.lineCount × R)) (badNull : volume bad = 0) :
    volume ((fun phases : Configuration d data.incidence.lineCount × R =>
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory phases.1 query, phases.2)) '' bad) = 0 := by
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) labels)
  let imageSet := fun word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} =>
    let branch := definition73PhysicalCollisionWordBranch (d := d) positive labels 0 (query : ℝ) word
    Prod.map branch id '' (bad ∩ (branch.source ×ˢ (univ : Set R)))
  have each (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
      volume (imageSet word) = 0 := by
    let branch := definition73PhysicalCollisionWordBranch (d := d) positive labels 0 (query : ℝ) word
    have inverse := (measurePreserving_definition73PhysicalCollisionWordBranch_symm_restrict
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive labels 0 (query : ℝ) word).quasiMeasurePreserving
    have inverseProduct := MeasureTheory.QuasiMeasurePreserving.prodMap inverse
      (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure R))
    have sourceNull : ((volume : Measure (Configuration d data.incidence.lineCount)).restrict branch.source).prod volume bad = 0 := by
      rw [restrict_prod_eq_prod_univ]
      exact le_antisymm ((Measure.restrict_apply_le _ bad).trans_eq badNull) bot_le
    have pulled := inverseProduct.preimage_null sourceNull
    rw [restrict_prod_eq_prod_univ] at pulled
    have restrictedNull := Measure.measure_inter_eq_zero_of_restrict pulled
    apply measure_mono_null (t := (Prod.map branch.symm id ⁻¹' bad) ∩ (branch.target ×ˢ univ)) ?_ restrictedNull
    rintro output ⟨phases, ⟨inBad, inSource⟩, rfl⟩
    refine ⟨?_, branch.map_source inSource.1, mem_univ _⟩
    change (branch.symm (branch phases.1), phases.2) ∈ bad
    rw [branch.left_inv inSource.1]
    exact inBad
  apply measure_mono_null (t := bad ∪ ⋃ word, imageSet word) ?_
    (measure_union_null badNull (measure_iUnion_null each))
  rintro output ⟨phases, inBad, rfl⟩
  by_cases exceptional : phases.1 ∈ realization.exceptional
  · apply Or.inl
    change (realization.trajectory phases.1 query, phases.2) ∈ bad
    simpa only [ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional] using inBad
  · apply Or.inr
    let certificate := realization.certificate phases.1 exceptional
    obtain ⟨word, _length, admitted, output⟩ :=
      certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn labels query
        (certificate.regularTrajectoryOn_of_notMem_exceptional exceptional query)
    apply mem_iUnion.mpr
    refine ⟨word, phases, ⟨inBad, admitted, mem_univ _⟩, ?_⟩
    refine Prod.ext ?_ rfl
    change definition73PhysicalCollisionWordBranch positive labels 0 (query : ℝ) word phases.1 =
      realization.trajectory phases.1 query
    rw [ModifiedDynamicsRegularRealization.trajectory,
      realization.extendTrajectory_eq_certificate _ exceptional]
    exact output

private theorem volume_injected_replay_image_of_null
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (update : Configuration d N → Configuration d N)
    (updated : ∀ phases particle, update phases (embedding particle) =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory
        (fun p => phases (embedding p)) query particle)
    (unchanged : ∀ phases particle, particle ∉ range embedding → update phases particle = phases particle)
    (bad : Set (Configuration d N)) (badNull : volume bad = 0) :
    volume (update '' bad) = 0 := by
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
        (section5CausalReplayGoverning labels)).trajectory (chart phases).1 query, (chart phases).2) := by
    apply Prod.ext
    · funext particle
      rw [first, updated]
      have inputEq : (fun p => phases (embedding p)) = (chart phases).1 := by
        funext p
        exact (first phases p).symm
      rw [inputEq]
    · funext particle
      exact unchanged phases particle.1 particle.2
  have chartBadNull : volume (chart '' bad) = 0 := by
    apply measure_mono_null (t := chart.symm ⁻¹' bad) ?_
      ((MeasurePreserving.symm chart chartPreserving).quasiMeasurePreserving.preimage_null badNull)
    rintro output ⟨phases, inBad, rfl⟩
    simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply] using inBad
  have evolvedNull := volume_replay_prod_image_of_null labels hd positive query (chart '' bad) chartBadNull
  have pulled := chartPreserving.quasiMeasurePreserving.preimage_null evolvedNull
  apply measure_mono_null _ pulled
  rintro output ⟨phases, inBad, rfl⟩
  change chart (update phases) ∈
    (fun paired : Configuration d data.incidence.lineCount × ({p : Fin N // ¬selected p} → PhasePoint d) =>
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory paired.1 query, paired.2)) '' (chart '' bad)
  rw [chartUpdated]
  exact ⟨chart phases, ⟨phases, inBad, rfl⟩, rfl⟩

private theorem volume_equiv_image_of_null
    {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    (chart : X ≃ᵐ Y) (preserving : MeasurePreserving chart volume volume)
    (bad : Set X) (badNull : volume bad = 0) : volume (chart '' bad) = 0 := by
  apply measure_mono_null (t := chart.symm ⁻¹' bad) ?_
    ((MeasurePreserving.symm chart preserving).quasiMeasurePreserving.preimage_null badNull)
  rintro output ⟨phases, inBad, rfl⟩
  simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply] using inBad

private theorem volume_foldl_image_of_null
    {X : Type*} [MeasureSpace X]
    (flows : List (X → X))
    (each : ∀ flow ∈ flows, ∀ bad : Set X, volume bad = 0 → volume (flow '' bad) = 0)
    (bad : Set X) (badNull : volume bad = 0) :
    volume ((fun initial => flows.foldl (fun state flow => flow state) initial) '' bad) = 0 := by
  induction flows generalizing bad with
  | nil => simpa only [List.foldl_nil, image_id'] using badNull
  | cons flow flows ih =>
    have imageNull := each flow List.mem_cons_self bad badNull
    have result := ih (fun f member => each f (List.mem_cons_of_mem flow member)) (flow '' bad) imageNull
    simpa only [List.foldl_cons, image_image] using result

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceAtIndex (index : Fin ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private def pieceLayerMap
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  fun particle =>
    if occurs : labels.symm particle ∈ (equation588CandidateMoleculeData sequence).layers.linesOccurringAt
        (equation588CandidatePieceLayer piece) then
      let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨labels.symm particle, occurs⟩
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv original))
    else phases particle



private theorem layer_on_line
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau phases
        (labels (equation588PieceLineToCandidateRaw sequence piece line)) =
      (alexanderModifiedDynamicsRegularRealization hd positive (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv line)) := by
  have occurs := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line).2
  simp only [pieceLayerMap, Equiv.symm_apply_apply]
  erw [dite_eq_left occurs]
  have original : (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
      ⟨equation588PieceLineToCandidateRaw sequence piece line, occurs⟩ = line :=
    (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm_apply_apply line
  rw [original]


private theorem volume_pieceLayerMap_image_of_null
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (bad : Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount))
    (badNull : volume bad = 0) :
    volume (pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau '' bad) = 0 := by
  let embedding : Fin deleted.target.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))), by
      intro first second equal
      exact pieceLabels.symm.injective (deleted.deletion.lineEquiv.symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal)))⟩
  apply volume_injected_replay_image_of_null pieceLabels hd positive tau.1 embedding
    (pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau) _ _ bad badNull
  · intro phases particle
    have result := layer_on_line sequence piece deleted labels pieceLabels hd positive tau phases
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))
    simp only [Equiv.apply_symm_apply] at result
    exact result
  · intro phases particle absent
    unfold pieceLayerMap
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


/-- Every actual original source-piece prefix sends arbitrary OUTER-null
initial sets to outer-null sets. The pointwise exceptional fallback and
all untouched particle coordinates are included; no selected-flow
measurability or integral-preservation premise is supplied. -/
theorem volume_sourcePieceAllOStage_image_of_null
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count ≤ ell.1)
    (bad : Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount))
    (badNull : volume bad = 0) :
    volume (equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded '' bad) = 0 := by
  let flows := List.ofFn (fun index : Fin count =>
    pieceLayerMap sequence (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
      (deleted (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) labels
      (pieceLabels (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) hd positive tau)
  have each : ∀ flow ∈ flows,
      ∀ bad : Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount),
        volume bad = 0 → volume (flow '' bad) = 0 := by
    intro flow member exceptional nullity
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact volume_pieceLayerMap_image_of_null sequence _ _ labels _ hd positive tau exceptional nullity
  have shearPreserving : MeasurePreserving (equation593InitialShearMeasurableEquiv (d := d) labels (tau.1 : ℝ))
      volume volume := by
    exact volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593InitialShearDuration _ (tau.1 : ℝ) (labels.symm particle))
  have shearNull := volume_equiv_image_of_null (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ))
    shearPreserving bad badNull
  have result := volume_foldl_image_of_null flows each
    (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) '' bad) shearNull
  rw [image_image] at result
  exact result

/-- The literal original T1 / all source-piece AllO flows / original T2
composition in (5.94) sends every outer-null set to an outer-null image.
This is the forward-image control required for original output fibers. -/
theorem volume_equation594SourcePieceAllOComposition_image_of_null
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (bad : Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount))
    (badNull : volume bad = 0) :
    volume (Section5SourcePieceComposition.equation594SourcePieceAllOComposition
      sequence deleted labels pieceLabels hd positive tau '' bad) = 0 := by
  let finalShear : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ≃ᵐ
      Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    MeasurableEquiv.piCongrRight fun particle => Kinetic.freeTransportMeasurableEquiv
      (equation593FinalShearDuration (equation588CandidateMoleculeData sequence) (tau.1 : ℝ) (labels.symm particle))
  have finalPreserving : MeasurePreserving finalShear volume volume :=
    volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593FinalShearDuration _ (tau.1 : ℝ) (labels.symm particle))
  have evolvedNull := volume_sourcePieceAllOStage_image_of_null sequence deleted labels pieceLabels hd positive tau
    ell.1 le_rfl bad badNull
  have result := volume_equiv_image_of_null finalShear finalPreserving _ evolvedNull
  rw [image_image] at result
  exact result

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceNullImages
