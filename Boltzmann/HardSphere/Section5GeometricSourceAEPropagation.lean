module

public import Boltzmann.HardSphere.Section5GeometricMixedSourceWeight

/-!
# Propagation of prior AE equality through the actual mixed source step

The physical-query null-image theorem removes the image of the original
input disagreement set at EVERY supported preimage. This proves actual
raw-fiber equality without assuming measurability of a selected flow.
The literal previous-H projection is quasi-measure-preserving, and the
true root/nonroot product chart carries the conclusion to the original
source marginal. One root conull set precedes all one-particle factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricSourceAEPropagation
open Classical Boltzmann.Molecule MeasureTheory MeasureTheory.Measure Set
open Section5GeometricCSourceWeight Section5GeometricMixedSourceWeight
open Definition322323GeometricDynamicsIntegral
open scoped BigOperators NNReal
noncomputable section

/-- Input AE equality survives the original supported raw-fiber operator,
uniformly in ALL multipliers on one output conull set. The proof excludes
actual supported images of the disagreement set, including exceptional
selected inputs; no global selected-flow measurability is assumed. -/
theorem ae_geometricUnsignedOperator_weighted_congr
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output ∂volume, ∀ multiplier : Configuration d data.incidence.lineCount → ℝ,
      geometricUnsignedOperator deleted labels hd positive tau (fun initial => multiplier initial * first initial) output =
        geometricUnsignedOperator deleted labels hd positive tau (fun initial => multiplier initial * second initial) output := by
  have badNull : volume {initial | first initial ≠ second initial} = 0 := ae_iff.mp equal
  have imageNull := volume_associatedReduction_physicalQuery_image_eq_zero
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
    (associatedTransportTime data tau.1) ⟨zero_le, le_rfl⟩
    {initial | first initial ≠ second initial} badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro multiplier
  unfold geometricUnsignedOperator
  apply tsum_congr
  intro initial
  by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau
  · have agrees : first initial.1 = second initial.1 := by
      by_contra different
      obtain ⟨actual, _named⟩ := member
      apply outside
      refine ⟨geometricAllOTrajectory deleted labels hd positive tau initial.1, actual, ?_, initial.2.symm⟩
      rw [geometricAllOTrajectory_zero]
      exact different
    simp only [indicator_of_mem member, agrees]
  · simp only [indicator_of_notMem member]

private theorem restriction_quasiMeasurePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    {d : ℕ} (embedding : ι ↪ κ) :
    QuasiMeasurePreserving (fun phases : κ → PhasePoint d => fun i => phases (embedding i)) volume volume := by
  let p : κ → Prop := fun i => i ∈ Set.range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => PhasePoint d) p
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : κ => (volume : Measure (PhasePoint d))) p
  letI : Fintype (Set.range embedding) := Subtype.fintype p
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft (fun _ : ι => PhasePoint d) index.symm
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => PhasePoint d) index.symm
  have projected := quasiMeasurePreserving_fst.comp splitPreserving.quasiMeasurePreserving
  have result := renamePreserving.quasiMeasurePreserving.comp projected
  convert result using 1 <;> try rfl
  funext phases particle
  have read := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => PhasePoint d)
    index.symm ((split phases).1) (index particle)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

private theorem rootFromLabels_preserving (M : LabeledMolecule) {Q : Finset ℕ}
    (roots : M.labels.rootLabelSet M.data.layers = Q) (d : ℕ) :
    MeasurePreserving (rootConfigurationFromLabels (d := d) M roots) volume volume := by
  let names : RootLine M.data.layers ≃ {label : ℕ // label ∈ Q} :=
    (LineLabeling.rootLineEquivRootLabelSet M).trans
      (Equiv.subtypeEquivRight (fun label => by rw [roots]))
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm
  have same : rootConfigurationFromLabels (d := d) M roots = chart := by
    funext root line
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : RootLine M.data.layers => PhasePoint d) names.symm root (names line)
    rw [Equiv.symm_apply_apply] at read
    exact read.symm
  rw [same]
  exact preserving

/-- AE equality of the COMPLETE previous-H functions propagates through
the actual mixed source step. One current-Q conull set precedes ALL fA,
with original physical coordinates, nonroot volume and epsilon factor.
No integrability or selected-flow oracle is added. -/
theorem ae_sourceStep_prior (M : LabeledMolecule) (deleted : AllODeletedCMolecule M.data)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : LabelConfiguration d previous → ℝ) (equal : first =ᵐ[volume] second) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume, ∀ fA : PhasePoint d → ℝ,
      Section5GeometricMixedSourceWeight.sourceStep M deleted previous Q included roots hd positive tau fA first root =
        Section5GeometricMixedSourceWeight.sourceStep M deleted previous Q included roots hd positive tau fA second root := by
  let embedding : {label : ℕ // label ∈ previous} ↪ Fin M.data.incidence.lineCount :=
    { toFun := fun label => ((M.labels.linesLabeledByEquiv previous included).symm label).1.val
      inj' := by
        intro firstLabel secondLabel same
        apply (M.labels.linesLabeledByEquiv previous included).symm.injective
        apply Subtype.ext
        exact Identity.equivFin.injective same }
  let restrict := fun phases : Configuration d M.data.incidence.lineCount => fun label => phases (embedding label)
  have inputEqual : (first ∘ restrict) =ᵐ[volume] (second ∘ restrict) :=
    (restriction_quasiMeasurePreserving embedding).ae equal
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
  have operators := ae_geometricUnsignedOperator_weighted_congr deleted labels hd positive tau
    (first ∘ restrict) (second ∘ restrict) inputEqual
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d M.data labels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d M.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.data)))
      (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data labels).symm
  have sections := Measure.ae_ae_of_ae_prod (inversePreserving.quasiMeasurePreserving.ae operators)
  filter_upwards [(rootFromLabels_preserving M roots d).quasiMeasurePreserving.ae sections] with root good
  intro fA
  unfold Section5GeometricMixedSourceWeight.sourceStep
  congr 1
  apply integral_congr_ae
  filter_upwards [good] with nonroot same
  exact same (fun phases => ∏ line : M.data.incidence.Line,
    if M.labels line ∈ previous then 1 else fA (phases line.val))

end
end Boltzmann.HardSphere.Section5GeometricSourceAEPropagation
