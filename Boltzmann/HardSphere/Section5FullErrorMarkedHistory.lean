module

public import Boltzmann.HardSphere.Section5FullErrorMarkedInputMajorant
public import Boltzmann.HardSphere.Section5NativePaperHistoryKernel

/-!
# Actual error marked kernels with their complete lower history

The exceptional terminal uses every subset of its literal line labels.
Splitting those actual coordinates gives joint input L1; the accepted native
paper-history theorem supplies output L1 with the terminal's own cluster
bounds and indexing. Finite physical fibers commute the same joint prior
through the actual operator. No regular qualification of the error terminal,
conditional output L1 or target recurrence is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics Section5GeometricCSourceWeight
open scoped NNReal BigOperators
noncomputable section

private def selectedIndex (M : LabeledMolecule) (H : Finset ℕ) :=
  fun k : Fin M.data.incidence.lineCount => M.labels ⟨k⟩ ∈ H

private def selectedNames (M : LabeledMolecule) (H : Finset ℕ)
    (included : H ⊆ M.labels.labelSet) :
    {label : ℕ // label ∈ H} ≃ {k : Fin M.data.incidence.lineCount // selectedIndex M H k} where
  toFun label := ⟨((M.labels.linesLabeledByEquiv H included).symm label).1.val,
    (M.labels.mem_linesLabeledBy H _).mp ((M.labels.linesLabeledByEquiv H included).symm label).2⟩
  invFun k := ⟨M.labels ⟨k.1⟩, k.2⟩
  left_inv label := by
    exact (M.labels.linesLabeledByEquiv H included).apply_symm_apply label
  right_inv k := by
    apply Subtype.ext
    have equal := (M.labels.linesLabeledByEquiv H included).symm_apply_apply
      (⟨⟨k.1⟩, (M.labels.mem_linesLabeledBy H _).mpr k.2⟩ : ↥(M.labels.linesLabeledBy H))
    exact congrArg (fun line => line.1.val) equal

private theorem sourceInput_history_L1
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d : ℕ} (M : LabeledMolecule) (H : Finset ℕ) (included : H ⊆ M.labels.labelSet)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (prior : LabelConfiguration d H × R → ℝ) (priorL1 : Integrable prior) :
    Integrable (fun input : Configuration d M.data.incidence.lineCount × R =>
      sourceInput M H included factor (fun root => prior (root, input.2)) input.1) := by
  let Selected := {k : Fin M.data.incidence.lineCount // selectedIndex M H k} → PhasePoint d
  let Rest := {k : Fin M.data.incidence.lineCount // ¬ selectedIndex M H k} → PhasePoint d
  haveI : SigmaFinite (volume : Measure Selected) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure Rest) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (LabelConfiguration d H)) := Measure.pi.sigmaFinite _
  let split : Configuration d M.data.incidence.lineCount ≃ᵐ Selected × Rest :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => PhasePoint d) (selectedIndex M H)
  have splitMP : MeasurePreserving split
      (volume : Measure (Configuration d M.data.incidence.lineCount))
      ((volume : Measure Selected).prod (volume : Measure Rest)) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (α := fun _ : Fin M.data.incidence.lineCount => PhasePoint d)
      (fun _ => (volume : Measure (PhasePoint d))) (selectedIndex M H) using 1 <;> rfl
  let names := selectedNames M H included
  let labelChart : Selected ≃ᵐ LabelConfiguration d H :=
    MeasurableEquiv.piCongrLeft (fun _ : {label : ℕ // label ∈ H} => PhasePoint d) names.symm
  have labelMP : MeasurePreserving labelChart := volume_measurePreserving_piCongrLeft _ names.symm
  let tensor : Rest → ℝ := fun phases => ∏ k, factor (phases k)
  have tensorL1 : Integrable tensor := Integrable.fintype_prod_dep fun _ => factorL1
  let chart : Configuration d M.data.incidence.lineCount × R ≃ᵐ (Selected × R) × Rest :=
    ((split.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc).trans
      (((MeasurableEquiv.refl Selected).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
  have assoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (Selected × R) × Rest ≃ᵐ Selected × (R × Rest))
      (((volume : Measure Selected).prod (volume : Measure R)).prod (volume : Measure Rest))
      ((volume : Measure Selected).prod ((volume : Measure R).prod (volume : Measure Rest))) :=
    volume_preserving_prodAssoc
  have chartMP : MeasurePreserving chart
      ((volume : Measure (Configuration d M.data.incidence.lineCount)).prod (volume : Measure R))
      (((volume : Measure Selected).prod (volume : Measure R)).prod (volume : Measure Rest)) :=
    (assoc.symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure Selected)).prod
        (Measure.measurePreserving_swap (μ := (volume : Measure Rest)) (ν := (volume : Measure R)))).comp
          (volume_preserving_prodAssoc.comp (splitMP.prod (MeasurePreserving.id (volume : Measure R)))))
  have joint := (labelMP.prod (MeasurePreserving.id (volume : Measure R))).integrable_comp_of_integrable priorL1
  have output := chartMP.integrable_comp_of_integrable (joint.mul_prod tensorL1)
  apply output.congr
  filter_upwards [] with input
  change prior (labelChart (split input.1).1, input.2) * tensor (split input.1).2 = _
  unfold sourceInput
  conv_rhs => rw [mul_comm]
  congr 1
  · apply congrArg prior
    apply Prod.ext
    · funext label
      change labelChart (split input.1).1 label = (split input.1).1 (names label)
      have read := MeasurableEquiv.piCongrLeft_apply_apply names.symm
        (β := fun _ : {label : ℕ // label ∈ H} => PhasePoint d) (split input.1).1 (names label)
      simpa only [Equiv.symm_apply_apply] using read
    · rfl
  · let value : Fin M.data.incidence.lineCount → ℝ := fun k =>
      if M.labels ⟨k⟩ ∈ H then 1 else factor (input.1 k)
    have lineProd : (∏ line : M.data.incidence.Line,
        if M.labels line ∈ H then 1 else factor (input.1 line.val)) = ∏ k, value k :=
      Fintype.prod_equiv Identity.equivFin _ _ (fun _ => rfl)
    rw [lineProd, ← Fintype.prod_subtype_mul_prod_subtype (selectedIndex M H) value]
    have selected : (∏ k : {k // selectedIndex M H k}, value k.1) = 1 :=
      Finset.prod_eq_one fun k _ => ite_eq_left k.2
    rw [selected, one_mul]
    exact Finset.prod_congr rfl fun k _ => (ite_eq_right k.2).symm

/-- Every actual full error terminal and every original previous subset
have a jointly integrable marked paper-history kernel. The same prior's
history integral commutes with its complete native paper operator at AE
native outputs. Input factor/prior L1 are explicit; output L1 is derived. -/
theorem fullErrorMarkedHistory_L1_and_ae_integral
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (H : Finset ℕ) (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (capPositive : 1 ≤ parameters.Lambda)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (factor : PhasePoint d → ℝ) (factorL1 : Integrable factor)
    (prior : LabelConfiguration d H × R → ℝ) (priorL1 : Integrable prior) :
    let M := (fullErrorRetainedOneLayer retained).molecule
    let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
      (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
      hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
    let kernel := fun output : Configuration d M.data.incidence.lineCount × R =>
      phaseFiberSumReal flow (fun initial => weight initial *
        sourceInput M H included factor (fun root => prior (root, output.2)) initial) output.1
    Integrable kernel ∧
      ∀ᵐ output : Configuration d M.data.incidence.lineCount ∂volume,
        Integrable (fun history : R => kernel (output, history)) ∧
        phaseFiberSumReal flow (fun initial => weight initial *
          sourceInput M H included factor (fun root => ∫ history : R, prior (root, history)) initial) output =
          ∫ history : R, kernel (output, history) := by
  dsimp only
  let M := (fullErrorRetainedOneLayer retained).molecule
  let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
    Identity.equivFin hd positive tau initial tau.1
  let weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
    (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
    hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained)
  let input := fun paired : Configuration d M.data.incidence.lineCount × R =>
    sourceInput M H included factor (fun root => prior (root, paired.2)) paired.1
  have inputL1 := sourceInput_history_L1 M H included factor factorL1 prior priorL1
  have outputL1 := integrable_canonicalNativePaperHistoryKernel
    (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.2.2.1
    hd positive capPositive tau (fullErrorRetainedIndex retained) f0 finite input inputL1
  refine ⟨outputL1, ?_⟩
  let bad := {initial : Configuration d M.data.incidence.lineCount |
    ¬ Integrable (fun history : R => input (initial, history))}
  have imageNull : volume (flow '' bad) = 0 := volume_image_alexanderModifiedFlow_of_null hd positive
    (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1
    (ae_iff.mp inputL1.prod_right_ae)
  filter_upwards [outputL1.prod_right_ae, measure_eq_zero_iff_ae_notMem.mp imageNull]
    with output integrableOutput outside
  refine ⟨integrableOutput, ?_⟩
  let Fiber := {initial : Configuration d M.data.incidence.lineCount // flow initial = output}
  letI : Fintype Fiber := (finite_fiber_alexanderModifiedFlow hd positive
    (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 output).fintype
  have each (initial : Fiber) : Integrable (fun history : R => weight initial.1 * input (initial.1, history)) := by
    have good : Integrable (fun history : R => input (initial.1, history)) := by
      by_contra absent
      exact outside ⟨initial.1, absent, initial.2⟩
    exact good.const_mul (weight initial.1)
  change (∑' initial : Fiber, weight initial.1 * sourceInput M H included factor
      (fun root => ∫ history : R, prior (root, history)) initial.1) =
    ∫ history : R, ∑' initial : Fiber, weight initial.1 * input (initial.1, history)
  simp_rw [tsum_fintype]
  rw [integral_finsetSum Finset.univ (fun initial _ => each initial)]
  apply Finset.sum_congr rfl
  intro initial _
  rw [integral_const_mul]
  apply congrArg (fun value => weight initial.1 * value)
  exact (integral_const_mul _ _).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
