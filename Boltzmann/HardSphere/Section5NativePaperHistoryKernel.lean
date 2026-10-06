module

public import Boltzmann.HardSphere.Section5CanonicalHistoryWeightedTransfer
public import Boltzmann.HardSphere.Section5CanonicalAmbientPaperWeight
public import Boltzmann.HardSphere.Section5RetainedNativeContraction

/-!
# Joint L1 of the original native paper kernel

The accepted complementary unit density and exact canonical fiber reader
lift the native history kernel to the ambient weighted operator. Its joint
L1 has already been proved. Integrating the unchanged complement returns
the original native kernel with the same complete chronological weight.
No separate-section L1 inference or geometric measurability premise is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance nativeHistoryComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private def historySplit {X Y Z R : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace R]
    (chart : Z ≃ᵐ X × Y) : Z × R ≃ᵐ (X × R) × Y :=
  ((chart.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

private theorem historySplit_preserving {X Y Z R : Type*}
    [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z] [MeasureSpace R]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] [SigmaFinite (volume : Measure R)]
    (chart : Z ≃ᵐ X × Y) (preserving : MeasurePreserving chart) :
    MeasurePreserving (historySplit (R := R) chart) := by
  have assoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (X × R) × Y ≃ᵐ X × (R × Y)) :=
    volume_preserving_prodAssoc
  exact (assoc.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id (volume : Measure X)).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure Y)) (ν := (volume : Measure R)))).comp
        (volume_preserving_prodAssoc.comp (preserving.prod (MeasurePreserving.id (volume : Measure R)))))

private theorem integrable_native_of_history_marginal {X Y Z R : Type*}
    [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z] [MeasureSpace R]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] [SigmaFinite (volume : Measure R)]
    (chart : Z ≃ᵐ X × Y) (preserving : MeasurePreserving chart)
    (g : Y → ℝ) (unit : (∫ y, g y) = 1)
    (full : Z × R → ℝ) (fullL1 : Integrable full) (native : X × R → ℝ)
    (readback : ∀ᵐ output : Z ∂volume, ∀ history : R,
      full (output, history) = native ((chart output).1, history) * g (chart output).2) :
    Integrable native := by
  let split := historySplit (R := R) chart
  have preservingSplit := historySplit_preserving (R := R) chart preserving
  have inverse := preservingSplit.symm split
  have joint := inverse.integrable_comp_of_integrable fullL1
  have lifted := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure Z)) (ν := (volume : Measure R))).ae readback
  have sections := Measure.ae_ae_of_ae_prod (inverse.quasiMeasurePreserving.ae lifted)
  apply joint.integral_prod_left.congr
  filter_upwards [sections] with output good
  calc
    (∫ frozen : Y, full (split.symm (output, frozen))) =
        ∫ frozen : Y, native output * g frozen := by
      apply integral_congr_ae
      filter_upwards [good] with frozen read
      change full (chart.symm (output.1, frozen), output.2) = native (output.1, output.2) * g frozen
      have same := read output.2
      change full (chart.symm (output.1, frozen), output.2) =
        native ((chart (chart.symm (output.1, frozen))).1, output.2) *
          g (chart (chart.symm (output.1, frozen))).2 at same
      simpa only [chart.apply_symm_apply] using same
    _ = native output := by rw [integral_const_mul, unit, mul_one]

/-- The SAME native geometric flow and complete native paper weight have
joint L1 output for arbitrary joint native/history input. The complementary
unit density is constructed from the original initial probability law, and
the actual BODY and contact-order readback supplies the identification. -/
theorem integrable_canonicalNativePaperHistoryKernel
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (rho : Configuration d M.molecule.data.incidence.lineCount × R → ℝ) (rhoL1 : Integrable rho) :
    Integrable (fun output : Configuration d M.molecule.data.incidence.lineCount × R =>
      phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma
          tau index initial * rho (initial, output.2)) output.1) := by
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Definition51FullConfiguration d N)) := Measure.pi.sigmaFinite _
  let chart := canonicalProductCoordinates M bounds d
  have preserving := canonicalProductCoordinates_measurePreserving M bounds d
  obtain ⟨g, gL1, _nonnegative, unit⟩ := exists_unit_phase_density
    (Definition51ComplementLabel (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) f0 finite
  let density : Definition51FullConfiguration d N × R → ℝ := fun input =>
    rho ((chart input.1).1, input.2) * g (chart input.1).2
  have densityL1 : Integrable density :=
    (historySplit_preserving (R := R) chart preserving).integrable_comp_of_integrable (rhoL1.mul_prod gL1)
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let paper := fun initial => paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index
  let nativeWeight := canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
  let flow := canonicalGeometricUpdate M deleted bounds hd positive tau tau.1
  let nativeFlow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
  let full := fun output : Definition51FullConfiguration d N × R => phaseFiberSumReal flow
    (fun initial => paper initial * density (initial, output.2)) output.1
  let native := fun output : Configuration d M.molecule.data.incidence.lineCount × R =>
    phaseFiberSumReal nativeFlow (fun initial => nativeWeight initial * rho (initial, output.2)) output.1
  have fullL1 : Integrable full := (integrable_integral_canonicalPaperHistoryOperator M deleted bounds
    clusterBounds hd positive capPositive tau index density densityL1).1
  have weights : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paper initial = nativeWeight (chart initial).1 := by
    filter_upwards [ae_paperWeight_eq_body_mul_orderedContact M boundary hd positive
      parameters.Lambda parameters.Gamma tau.1 index] with initial equal
    exact equal.trans ((canonicalNativePaperWeight_readback M deleted bounds hd positive
      parameters.Lambda parameters.Gamma tau index initial).symm.trans
        (congrArg nativeWeight (canonicalProductCoordinates_fst M bounds initial)).symm)
  have badNull : volume {initial | paper initial ≠ nativeWeight (chart initial).1} = 0 := ae_iff.mp weights
  have imageNull := canonicalGeometricUpdate_null_image M deleted bounds hd positive tau tau.1 _ badNull
  apply integrable_native_of_history_marginal chart preserving g unit full fullL1 native
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro history
  have same : full (output, history) = phaseFiberSumReal flow
      (fun initial => nativeWeight (chart initial).1 * density (initial, history)) output := by
    apply tsum_congr
    intro initial
    have read : paper initial.1 = nativeWeight (chart initial.1).1 := by
      by_contra absent
      exact outside ⟨initial.1, absent, initial.2⟩
    exact congrArg (fun weight => weight * density (initial.1, history)) read
  have sectionRead := canonicalOperator_fixedComplement M deleted bounds hd positive tau tau.1
    (fun initial => nativeWeight (chart initial).1 * density (initial, history))
    (chart output).1 (chart output).2
  rw [chart.symm_apply_apply] at sectionRead
  refine same.trans (sectionRead.trans ?_)
  change (∑' initial : {initial // nativeFlow initial = (chart output).1},
    nativeWeight (chart (chart.symm (initial.1, (chart output).2))).1 *
      (rho ((chart (chart.symm (initial.1, (chart output).2))).1, history) *
        g (chart (chart.symm (initial.1, (chart output).2))).2)) =
    (∑' initial : {initial // nativeFlow initial = (chart output).1}, nativeWeight initial.1 *
      rho (initial.1, history)) * g (chart output).2
  simp only [chart.apply_symm_apply, ← mul_assoc, tsum_mul_right]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
