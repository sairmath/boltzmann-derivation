module

public import Boltzmann.HardSphere.Section5RetainedPenroseMarginal
public import Boltzmann.HardSphere.Section5RetainedOutputContraction
public import Boltzmann.HardSphere.Section5CanonicalPaperMarginal
public import Boltzmann.Statistical.GrandCanonical

/-!
# Genuine native retained-operator L1 bounds

Lift native input with a unit-mass complementary density from the original
one-particle law. The already proved full operator contraction and exact
complementary marginal then give native L1 and contraction. This supplies
the inner operator bounds needed before nonroot integration in (5.38).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section
local instance nativeContractionComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem unit_density {d : ℕ} (I : Type*) [Fintype I]
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    ∃ g : (I → PhasePoint d) → ℝ, Integrable g volume ∧ (∀ point, 0 ≤ g point) ∧ (∫ point, g point) = 1 := by
  let chart := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card I) => PhasePoint d) (Fintype.equivFin I)
  have preserving := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (Fintype.card I) => PhasePoint d) (Fintype.equivFin I)
  let density := fun point : Configuration d (Fintype.card I) => (productDensity f0 point).toReal
  have densityL1 : Integrable density volume :=
    integrable_toReal_of_lintegral_ne_top (measurable_productDensity f0.measurable_toFun).aemeasurable
      (by rw [lintegral_productDensity_eq_one]; exact ENNReal.one_ne_top)
  have unit : (∫ point, density point) = 1 := by
    rw [show density = (fun point => (productDensity f0 point).toReal) from rfl,
      integral_toReal (measurable_productDensity f0.measurable_toFun).aemeasurable
        (Filter.Eventually.of_forall (fun point => lt_top_iff_ne_top.mpr
          (ENNReal.prod_ne_top (fun particle _ => finite (point particle))))),
      lintegral_productDensity_eq_one, ENNReal.toReal_one]
  exact ⟨fun point => density (chart point), preserving.integrable_comp_of_integrable densityL1,
    fun _ => ENNReal.toReal_nonneg, (preserving.integral_comp chart.measurableEmbedding density).trans unit⟩

/-- Reuse the original finite-product probability density as a nonnegative
unit-mass complementary density. This exposes the existing constructor for
the history-parameter lift without repeating its proof. -/
theorem exists_unit_phase_density {d : ℕ} (I : Type*) [Fintype I]
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    ∃ g : (I → PhasePoint d) → ℝ, Integrable g volume ∧
      (∀ point, 0 ≤ g point) ∧ (∫ point, g point) = 1 :=
  unit_density I f0 finite

private theorem lift_bound {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    (chart : Z ≃ᵐ X × Y) (preserving : MeasurePreserving chart volume (volume.prod volume))
    (g : Y → ℝ) (gL1 : Integrable g volume) (nonnegative : ∀ y, 0 ≤ g y) (unit : (∫ y, g y) = 1)
    (fullOperator : (Z → ℝ) → Z → ℝ) (nativeOperator : (X → ℝ) → X → ℝ)
    (fullL1 : ∀ density, Integrable density volume → Integrable (fullOperator density) volume)
    (fullBound : ∀ density, Integrable density volume → (∫ z, |fullOperator density z|) ≤ ∫ z, |density z|)
    (marginal : ∀ density, Integrable density volume →
      (fun x => ∫ y, fullOperator density (chart.symm (x, y))) =ᵐ[volume]
        nativeOperator (fun x => ∫ y, density (chart.symm (x, y))))
    (rho : X → ℝ) (rhoL1 : Integrable rho volume) :
    Integrable (nativeOperator rho) volume ∧ (∫ x, |nativeOperator rho x|) ≤ ∫ x, |rho x| := by
  let density := fun z : Z => rho (chart z).1 * g (chart z).2
  have tensorL1 : Integrable (fun point : X × Y => rho point.1 * g point.2) (volume.prod volume) :=
    rhoL1.smul_prod gL1
  have densityL1 : Integrable density volume := preserving.integrable_comp_of_integrable tensorL1
  have inputMarginal : (fun x => ∫ y, density (chart.symm (x, y))) = rho := by
    funext x
    simp only [density, MeasurableEquiv.apply_symm_apply]
    rw [integral_const_mul, unit, mul_one]
  have same := marginal density densityL1
  rw [inputMarginal] at same
  have joint : Integrable (fun point : X × Y => fullOperator density (chart.symm point)) (volume.prod volume) :=
    (preserving.symm chart).integrable_comp_of_integrable (fullL1 density densityL1)
  refine ⟨joint.integral_prod_left.congr same, ?_⟩
  calc
    _ = ∫ x, |∫ y, fullOperator density (chart.symm (x, y))| := integral_congr_ae (same.symm.fun_comp abs)
    _ ≤ ∫ x, ∫ y, |fullOperator density (chart.symm (x, y))| := by
      apply integral_mono joint.integral_prod_left.abs joint.abs.integral_prod_left
      intro x
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y => fullOperator density (chart.symm (x, y)))
    _ = ∫ z, |fullOperator density z| := (integral_integral joint.abs).trans
      ((preserving.symm chart).integral_comp chart.symm.measurableEmbedding (fun z => |fullOperator density z|))
    _ ≤ ∫ z, |density z| := fullBound density densityL1
    _ = ∫ point : X × Y, |rho point.1| * g point.2 ∂volume.prod volume := by
      have read (z : Z) : |density z| = |rho (chart z).1| * g (chart z).2 := by
        dsimp only [density]
        rw [abs_mul, abs_of_nonneg (nonnegative _)]
      simp_rw [read]
      exact preserving.integral_comp chart.measurableEmbedding (fun point => |rho point.1| * g point.2)
    _ = _ := (integral_prod_mul (μ := (volume : Measure X)) (ν := (volume : Measure Y))
      (fun x => |rho x|) g).trans (by rw [unit, mul_one])

/-- The complete original native signed Penrose operator is genuinely L1
and contracts native input L1, with every original weight retained. -/
theorem retainedNativeOperator_L1_bound
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (rho : Configuration d (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount → ℝ)
    (rhoL1 : Integrable rho volume) :
    let native := phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1)
      (fun initial => retainedNativePenroseWeight hd positive tau split small initial * rho initial)
    Integrable native volume ∧ (∫ output, |native output|) ≤ ∫ initial, |rho initial| := by
  let M := retainedCanonicalOneLayer split
  let bounds := retainedCanonical_labelBounds split
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  obtain ⟨g, gL1, nonnegative, unit⟩ := unit_density
    (Definition51ComplementLabel (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) f0 finite
  exact lift_bound (canonicalProductCoordinates M bounds d) (canonicalProductCoordinates_measurePreserving M bounds d)
    g gL1 nonnegative unit (retainedActualPenroseOperator hd positive tau split small)
    (fun density => phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1)
      (fun initial => retainedNativePenroseWeight hd positive tau split small initial * density initial))
    (integrable_retainedActualPenroseOperator hd positive tau split small)
    (integral_abs_retainedActualPenroseOperator_le hd positive tau split small)
    (ae_retainedActualPenroseOperator_complementIntegral hd positive tau split small) rho rhoL1

/-- The complete original chronological majorant has the same native L1
bound under its original structural cluster caps. -/
theorem canonicalNativePaperOperator_L1_bound
    {d N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (rho : Configuration d M.molecule.data.incidence.lineCount → ℝ) (rhoL1 : Integrable rho volume) :
    let native := phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
      (fun initial => canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma
        tau index initial * rho initial)
    Integrable native volume ∧ (∫ output, |native output|) ≤ ∫ initial, |rho initial| := by
  let Complement := Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted bounds M.molecule.labels.injective
  let weight := fun initial => paperWeight M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index
  let fullOperator := fun density : Definition51FullConfiguration d N → ℝ => phaseFiberSumReal (canonicalGeometricUpdate M deleted bounds hd positive tau tau.1)
    (fun initial => weight initial * density initial)
  have fullL1 (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
      Integrable (fullOperator density) volume :=
    (integrable_integral_canonicalPaperOperator M deleted bounds clusterBounds hd positive capPositive tau
      index density inputL1).1
  have fullBound (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
      (∫ output, |fullOperator density output|) ≤ ∫ initial, |density initial| := by
    apply integral_abs_canonicalWeightedOperator_le M deleted bounds hd positive parameters.Lambda parameters.Gamma
      tau (canonicalDeleted_componentCaps_of_exactBounds M deleted parameters clusterBounds) capPositive weight density
    · intro initial active
      exact paperWeight_ne_zero_clusterSupport M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index active
    · intro initial
      have bound := paperWeight_mem_Icc M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial index
      exact (abs_of_nonneg bound.1).trans_le bound.2
    · exact inputL1
    · exact integrable_actualPaperWeight_mul M boundary hd positive parameters.Lambda parameters.Gamma capPositive tau
        index density inputL1
  obtain ⟨g, gL1, nonnegative, unit⟩ := unit_density
    (Definition51ComplementLabel (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) f0 finite
  exact lift_bound (canonicalProductCoordinates M bounds d) (canonicalProductCoordinates_measurePreserving M bounds d)
    g gL1 nonnegative unit fullOperator
    (fun density => phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
      (fun initial => canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma
        tau index initial * density initial)) fullL1 fullBound
    (ae_canonicalPaperOperator_complementIntegral M deleted bounds hd positive parameters.Lambda parameters.Gamma
      tau index capPositive) rho rhoL1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
