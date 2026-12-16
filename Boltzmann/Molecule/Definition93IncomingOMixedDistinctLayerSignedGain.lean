module

public import Boltzmann.Molecule.Definition93IncomingOMixedDistinctLayerShortGain
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Signed short-window gain for the original incoming mixed native source



Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65,
and Proposition 9.3(1), complete printed pages 78--79, especially the
final distinct-layer paragraph and the original signed test in (9.26).

The source is constructed explicitly by binding native free PhasePoint
volume to the actual backward raw-state kernel at the original three-top
chart. The fixed tuple still has the original labels F.top0/G.bottom1.
It is not a retained-TOP source and no fixed flag is changed.

The nonnegative short-window theorem is applied to ofReal(abs Q).
Measurability of the original top assembly proves the lower bind formula.
Its finite native coefficient and the positive original epsilon factor
give genuine integrability of the SAME real Q on this source. Only then
does the actual kernel-composition Fubini theorem identify its signed
integral with the native iterated backward integral.

Both C bond slots, actual G=O, all original raw coordinates and signed
clocks remain unchanged. The coefficient contains one native sphere
mass, one velocity-ball volume and ofReal delta, including delta zero
and negative totalization. No L1, source identity, profile measurability,
contact, alignment, ambient-AE trace or every-physical-fiber premise is
supplied. This is one short-window branch, not complete P9.3 or Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedDistinctLayerSignedGain

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem integrable_and_abs_mul_integral_le
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (Q : X → ℝ) (hQ : Measurable Q) (factor : ℝ) (positive : 0 < factor)
    (K : ℝ≥0∞) (finite : K ≠ ∞)
    (bound : ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≤ K) :
    Integrable Q mu ∧ |factor * ∫ state, Q state ∂mu| ≤ K.toReal := by
  have normalized_finite := lt_of_le_of_lt bound (lt_top_iff_ne_top.mpr finite)
  have raw_finite : (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalized_finite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr positive)
  have integrable : Integrable Q mu := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using raw_finite
  refine ⟨integrable, ?_⟩
  calc
    _ ≤ (ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂mu)).toReal := by
      rw [abs_mul, abs_of_pos positive, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positive.le]
      apply mul_le_mul_of_nonneg_left _ positive.le
      simpa only [Real.norm_eq_abs] using (norm_integral_le_lintegral_norm (μ := mu) Q)
    _ ≤ K.toReal := ENNReal.toReal_mono finite bound

/-- Original distinct layers and a short original-clock gap give raw L1,
the exact signed iterated formula and the normalized short-window bound
on the explicitly constructed native incoming mixed source. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layer_short
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (delta : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      |state.2 F - state.2 G| ≤ delta) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
    let source := (volume : Measure (PhasePoint d)).bind (fun free : PhasePoint d =>
      backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
        (topChart.symm (fixedPair.1, (free, fixedPair.2))))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖fixedPair.1.2‖ + R) * ENNReal.ofReal B
    let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    Integrable Q source ∧
      (∫ state, Q state ∂source) =
        (∫ free : PhasePoint d, ∫ state, Q state
          ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
            (topChart.symm (fixedPair.1, (free, fixedPair.2)))
          ∂(volume : Measure (PhasePoint d))) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂source| ≤ ((c * V) * ENNReal.ofReal delta).toReal := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  let topInput := fun free : PhasePoint d =>
    topChart.symm (fixedPair.1, (free, fixedPair.2))
  have hCoordinates : Measurable (fun free : PhasePoint d =>
      (fixedPair.1, (free, fixedPair.2))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hTopInput := topChart.symm.measurable.comp hCoordinates
  change Measurable topInput at hTopInput
  let kernel := backward.comap topInput hTopInput
  let source := (volume : Measure (PhasePoint d)).bind
    (fun free : PhasePoint d => backward (topInput free))
  have source_eq : source = kernel ∘ₘ (volume : Measure (PhasePoint d)) := rfl
  have hKernelInput := backward.measurable.comp hTopInput
  have lower_eq : (∫⁻ state, ENNReal.ofReal |Q state| ∂source) =
      ∫⁻ free : PhasePoint d, ∫⁻ state, ENNReal.ofReal |Q state|
        ∂backward (topInput free) ∂(volume : Measure (PhasePoint d)) :=
    Measure.lintegral_bind hKernelInput.aemeasurable hQ.abs.ennreal_ofReal.aemeasurable
  let c : ℝ≥0∞ := ENNReal.ofReal (‖fixedPair.1.2‖ + R) * ENNReal.ofReal B
  let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  let K := (c * V) * ENNReal.ofReal delta
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  have gained :=
    IncomingOMixedDistinctLayerShortGain.lintegral_backward_density_distinct_layer_short_le
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hO hd he tau layerDifferent delta fixed
      (fun state => ENNReal.ofReal |Q state|) hQ.abs.ennreal_ofReal (ENNReal.ofReal B) R hR
      (fun state => ENNReal.ofReal_le_ofReal (bound state))
      (fun state nonzero => by
        apply support state
        intro zero
        exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero]))
  change ENNReal.ofReal factor *
    (∫⁻ free : PhasePoint d, ∫⁻ state, ENNReal.ofReal |Q state|
      ∂backward (topInput free) ∂(volume : Measure (PhasePoint d))) ≤ K at gained
  have source_bound : ENNReal.ofReal factor *
      (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤ K := by
    rw [lower_eq]
    exact gained
  have c_finite : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top c_finite V_finite) ENNReal.ofReal_ne_top
  have positive : 0 < factor := zpow_pos he _
  have result := integrable_and_abs_mul_integral_le source Q hQ factor positive K K_finite
    source_bound
  have kernelIntegrable : Integrable Q (kernel ∘ₘ (volume : Measure (PhasePoint d))) := by
    rw [← source_eq]
    exact result.1
  have signed_comp : (∫ state, Q state ∂(kernel ∘ₘ (volume : Measure (PhasePoint d)))) =
      ∫ free : PhasePoint d, ∫ state, Q state ∂kernel free
        ∂(volume : Measure (PhasePoint d)) := by
    rw [Measure.comp_eq_comp_const_apply] at kernelIntegrable ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp kernelIntegrable
  have signed_eq : (∫ state, Q state ∂source) =
      ∫ free : PhasePoint d, ∫ state, Q state ∂backward (topInput free)
        ∂(volume : Measure (PhasePoint d)) := by
    calc
      _ = ∫ state, Q state ∂(kernel ∘ₘ (volume : Measure (PhasePoint d))) := by
        rw [source_eq]
      _ = ∫ free : PhasePoint d, ∫ state, Q state ∂kernel free
          ∂(volume : Measure (PhasePoint d)) := signed_comp
      _ = _ := rfl
  exact ⟨result.1, signed_eq, result.2⟩

end

end Boltzmann.Molecule.IncomingOMixedDistinctLayerSignedGain
