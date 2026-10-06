module

public import Boltzmann.Molecule.Definition93OriginalTwoTopDistinctLayerShortGain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Original two-top signed short-window integral

Locked arXiv:2408.07818v3, Proposition9.3(1),
complete printed78--79, final distinct-layer paragraph and the signed
test in (9.26). The original fixed ends, source, whole real Q and original
clocks are unchanged. The proved nonnegative short-window bound applied
to ofReal(abs Q) has a finite native coefficient. Positivity of the
original epsilon factor therefore proves genuine raw-source L1 before
the signed integral estimate. No L1, source equality, contact, ambient-AE
trace or measurable-profile assumption is added.

The coefficient is the toReal of the exact native ENNReal product, keeping
all real delta including zero/negative totalization. This branch does not
assemble the alternative case or claim unrestricted Delta/P9.3/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopDistinctLayerSignedGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
open scoped ENNReal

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

/-- Original distinct layers and a short original-clock gap imply actual
raw-source integrability and the signed normalized bound, with the same
original fixed tuple and exact native short-window coefficient. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layer_short
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (delta : ℝ) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      |state.2 F - state.2 G| ≤ delta) :
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * ENNReal.ofReal B
    let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    Integrable Q (retainedFixedTopKernel schedule
      wellFormed.linePathWellFormed presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule
          wellFormed.linePathWellFormed presentations epsilon fixed| ≤
      ((c * V) * ENNReal.ofReal delta).toReal := by
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * ENNReal.ofReal B
  let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  let K := (c * V) * ENNReal.ofReal delta
  let mu := retainedFixedTopKernel schedule
    wellFormed.linePathWellFormed presentations epsilon fixed
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  have gained :=
    OriginalTwoTopDistinctLayerShortGain.lintegral_retainedFixedTopKernel_distinct_layer_short_le
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule hC hd he tau layerDifferent delta fixed
      (fun state => ENNReal.ofReal |Q state|) hQ.abs.ennreal_ofReal (ENNReal.ofReal B) R hR
      (fun state => ENNReal.ofReal_le_ofReal (bound state))
      (fun state nonzero => by
        apply support state
        intro zero
        exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero]))
  have c_finite : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top c_finite V_finite) ENNReal.ofReal_ne_top
  have positive : 0 < factor := zpow_pos he _
  exact integrable_and_abs_mul_integral_le mu Q hQ factor positive K K_finite gained

end

end Boltzmann.Molecule.OriginalTwoTopDistinctLayerSignedGain
