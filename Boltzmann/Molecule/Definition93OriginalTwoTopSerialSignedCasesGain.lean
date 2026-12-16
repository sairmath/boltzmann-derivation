module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialBranchAssembly
public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialDistinctLayerShortGain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Original serial two-top signed bounds for the paper's two cases



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed
pages 78--79, including the final distinct-original-layer paragraph.
The ORIGINAL fixed ends F.top0/G.top1, serial bond F.bottom0=G.top0,
complete real test Q and actual retained-top source remain unchanged.
F is C, while G retains either actual backward kernel.

The original literal alternative (9.22), OR distinct original layers,
suffices. A measurable original-clock gap partition places the long-gap
part under the original alternative; its complement uses the proved
ONE reflected short window, with exact native width epsilon^upsilon.
There is no extra factor two, reversed original domain or branch premise.

The serial small-axis coefficient is (3+T)*B*sphereMass*ballVolume*tau:
it has neither the transverse-cylinder factor nor an extra fixed-speed
flux factor. The other native coefficients are unchanged. Their finite
sum and the positive ORIGINAL epsilon factor prove raw-source L1 BEFORE
the signed integral estimate. No L1, contact, source-law or AE premise is
introduced, and no uniform logarithmic, unrestricted Delta or complete
Proposition 9.3 conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialSignedCasesGain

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

/-- The paper's original alternative OR distinct original layers gives
genuine integrability and a signed normalized bound on the unchanged
actual retained-top source. All branch partitions are proved internally. -/
theorem integrable_and_abs_normalizedIntegral_le_original_cases
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon ≤ 1 / 3)
    (tau : PositiveLayerWidth) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2‖ ≤ R)
    (cases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      (∀ state, Q state ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|))) :
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma := HardSphere.collisionSphereMeasure d
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma Set.univ * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * 2 ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L *
      ENNReal.ofReal (R + ‖(fixed fixedG).2‖) * ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * ENNReal.ofReal B
    let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
    let Khigh : ℝ≥0∞ := c *
      (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
        4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
        Y * ENNReal.ofReal (tau.1 : ℝ))
    let half : ℝ := (2 * R) ^ d +
      16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
        (R + ‖(fixed fixedG).2‖) * (2 * R) ^ (d - 1)
    let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ)
    let Ksmall : ℝ≥0∞ := ENNReal.ofReal (3 + T) * ENNReal.ofReal B * W * ENNReal.ofReal (tau.1 : ℝ)
    let Kshort : ℝ≥0∞ := c * W
    Integrable Q (retainedFixedTopKernel schedule
      wellFormed.linePathWellFormed presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule
          wellFormed.linePathWellFormed presentations epsilon fixed| ≤
      (g * (Khigh + Khalf + Ksmall + Kshort)).toReal := by
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma := HardSphere.collisionSphereMeasure d
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma Set.univ * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * 2 ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L *
    ENNReal.ofReal (R + ‖(fixed fixedG).2‖) * ENNReal.ofReal (2 * R) ^ (d - 1))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * ENNReal.ofReal B
  let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  let Khigh : ℝ≥0∞ := c *
    (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
      4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal (tau.1 : ℝ))
  let half : ℝ := (2 * R) ^ d +
    16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
      (R + ‖(fixed fixedG).2‖) * (2 * R) ^ (d - 1)
  let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ)
  let Ksmall : ℝ≥0∞ := ENNReal.ofReal (3 + T) * ENNReal.ofReal B * W * ENNReal.ofReal (tau.1 : ℝ)
  let Kshort : ℝ≥0∞ := c * W
  let K := g * (Khigh + Khalf + Ksmall + Kshort)
  let mu := retainedFixedTopKernel schedule
    wellFormed.linePathWellFormed presentations epsilon fixed
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  have pbound (state) : P state ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (bound state)
  have original (state) (nonzero : P state ≠ 0) : Q state ≠ 0 := by
    intro zero
    exact nonzero (by simp only [P, zero, abs_zero, ENNReal.ofReal_zero])
  have assembled (test : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
      (meas : Measurable test) (bounded : ∀ state, test state ≤ ENNReal.ofReal B)
      (supported : ∀ state, test state ≠ 0 →
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
        ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
        (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
      ENNReal.ofReal factor * (∫⁻ state, test state ∂mu) ≤ g * (Khigh + Khalf + Ksmall) :=
    OriginalTwoTopSerialBranchAssembly.lintegral_retainedFixedTopKernel_original_alternative_le
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hd he heOne upsilon hupsilon
      tau fixed test meas (ENNReal.ofReal B) R hR bounded supported
  have norm_bound : ENNReal.ofReal factor * (∫⁻ state, P state ∂mu) ≤ K := by
    rcases cases with layers | alternative
    · let long : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
        {state | epsilon ^ upsilon ≤ |state.2 F - state.2 G|}
      have long_measurable : MeasurableSet long := by
        apply measurableSet_le measurable_const
        fun_prop
      let Plong := long.indicator P
      let Pshort := longᶜ.indicator P
      have hlong : Measurable Plong := hP.indicator long_measurable
      have hshort : Measurable Pshort := hP.indicator long_measurable.compl
      have cutoff_bound (s : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
          (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
          s.indicator P state ≤ ENNReal.ofReal B := by
        by_cases member : state ∈ s
        · simpa only [Set.indicator_of_mem member] using pbound state
        · simp only [Set.indicator_of_notMem member]
          exact bot_le
      have cutoff_support
          (s : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
          (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
          (nonzero : s.indicator P state ≠ 0) :
          Q state ≠ 0 ∧ state ∈ s := by
        have member : state ∈ s := by
          by_contra outside
          exact nonzero (Set.indicator_of_notMem outside P)
        exact ⟨original state (by simpa only [Set.indicator_of_mem member] using nonzero), member⟩
      have long_bound := assembled Plong hlong (cutoff_bound long)
        (fun state nonzero => by
          obtain ⟨qNonzero, gap⟩ := cutoff_support long state nonzero
          obtain ⟨domain, firstSpeed, secondSpeed⟩ := support state qNonzero
          exact ⟨domain, firstSpeed, secondSpeed, Or.inr gap⟩)
      have short_bound :=
        OriginalTwoTopSerialDistinctLayerShortGain.lintegral_retainedFixedTopKernel_distinct_layer_short_le
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hC
          (lt_of_lt_of_le (by decide : 0 < 2) hd) he tau layers (epsilon ^ upsilon)
          fixed Pshort hshort (ENNReal.ofReal B) R hR (cutoff_bound longᶜ)
          (fun state nonzero => by
            obtain ⟨qNonzero, gap⟩ := cutoff_support longᶜ state nonzero
            obtain ⟨domain, firstSpeed, _secondSpeed⟩ := support state qNonzero
            change ¬ epsilon ^ upsilon ≤ |state.2 F - state.2 G| at gap
            exact ⟨domain, firstSpeed, (lt_of_not_ge gap).le⟩)
      have short_normalized : ENNReal.ofReal factor * (∫⁻ state, Pshort state ∂mu) ≤
          g * Kshort := by
        calc
          _ ≤ (c * W) * g := short_bound
          _ = _ := by dsimp only [Kshort]; ac_rfl
      have splitP : Plong + Pshort = P := Set.indicator_self_add_compl long P
      have integral_split : (∫⁻ state, P state ∂mu) =
          (∫⁻ state, Plong state ∂mu) + ∫⁻ state, Pshort state ∂mu := by
        calc
          _ = ∫⁻ state, Plong state + Pshort state ∂mu := by
            apply lintegral_congr
            intro state
            exact congrFun splitP.symm state
          _ = _ := lintegral_add_left hlong Pshort
      calc
        _ = ENNReal.ofReal factor * (∫⁻ state, Plong state ∂mu) +
            ENNReal.ofReal factor * (∫⁻ state, Pshort state ∂mu) := by
          rw [integral_split, mul_add]
        _ ≤ g * (Khigh + Khalf + Ksmall) + g * Kshort :=
          add_le_add long_bound short_normalized
        _ = K := (mul_add _ _ _).symm
    · have gained := assembled P hP pbound (fun state nonzero => by
        have qNonzero := original state nonzero
        obtain ⟨domain, firstSpeed, secondSpeed⟩ := support state qNonzero
        exact ⟨domain, firstSpeed, secondSpeed, alternative state qNonzero⟩)
      exact gained.trans (mul_le_mul_right
        (le_add_of_nonneg_right (show 0 ≤ Kshort from bot_le)) g)
  have sigma_finite : sigma Set.univ ≠ ∞ := measure_ne_top _ _
  have V_finite : V ≠ ∞ := measure_closedBall_lt_top.ne
  have W_finite : W ≠ ∞ := ENNReal.mul_ne_top sigma_finite V_finite
  have D_finite : D ≠ ∞ := by dsimp only [D]; finiteness
  have X_finite : X ≠ ∞ := ENNReal.mul_ne_top D_finite V_finite
  have Y_finite : Y ≠ ∞ := by
    dsimp only [Y]
    exact ENNReal.mul_ne_top D_finite (by finiteness)
  have c_finite : c ≠ ∞ := by
    have literal : c = ENNReal.ofReal (B * (‖(fixed fixedF).2‖ + R)) := by
      rw [ENNReal.ofReal_mul hB, mul_comm]
    rw [literal]
    exact ENNReal.ofReal_ne_top
  have high_finite : Khigh ≠ ∞ := by
    dsimp only [Khigh]
    apply ENNReal.mul_ne_top c_finite
    finiteness
  have half_finite : Khalf ≠ ∞ := by
    dsimp only [Khalf]
    finiteness
  have small_finite : Ksmall ≠ ∞ := by
    dsimp only [Ksmall]
    finiteness
  have short_finite : Kshort ≠ ∞ := ENNReal.mul_ne_top c_finite W_finite
  have finite : K ≠ ∞ := by
    dsimp only [K]
    finiteness
  exact integrable_and_abs_mul_integral_le mu Q hQ factor (zpow_pos he _) K finite norm_bound

end

end Boltzmann.Molecule.OriginalTwoTopSerialSignedCasesGain
