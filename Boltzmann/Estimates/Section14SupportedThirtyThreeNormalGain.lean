module

public import Boltzmann.Estimates.Section14ActualThirtyThreeNormalBound
public import Boltzmann.Estimates.Prop1217ActualThirtyThreeANativeContactKernel

/-!
# SAME actual terminal 33A source with readback, normal bound and gain

The established supported-kernel construction restricts the SAME actual
factory source by original contact/readback. Its complete original joint
law is preserved, and measure domination transports the proved normal
and good bounds to that SAME supported source at every fixed input.
Consumer: the complete original q and causal support factors in14.28/P6.1.
This does not identify an arbitrary whole mixed fixed-spine source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem supported_joint_kernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
    (mu : Measure Y) (base : Measure X) (reader : Y → X) (hr : Measurable reader)
    (contact : Set Y) (hc : MeasurableSet contact) (sourceContact : ∀ᵐ y ∂mu, y ∈ contact)
    (K : Kernel X Y) [IsSFiniteKernel K]
    (source : ∀ T : X × Y → ℝ≥0∞, Measurable T →
      (∫⁻ state, T (reader state, state) ∂mu) =
        ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂base) :
    ∃ L : Kernel X Y, IsSFiniteKernel L ∧
      (∀ T : X × Y → ℝ≥0∞, Measurable T →
        (∫⁻ state, T (reader state, state) ∂mu) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂L fixed ∂base) ∧
      (∀ fixed, L fixed ≤ K fixed) ∧
      ∀ fixed, ∀ᵐ state ∂L fixed, reader state = fixed ∧ state ∈ contact := by
  let good : Set (X × Y) := {pair | reader pair.2 = pair.1 ∧ pair.2 ∈ contact}
  have hg : MeasurableSet good :=
    (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst).inter
      (hc.preimage measurable_snd)
  let weight : X × Y → NNReal := good.indicator (fun _ => 1)
  have hw : Measurable weight := measurable_const.indicator hg
  let L := K.withDensity (fun fixed state => (weight (fixed, state) : ℝ≥0∞))
  letI : IsSFiniteKernel L := by dsimp only [L]; infer_instance
  refine ⟨L, inferInstance, ?_, ?_, ?_⟩
  · intro T hT
    have law := source (fun pair => (weight pair : ℝ≥0∞) * T pair)
      (hw.coe_nnreal_ennreal.mul hT)
    calc
      _ = ∫⁻ state, (weight (reader state, state) : ℝ≥0∞) *
          T (reader state, state) ∂mu := by
        apply lintegral_congr_ae
        filter_upwards [sourceContact] with state hstate
        have member : (reader state, state) ∈ good := ⟨rfl, hstate⟩
        simp only [weight, Set.indicator_of_mem member, ENNReal.coe_one, one_mul]
      _ = ∫⁻ fixed, ∫⁻ state, (weight (fixed, state) : ℝ≥0∞) *
          T (fixed, state) ∂K fixed ∂base := law
      _ = _ := by
        apply lintegral_congr
        intro fixed
        exact (Kernel.lintegral_withDensity K
          (f := fun fixed state => (weight (fixed, state) : ℝ≥0∞))
          hw.coe_nnreal_ennreal fixed
          (hT.comp (measurable_const.prodMk measurable_id))).symm
  · intro fixed
    change K.withDensity (fun fixed state => (weight (fixed, state) : ℝ≥0∞)) fixed ≤ K fixed
    rw [Kernel.withDensity_apply K
      (f := fun fixed state => (weight (fixed, state) : ℝ≥0∞)) hw.coe_nnreal_ennreal]
    have bounded : (fun state => (weight (fixed, state) : ℝ≥0∞)) ≤ᵐ[K fixed] 1 := by
      apply ae_of_all
      intro state
      by_cases belongs : (fixed, state) ∈ good <;> simp [weight, belongs]
    exact (withDensity_mono bounded).trans_eq (withDensity_one (μ := K fixed))
  · intro fixed
    change ∀ᵐ state ∂K.withDensity
      (fun fixed state => (weight (fixed, state) : ℝ≥0∞)) fixed,
        reader state = fixed ∧ state ∈ contact
    rw [Kernel.withDensity_apply K
      (f := fun fixed state => (weight (fixed, state) : ℝ≥0∞)) hw.coe_nnreal_ennreal]
    apply (ae_withDensity_iff
      (hw.coe_nnreal_ennreal.comp (measurable_const.prodMk measurable_id))).mpr
    exact ae_of_all _ fun state nonzero => by
      by_contra absent
      have outside : (fixed, state) ∉ good := absent
      change (weight (fixed, state) : ℝ≥0∞) ≠ 0 at nonzero
      simp only [weight, Set.indicator_of_notMem outside, ENNReal.coe_zero, ne_eq, not_true_eq_false] at nonzero

/-- Actual 33A terminal geometry chooses a supported native joint kernel
before tests, with genuine gains and contact/readback at EVERY fixed input. -/
theorem section14_actual_terminal_thirtyThree_supported_normal_and_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular) :
    let target := terminalData tree terminal
    ∃ (F G : target.incidence.Atom) (firstPort secondPort : target.incidence.Port),
      F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
      target.incidence.portAtom firstPort = F ∧ target.incidence.portAtom secondPort = G ∧
      target.incidence.edgeForm (target.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      target.incidence.edgeForm (target.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      target.incidence.portEdge firstPort ≠ target.incidence.portEdge secondPort ∧
      (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge firstPort ∨ edge = target.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (p : target.incidence.Definition73AtomBranchPresentationFamily)
          (schedule : target.incidence.Definition73AtomLinearization),
        ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel K ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂K fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
              ∀ atom : target.incidence.Atom,
                state ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
          (∀ (tau : PositiveLayerWidth)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ), Measurable Q →
            ∀ (B R : ℝ), 0 ≤ R → (∀ state, |Q state| ≤ B) →
              (∀ state, Q state ≠ 0 →
                (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
              let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
              let coefficient := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
                (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
                ENNReal.ofReal (tau.1 : ℝ)
              ∀ fixed, Integrable Q (K fixed) ∧
                ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≤ coefficient ∧
                |factor * ∫ state, Q state ∂K fixed| ≤ coefficient.toReal) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
              ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                (∀ state, Q state ≠ 0 →
                  (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
                (target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
                  ∀ state, Q state ≠ 0 →
                    (epsilon ^ (1 - upsilon) ≤
                      max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                          (state.1 (target.incidence.portEdge secondPort)).1‖
                        ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                          (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
                      epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
                let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂K fixed
                let bound := B * epsilon ^ upsilon *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
                Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
                  definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, native⟩ :=
    section14_actual_terminal_thirtyThree_gain_and_normal_bound tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d hd2 epsilon he p schedule
  obtain ⟨K, hK, source, normal, gains⟩ := native d hd2 epsilon he p schedule
  letI : IsSFiniteKernel K := hK
  have hc : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (p atom).measurableSet_definition73RegularContactStateSet epsilon
  obtain ⟨L, hL, law, dominated, contact⟩ := supported_joint_kernel
    (schedule.definition73ScheduledRegularJointMeasure p epsilon)
    volume (fun state => definition73RestrictFixedPhase d target.incidence state.1)
    ((measurable_definition73RestrictFixedPhase d target.incidence).comp measurable_fst) _ hc
    (schedule.ae_definition73ScheduledRegularJointMeasure_contact
      (terminalWellFormed tree terminal).linePathWellFormed p epsilon) K source
  letI : IsSFiniteKernel L := hL
  refine ⟨L, hL, law, contact, ?_, ?_⟩
  · intro tau Q hQ B R nonnegativeRadius bounded support factor coefficient fixed
    have original := normal tau Q hQ B R nonnegativeRadius bounded support fixed
    have nonnegativeFactor : 0 ≤ factor := by
      dsimp only [factor, definition73AssociatedEpsilonFactor]
      exact (zpow_pos he _).le
    have finiteCoefficient : coefficient ≠ ∞ := by
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne))
        ENNReal.ofReal_ne_top
    have absolute : ENNReal.ofReal factor *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂L fixed) ≤ coefficient :=
      (mul_le_mul_right (lintegral_mono' (dominated fixed) le_rfl) _).trans original.2.1
    refine ⟨original.1.mono_measure (dominated fixed), absolute, ?_⟩
    calc
      |factor * ∫ state, Q state ∂L fixed| ≤
          (ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂L fixed)).toReal := by
        rw [abs_mul, abs_of_nonneg nonnegativeFactor, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal nonnegativeFactor]
        apply mul_le_mul_of_nonneg_left _ nonnegativeFactor
        simpa only [Real.norm_eq_abs] using norm_integral_le_lintegral_norm (μ := L fixed) Q
      _ ≤ coefficient.toReal := ENNReal.toReal_mono finiteCoefficient absolute
  · intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
    have original := gains tau small upsilon hu Cstar Q hQ B hB bounded support cases
    refine ⟨measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable, ?_⟩
    intro fixed
    have hE : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon := by
      unfold definition73AssociatedEpsilonFactor
      positivity
    have finite : (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) < ∞ := by
      simpa only [hasFiniteIntegral_iff_norm, Real.norm_eq_abs] using
        (original.2 fixed).1.hasFiniteIntegral
    have absolute : definition73AssociatedEpsilonFactor d target.incidence epsilon *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂L fixed).toReal ≤ bound :=
      (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono finite.ne (lintegral_mono' (dominated fixed) le_rfl)) hE).trans
        (original.2 fixed).2.2
    refine ⟨(original.2 fixed).1.mono_measure (dominated fixed), ?_, absolute⟩
    change |definition73AssociatedEpsilonFactor d target.incidence epsilon *
      ∫ state, Q state ∂L fixed| ≤ bound
    rw [abs_mul, abs_of_nonneg hE]
    refine (mul_le_mul_of_nonneg_left ?_ hE).trans absolute
    simpa only [Real.norm_eq_abs] using norm_integral_le_lintegral_norm (μ := L fixed) Q
end

end Boltzmann.HardSphere
