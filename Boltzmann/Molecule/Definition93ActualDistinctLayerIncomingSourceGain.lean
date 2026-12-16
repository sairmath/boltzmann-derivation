module

public import Boltzmann.Molecule.Definition93ActualIncomingOriginalAlternativeSourceGain
public import Boltzmann.Molecule.Definition93DistinctLayerShortTime
public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound

/-!
# Distinct original layers give the actual incoming source gain

Locked arXiv:2408.07818v3, Proposition 9.3(1),
complete printed pages 78--79, especially the final paragraph of case (1).

The fixed one-sided shortTimeWindow is determined solely by the original
layer labels and epsilon^upsilon. Its measurable inverse image under the
literal local clock partitions the SAME original real test. Inside, the
actual time-window theorem applies directly with midpoint and radius
epsilon^upsilon/2. Window membership is NOT asserted to produce an original
short-gap witness. Outside, the contrapositive of the original layer
theorem gives a long gap for EVERY supplied original-domain witness, so
the already proved original-alternative incoming estimate applies.

Both branches derive their own actual-source integrability before their
integrals are added. Every fixed tuple, both C/O kinds, signed layer times,
the original epsilon factor and the unnormalized sphere measure remain
unchanged. No measurable choice of the original second clock, source-law,
axis, speed-case, supplied window, clock-gap or L1 premise is used.

The original incidence N and local one-atom incidence M remain separate.
Reconstructing the original-domain/second-contact witness through the
native mixed-fixed cut (9.26) is still required for the full two-atom
statement; no physical/essential-supremum or full Proposition 9.3 claim
is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDistinctLayerIncomingSourceGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- Different original layers remove the literal (9.22) alternative from
the incoming same-Q source bound. The short-window coefficient uses exact
width epsilon^upsilon, and the other coefficients are retained literally. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layers_incoming
    {M N : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    (different : layers.atomLayer first ≠ layers.atomLayer second)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (bound : ∀ state, |Q state| ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        let z₁ := state.1 (presentation.bottomEdgeAtSlot 0)
        let z₂ := state.1 (presentation.bottomEdgeAtSlot 1)
        ‖z₁.2‖ ≤ R ∧ ‖z₂.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes N,
          times ∈ definition73RealAssociatedTimeDomain layers tau ∧
          times first = state.2 atom ∧
          ‖z₂.1 - z₇.1 + times second • (z₂.2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let firstEdge : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed firstEdge
    let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
    let Khigh : ℝ≥0∞ := c *
      (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
        C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
    let Khalf : ℝ≥0∞ := c *
      ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
      ENNReal.ofReal (tau.1 : ℝ) * sigma
    let Ksmall : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
      (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
    let Kshort : ℝ := B * (2 * R) * sigma.toReal * V.toReal
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let firstEdge : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  let z₁ := fixed firstEdge
  let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
  let Khigh : ℝ≥0∞ := c *
    (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
      C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
  let Khalf : ℝ≥0∞ := c *
    ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
    ENNReal.ofReal (tau.1 : ℝ) * sigma
  let Ksmall : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
    (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
  let Kshort : ℝ := B * (2 * R) * sigma.toReal * V.toReal
  let mu := retainedFixedBottomKernel schedule presentations epsilon fixed
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let delta : ℝ := epsilon ^ upsilon
  have hdelta : 0 ≤ delta := (Real.rpow_pos_of_pos he _).le
  let window := DistinctLayerShortTime.shortTimeWindow layers tau first second delta
  let short : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.2 atom ∈ window}
  have short_measurable : MeasurableSet short :=
    (DistinctLayerShortTime.shortTimeWindow_measurable_volume
      layers tau first second delta).1.preimage
      ((measurable_pi_apply atom).comp measurable_snd)
  let Qshort := short.indicator Q
  let Qlong := shortᶜ.indicator Q
  have hQshort : Measurable Qshort := hQ.indicator short_measurable
  have hQlong : Measurable Qlong := hQ.indicator short_measurable.compl
  have cutoff_bound (s : Set (Definition73AllEdgeRealAssociatedVariables d M))
      (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |s.indicator Q state| ≤ B := by
    by_cases member : state ∈ s
    · simpa only [Set.indicator_of_mem member] using bound state
    · simpa only [Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_support (s : Set (Definition73AllEdgeRealAssociatedVariables d M))
      (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : s.indicator Q state ≠ 0) : Q state ≠ 0 ∧ state ∈ s := by
    have member : state ∈ s := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [Set.indicator_of_mem member] using nonzero, member⟩
  let tstar : ℝ :=
    if (layers.atomLayer first).1 < (layers.atomLayer second).1 then
      definition75AtomLayerUpperTime layers tau first - delta / 2
    else
      definition75AtomLayerLowerTime layers tau first + delta / 2
  have centered_window : Set.Icc (tstar - delta / 2) (tstar + delta / 2) = window := by
    dsimp only [tstar, window, DistinctLayerShortTime.shortTimeWindow]
    split_ifs
    · exact congrArg₂ (fun a b : ℝ => Set.Icc a b) (by ring) (by ring)
    · exact congrArg₂ (fun a b : ℝ => Set.Icc a b) (by ring) (by ring)
  have short_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Qshort state ≠ 0) :
      state.2 atom ∈ Set.Icc (tstar - delta / 2) (tstar + delta / 2) ∧
        (state.1 (presentation.bottomEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R ∧
        (state.1 (presentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R := by
    obtain ⟨original, member⟩ := cutoff_support short state nonzero
    obtain ⟨speed₁, speed₂, _⟩ := support state original
    refine ⟨?_, ?_, ?_⟩
    · rw [centered_window]
      exact member
    · simpa only [Metric.mem_closedBall, dist_zero_right] using speed₁
    · simpa only [Metric.mem_closedBall, dist_zero_right] using speed₂
  have short_bound :=
    ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
      (lt_of_lt_of_le (by decide : 0 < 2) hd2) schedule hpath presentations one
      bottom_shape fixed_shape he fixed Qshort hQshort B tstar (delta / 2) R R
      hB (div_nonneg hdelta (by norm_num)) hR hR (cutoff_bound short) short_support
  have short_signed : |factor * ∫ state, Qshort state ∂mu| ≤ delta * Kshort := by
    calc
      _ ≤ B * (R + R) * (2 * (delta / 2)) * sigma.toReal * V.toReal := short_bound.2.2
      _ = _ := by dsimp only [Kshort]; ring
  have long_bound :=
    ActualIncomingOriginalAlternativeSourceGain.integrable_and_abs_normalizedIntegral_le_original_alternative_incoming
        hd2 schedule hpath presentations one bottom_shape fixed_shape layers tau first second
        he heOne upsilon hupsilon fixed z₇ Qlong hQlong B R hB hR (cutoff_bound shortᶜ)
        (fun state nonzero => by
          obtain ⟨original, outside⟩ := cutoff_support shortᶜ state nonzero
          obtain ⟨_, speed₂, times, domain, clock, contact⟩ := support state original
          change state.2 atom ∉ window at outside
          have long : delta < |times first - times second| := by
            apply lt_of_not_ge
            intro close
            have member := DistinctLayerShortTime.time_mem_shortTimeWindow_of_mem_domain
              layers tau first second different domain close
            change times first = state.2 atom at clock
            rw [clock] at member
            exact outside member
          exact ⟨speed₂, times, domain, clock, Or.inr long.le, contact⟩)
  have long_signed : |factor * ∫ state, Qlong state ∂mu| ≤
      delta * (Khigh.toReal + Khalf.toReal + Ksmall) := long_bound.2
  have sum_eq : Qshort + Qlong = Q := Set.indicator_self_add_compl short Q
  have sum_ae : Qshort + Qlong =ᵐ[mu] Q :=
    Filter.Eventually.of_forall (fun state => congrFun sum_eq state)
  have actual_integrable : Integrable Q mu :=
    (short_bound.2.1.add long_bound.1).congr sum_ae
  have integral_sum : (∫ state, Q state ∂mu) =
      (∫ state, Qshort state ∂mu) + ∫ state, Qlong state ∂mu := by
    rw [← integral_congr_ae sum_ae]
    exact integral_add short_bound.2.1 long_bound.1
  refine ⟨actual_integrable, ?_⟩
  change |factor * ∫ state, Q state ∂mu| ≤
    delta * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall)
  calc
    _ = |factor * (∫ state, Qshort state ∂mu) +
        factor * (∫ state, Qlong state ∂mu)| := by rw [integral_sum, mul_add]
    _ ≤ |factor * (∫ state, Qshort state ∂mu)| +
        |factor * (∫ state, Qlong state ∂mu)| := abs_add_le _ _
    _ ≤ delta * Kshort + delta * (Khigh.toReal + Khalf.toReal + Ksmall) :=
      add_le_add short_signed long_signed
    _ = _ := by ring

end

end Boltzmann.Molecule.ActualDistinctLayerIncomingSourceGain
