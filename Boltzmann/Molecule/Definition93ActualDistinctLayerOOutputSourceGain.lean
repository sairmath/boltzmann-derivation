module

public import Boltzmann.Molecule.Definition93ActualDistinctLayerIncomingSourceGain
public import Boltzmann.Molecule.Definition93ActualOContactSourceTransfer

/-!
# Distinct original layers for the legal O second output

Locked arXiv:2408.07818v3, Proposition9.3(1),
complete printed pages78--79, legal O j=4 and the final distinct-layer case.

The proved full-phase top1=bottom1 equality is used only AE under the SAME
actual retained O source. A measurable equality cutoff transfers the
original second-output contact to the incoming theorem, leaving both
original incoming speed bounds and every original clock witness unchanged.
The distinct-layer theorem derives its own window split and raw L1.
Integrable.congr and integral_congr_ae restore the SAME original Q.

Every fixed tuple, original epsilon normalization, native measures and all
coefficients including exact short-window width remain unchanged. No
branch/window/clock-gap/L1 premise, ambient AE restriction or forbidden O
first-output assertion is introduced. Original physical clock realization,
native mixed-fixed cut9.26, physical indicators, essential/Delta and full
Proposition9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDistinctLayerOOutputSourceGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- Different original layers remove the literal (9.22) alternative from
the legal O second-output same-Q source bound. The short-window coefficient uses exact
width epsilon^upsilon, and the other coefficients are retained literally. -/
theorem integrable_and_abs_normalizedIntegral_le_distinct_layers_O_output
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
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
        let phase := state.1 (presentation.topEdgeAtSlot 1)
        ‖z₁.2‖ ≤ R ∧ ‖z₂.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes N,
          times ∈ definition73RealAssociatedTimeDomain layers tau ∧
          times first = state.2 atom ∧
          ‖phase.1 - z₇.1 + times second • (phase.2 - z₇.2)‖ ≤ epsilon) :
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
  let mu := retainedFixedBottomKernel schedule presentations epsilon fixed
  let equalSecond : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.1 (presentation.topEdgeAtSlot 1) =
      state.1 (presentation.bottomEdgeAtSlot 1)}
  have equality_measurable : MeasurableSet equalSecond :=
    measurableSet_eq_fun
      ((measurable_pi_apply (presentation.topEdgeAtSlot 1)).comp measurable_fst)
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 1)).comp measurable_fst)
  let cutoff := equalSecond.indicator Q
  have cutoff_measurable : Measurable cutoff := hQ.indicator equality_measurable
  have phases_ae := ActualOContactSourceTransfer.ae_retainedFixedBottomKernel_O_second_phase_eq
    (lt_of_lt_of_le (by decide : 0 < 2) hd2) schedule hpath presentations one
    bottom_shape fixed_shape hO he fixed
  have actual_ae : cutoff =ᵐ[mu] Q := by
    filter_upwards [phases_ae] with state phases
    exact Set.indicator_of_mem (show state ∈ equalSecond from phases) Q
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ equalSecond
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoff_nonzero (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) : Q state ≠ 0 ∧ state ∈ equalSecond := by
    have member : state ∈ equalSecond := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [cutoff, Set.indicator_of_mem member] using nonzero, member⟩
  have estimate :=
    ActualDistinctLayerIncomingSourceGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_incoming
      hd2 schedule hpath presentations one bottom_shape fixed_shape layers tau first second different
      he heOne upsilon hupsilon fixed z₇ cutoff cutoff_measurable B R hB hR
      cutoff_bound (fun state nonzero => by
        obtain ⟨original, equality⟩ := cutoff_nonzero state nonzero
        obtain ⟨speed₁, speed₂, times, domain, clock, contact⟩ := support state original
        change state.1 (presentation.topEdgeAtSlot 1) =
          state.1 (presentation.bottomEdgeAtSlot 1) at equality
        rw [equality] at contact
        exact ⟨speed₁, speed₂, times, domain, clock, contact⟩)
  refine ⟨estimate.1.congr actual_ae, ?_⟩
  have signed := estimate.2
  rw [integral_congr_ae actual_ae] at signed
  exact signed

end

end Boltzmann.Molecule.ActualDistinctLayerOOutputSourceGain
