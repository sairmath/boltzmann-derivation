module

public import Boltzmann.Estimates.Prop1217ActualThirtyThreeANativeKernelGain

/-!
# Full original 33A source gains with arbitrary measurable boundary weights

The actual native kernel's finite absolute-integral bound is integrated
against an arbitrary measurable nonnegative ALL-fixed boundary weight.
Its complete original joint-source identity restores the SAME original
raw test and boundary reader. Infinite weights and integrals are retained.
The result bounds an original weighted source, without evaluating a
native-volume AE statement on an arbitrary singular boundary law.

Actual ancestor joint-source and canonical fixed-tail identification are
still separate obligations; no such source identity is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem weighted_source_gain
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure Y) (base : Measure X) (reader : Y → X) (K : Kernel X Y)
    (source : ∀ T : X × Y → ℝ≥0∞, Measurable T →
      (∫⁻ state, T (reader state, state) ∂mu) =
        ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂base)
    (Q : Y → ℝ) (hQ : Measurable Q) (E C : ℝ) (hE : 0 ≤ E)
    (gain : ∀ᵐ fixed ∂base, Integrable Q (K fixed) ∧
      E * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ C)
    (W : X → ℝ≥0∞) (hW : Measurable W) :
    ENNReal.ofReal E * (∫⁻ state, W (reader state) * ENNReal.ofReal |Q state| ∂mu) ≤
      ENNReal.ofReal C * ∫⁻ fixed, W fixed ∂base := by
  have mass : ∀ᵐ fixed ∂base, ENNReal.ofReal E *
      (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≤ ENNReal.ofReal C := by
    filter_upwards [gain] with fixed facts
    have finite : (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≠ ∞ := by
      have h := (hasFiniteIntegral_iff_norm Q).mp facts.1.hasFiniteIntegral
      simpa only [Real.norm_eq_abs] using h.ne
    calc
      _ = ENNReal.ofReal (E * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal) := by
        rw [ENNReal.ofReal_mul hE, ENNReal.ofReal_toReal finite]
      _ ≤ _ := ENNReal.ofReal_le_ofReal facts.2
  have law := source (fun pair => W pair.1 * ENNReal.ofReal |Q pair.2|)
    ((hW.comp measurable_fst).mul (hQ.abs.ennreal_ofReal.comp measurable_snd))
  calc
    _ = ENNReal.ofReal E * (∫⁻ fixed, W fixed *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ∂base) := by
      rw [law]
      congr 1
      apply lintegral_congr
      intro fixed
      exact lintegral_const_mul (W fixed) hQ.abs.ennreal_ofReal
    _ = ∫⁻ fixed, W fixed * (ENNReal.ofReal E *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed)) ∂base := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro fixed
      ac_rfl
    _ ≤ ∫⁻ fixed, W fixed * ENNReal.ofReal C ∂base := by
      apply lintegral_mono_ae
      filter_upwards [mass] with fixed bound
      exact mul_le_mul_right bound (W fixed)
    _ = _ := by
      rw [lintegral_mul_const _ hW, mul_comm]

/-- An arbitrary nonnegative measurable original ALL-fixed weight
preserves the exact actual 33A normalized source gain. -/
theorem q1217_actual_terminal_thirtyThreeA_weighted_source_gain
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
                ∀ W : Definition73FixedPhaseConfiguration d target.incidence → ℝ≥0∞,
                  Measurable W →
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, W (definition73RestrictFixedPhase d target.incidence state.1) *
                      ENNReal.ofReal |Q state|
                      ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) ≤
                    ENNReal.ofReal (B * epsilon ^ upsilon *
                      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) * ∫⁻ fixed, W fixed := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, factory⟩ :=
    q1217_actual_terminal_thirtyThreeA_native_kernel_gain tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d hd epsilon he p schedule
  obtain ⟨K, _hK, source, _contact, gain⟩ := factory d hd epsilon he p schedule
  intro tau small upsilon hu Cstar Q hQ B hB bounded support cases W hW
  have actual := (gain tau small upsilon hu Cstar Q hQ B hB bounded support cases).2.1
  exact weighted_source_gain (schedule.definition73ScheduledRegularJointMeasure p epsilon) volume
    (fun state => definition73RestrictFixedPhase d target.incidence state.1) K source Q hQ
    (definition73AssociatedEpsilonFactor d target.incidence epsilon)
    (B * epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3))
    (by unfold definition73AssociatedEpsilonFactor; positivity)
    (actual.mono fun _ facts => ⟨facts.1, facts.2.2⟩) W hW

end

end Boltzmann.HardSphere
