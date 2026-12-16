module

public import Boltzmann.Estimates.Section14ActualThreeAngularNormal
public import Boltzmann.Molecule.Section14TerminalTest
public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# The actual original q receives the normal Three angular estimate

Choose the genuine native factory before tests. The exact inherited-fixed
fiber indicator transports the original weighted amplitude and strict
clock support to a globally eligible native test; its own-source readback
then gives the SAME original q at every inherited tuple. Consumer: the
normal Three factors after original P9.8 absorption in (14.28)/P6.1.
No whole-source law or final Gaussian allocation is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open Section14CausalNearEnvelope
open scoped ENNReal
noncomputable section

private def angular_weight {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (side : Side) (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  (1 : ℝ) + ‖(state.1 (match side with | .bottom => (p atom).bottomEdgeAtSlot 0 | .top => (p atom).topEdgeAtSlot 0)).2 -
    (state.1 (match side with | .bottom => (p atom).bottomEdgeAtSlot 1 | .top => (p atom).topEdgeAtSlot 1)).2‖

private def angular_rhs {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (side : Side) (p : M.Definition73AtomBranchPresentationFamily) (gamma B : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  B * Real.exp (-gamma * ‖(state.1 (match side with
    | .bottom => (p atom).bottomEdgeAtSlot 1 | .top => (p atom).topEdgeAtSlot 1)).2‖ ^ 2)

section Fiber
variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)
  (inputs : ∀ terminal : TerminalComponent tree,
    Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
  (terminal : TerminalComponent tree)
private theorem angular_measurable_reassemble : Measurable (reassemble tree d fixed inputs terminal) := by
  have localInput : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence =>
      (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk measurable_snd
  have source := (terminalMeasurableEquiv tree d).symm.measurable.comp
    ((measurable_update inputs).comp localInput)
  exact ((measurable_definition73GlueFixedPhase d data.incidence fixed).comp source.fst).prodMk source.snd

private theorem angular_readback
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (boundary : definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 =
      terminalFixedParameters tree d fixed inputs terminal) :
    let whole := reassemble tree d fixed inputs terminal state
    terminalState tree d (definition73RestrictFixedPhase d data.incidence whole.1)
      (definition73RestrictStarPhase d data.incidence whole.1, whole.2) terminal = state := by
  let updated := Function.update inputs terminal
    (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)
  let source := (terminalMeasurableEquiv tree d).symm updated
  have sameFixed : terminalFixedParameters tree d fixed updated terminal =
      terminalFixedParameters tree d fixed inputs terminal := by
    apply terminalFixedParameters_eq_of_prefix
    intro earlier before
    have different : earlier ≠ terminal := fun equal => by subst earlier; exact (lt_irrefl _ before)
    exact Function.update_of_ne different _ _
  have fixedRead : definition73RestrictFixedPhase d data.incidence
      (definition73GlueFixedPhase d data.incidence fixed source.1) = fixed := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d data.incidence fixed source.1 edge
  have starRead : definition73RestrictStarPhase d data.incidence
      (definition73GlueFixedPhase d data.incidence fixed source.1) = source.1 := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d data.incidence fixed source.1 edge
  change terminalState tree d
    (definition73RestrictFixedPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1))
    (definition73RestrictStarPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1), source.2)
    terminal = state
  rw [fixedRead, starRead]
  change (definition73GlueFixedPhase d (terminalData tree terminal).incidence
    (terminalFixedParameters tree d fixed (terminalMeasurableEquiv tree d source) terminal)
    (terminalMeasurableEquiv tree d source terminal).1,
    (terminalMeasurableEquiv tree d source terminal).2) = state
  have chart : terminalMeasurableEquiv tree d source = updated := (terminalMeasurableEquiv tree d).apply_symm_apply updated
  rw [chart, sameFixed, ← boundary]
  have current : updated terminal =
      (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2) :=
    by simp only [updated, Function.update_self]
  rw [current]
  refine Prod.ext ?_ rfl
  exact congrArg Subtype.val
    ((definition73StarPhaseFixedFiberMeasurableEquiv d (terminalData tree terminal).incidence
      (definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1)).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)


private theorem angular_original_test (tau : PositiveLayerWidth)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) (measurableQ : Measurable q)
    (weight rhs : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ)
    (weighted : ∀ state, |q state| * weight (originalRead tree d terminal state) ≤
      rhs (originalRead tree d terminal state))
    (nonnegative : ∀ state, 0 ≤ rhs state)
    (support : ∀ state, q state ≠ 0 →
      (originalRead tree d terminal state).2 ∈
        definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau) :
    ∃ test : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ,
      Measurable test ∧ (∀ state, |test state| * weight state ≤ rhs state) ∧
      (∀ state, test state ≠ 0 → state.2 ∈
        definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau) ∧
      ∀ state, definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 =
        terminalFixedParameters tree d fixed inputs terminal →
        test state = q (reassemble tree d fixed inputs terminal state) := by
  let fiber : Set (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :=
    {state | definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 =
      terminalFixedParameters tree d fixed inputs terminal}
  have measurableFiber : MeasurableSet fiber :=
    measurableSet_eq_fun ((measurable_definition73RestrictFixedPhase d _).comp measurable_fst) measurable_const
  let test := fiber.indicator (fun state => q (reassemble tree d fixed inputs terminal state))
  refine ⟨test, (measurableQ.comp (angular_measurable_reassemble tree d fixed inputs terminal)).indicator
    measurableFiber, ?_, ?_, ?_⟩
  · intro state
    by_cases member : state ∈ fiber
    · rw [show test state = q (reassemble tree d fixed inputs terminal state) from Set.indicator_of_mem member _]
      have recovered := angular_readback tree d fixed inputs terminal state member
      have estimate := weighted (reassemble tree d fixed inputs terminal state)
      simpa only [originalRead, recovered] using estimate
    · rw [show test state = 0 from Set.indicator_of_notMem member _]
      simp only [abs_zero, zero_mul]
      exact nonnegative state
  · intro state nonzero
    have member : state ∈ fiber := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have same : test state = q (reassemble tree d fixed inputs terminal state) := Set.indicator_of_mem member _
    have recovered := angular_readback tree d fixed inputs terminal state member
    have supported := support (reassemble tree d fixed inputs terminal state) (same ▸ nonzero)
    simpa only [originalRead, recovered] using supported
  · intro state member
    exact Set.indicator_of_mem (show state ∈ fiber from member) _

end Fiber

attribute [local instance 900] Fintype.ofFinite

/-- The genuine normal Three kernel integrates the original reassembled
q with its original weighted velocity amplitude and clock support. -/
theorem exists_terminal_three_original_angular_normal
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (side : Side) (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
          ∀ (tau : PositiveLayerWidth) (gamma : ℝ), 0 < gamma →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            ∀ (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
            Measurable q → ∀ (B : ℝ), 0 ≤ B →
            (∀ state,
              let value := originalRead tree d terminal state
              |q state| *
              ((1 : ℝ) + ‖(value.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 0
                | .top => (presentations atom).topEdgeAtSlot 0)).2 -
                (value.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 1
                | .top => (presentations atom).topEdgeAtSlot 1)).2‖) ≤
              B * Real.exp (-gamma * ‖(value.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 1
                | .top => (presentations atom).topEdgeAtSlot 1)).2‖ ^ 2)) →
            (∀ state, q state ≠ 0 →
              (originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
              let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              let coefficient := ENNReal.ofReal B * ENNReal.ofReal (tau.1 : ℝ) *
                Estimates.collisionLocalizationMass gamma d
              Integrable localQ native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ coefficient.toReal := by
  intro target schedule
  with_reducible obtain ⟨one, side, presentations, factory⟩ := section14_actual_terminal_three_angular_normal tree terminal shape
  refine ⟨one, side, presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, normal⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, ?_⟩
  intro tau gamma gammaPositive fixed inputs q measurableQ B nonnegativeB weighted support localQ native coefficient
  let weight := angular_weight (M := target.incidence) (d := d) (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) side presentations
  let rhs := angular_rhs (M := target.incidence) (d := d) (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) side presentations gamma B
  with_reducible obtain ⟨test, measurableTest, weightedTest, supported, readback⟩ :=
    (angular_original_test tree d fixed inputs terminal tau q measurableQ weight rhs (by cases side <;> simpa only [weight, rhs, angular_weight, angular_rhs, schedule, Fin.cast, Fin.val_zero] using weighted)
      (fun state => by
        dsimp only [rhs, angular_rhs]
        exact mul_nonneg nonnegativeB (Real.exp_nonneg _)) support)
  with_reducible have result := (normal tau gamma gammaPositive test measurableTest B nonnegativeB (by
      cases side <;> simpa only [weight, rhs, angular_weight, angular_rhs, schedule, Fin.cast, Fin.val_zero] using weightedTest) supported
    (terminalFixedParameters tree d fixed inputs terminal))
  have same : test =ᵐ[native] localQ := by
    filter_upwards [sourceReadback (terminalFixedParameters tree d fixed inputs terminal)] with state read
    exact readback state read
  with_reducible refine ⟨result.1.congr same, ?_, ?_⟩
  · have absoluteSame := lintegral_congr_ae (same.mono fun _ equal =>
      congrArg (fun value : ℝ => ENNReal.ofReal |value|) equal)
    rw [← absoluteSame]
    with_reducible exact (result.2.1)
  · rw [← integral_congr_ae same]
    with_reducible exact (result.2.2)

end
end Boltzmann.Molecule.Section14TerminalTest
