module

public import Boltzmann.Estimates.Section14ThreeClockNearFactory
public import Boltzmann.Estimates.Section14ThreeCausalNearGain

/-!
# Same-source supported clock and causal near gains for an actual Three terminal

The existing event transports are reused on the combined genuine factory.
They retain its clock bound through actual leaf/free/fixed recursion,
original position tests, port exclusions and the causal near envelope.
The common final source is selected before either analytical test.
Consumer: the mixed terminal word for14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14CausalNearEnvelope
open scoped ENNReal
noncomputable section

private theorem clock_terminal_C
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
      (terminalData tree terminal).incidence.IsCMolecule →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                    ∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                      state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ target.incidence.portEdge port ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
                  let selected := event.indicator Q
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                      (((d : ℝ) + 1) * max 0 Cv +
                        if target.incidence.portSide port = .top then 3 else 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  ∀ fixed, Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape kind
      exact section14_actual_C_three_clock_and_event_gain data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization
        shape kind
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape kind
      cases terminal with
      | inl terminal => exact ihFree terminal shape kind
      | inr terminal => exact ihFixed terminal shape kind

private theorem clock_position_C
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : (terminalData tree terminal).incidence.IsCMolecule) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
                (∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                ((∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  ∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge' ∈ target.incidence.edgesAtAtom atom ∧ (edge ≠ edge') ∧
                    ‖(value.1 edge).1 - (value.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)) ∨
                  ∃ earlier : TerminalComponent tree,
                    terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
                    ∃ earlierEdge : (terminalData tree earlier).incidence.Edge,
                    ∀ state, q state ≠ 0 →
                    let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                    let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
                    ∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                      (edge ≠ target.incidence.portEdge port) ∧
                      ‖(value.1 edge).1 - (prior.1 earlierEdge).1‖ ≤ epsilon ^ (1 - upsilon)) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := max (((d : ℝ) + 1) * Cv + 1)
                  (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                    (((d : ℝ) + 1) * max 0 Cv +
                      if target.incidence.portSide port = .top then 3 else 2))
                let bound := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    clock_terminal_C tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, clock, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, clock, ?_⟩
  intro tau small upsilon hu Cx Cv centers q measurableQ bounded support cases fixed inputs localQ native P bound
  obtain ⟨test, measurableTest, testBound, testSupport, transport, readback⟩ :=
    exists_supported_terminal_test tree d fixed inputs terminal tau centers
      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) q measurableQ bounded support
  have nearCenter : ∃ center : Position d,
      ∀ state, test state ≠ 0 →
        (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          (edge ≠ target.incidence.portEdge port) ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
        (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          edge' ∈ target.incidence.edgesAtAtom atom ∧ (edge ≠ edge') ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)) := by
    rcases cases with internal | ⟨earlier, before, earlierEdge, external⟩
    · refine ⟨0, ?_⟩
      intro state nonzero
      apply Or.inr
      have transferred := internal _ (transport state nonzero).1
      dsimp only at transferred
      rwa [(transport state nonzero).2] at transferred
    · refine ⟨(definition73GlueFixedPhase d (terminalData tree earlier).incidence
        (terminalFixedParameters tree d fixed inputs earlier) (inputs earlier).1 earlierEdge).1, ?_⟩
      intro state nonzero
      apply Or.inl
      have transferred := external _ (transport state nonzero).1
      dsimp only at transferred
      rw [(transport state nonzero).2,
        earlier_terminal_readback tree d fixed inputs terminal earlier before state] at transferred
      exact transferred
  obtain ⟨center, nearCenter⟩ := nearCenter
  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - (0 : ℝ)| ≤ epsilon ^ upsilon ∨
                      state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ target.incidence.portEdge port ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
  have selected_eq : event.indicator test = test := by
    funext state
    by_cases nonzero : test state ≠ 0
    · apply Set.indicator_of_mem
      exact Or.inr (Or.inr (nearCenter state nonzero))
    · simp only [not_not] at nonzero
      simp only [Set.indicator_apply, nonzero, ite_self]
  have result := gain tau small upsilon hu 0 center Cx Cv centers test measurableTest
    1 (by norm_num) (fun state => (testBound state).2) testSupport
    (terminalFixedParameters tree d fixed inputs terminal)
  change Integrable (event.indicator test) native ∧
    |definition73AssociatedEpsilonFactor d target.incidence epsilon *
      ∫ state, event.indicator test state ∂native| ≤ bound * 1 at result
  rw [selected_eq, mul_one] at result
  have same : test =ᵐ[native] localQ := by
    filter_upwards [sourceReadback (terminalFixedParameters tree d fixed inputs terminal)] with state hstate
    exact readback state hstate
  have integrable : Integrable localQ native := result.1.congr same
  have signed : |definition73AssociatedEpsilonFactor d target.incidence epsilon *
      ∫ state, localQ state ∂native| ≤ bound := by
    rw [integral_congr_ae same] at result
    exact result.2
  refine ⟨integrable, signed, ?_⟩
  have nonnegative (state) : 0 ≤ localQ state := (bounded _).1
  have integralAbs : (∫ state, |localQ state| ∂native) = ∫ state, localQ state ∂native := by
    apply integral_congr_ae
    exact ae_of_all _ fun state => abs_of_nonneg (nonnegative state)
  have conversion := ofReal_integral_eq_lintegral_ofReal integrable.abs (ae_of_all _ fun _ => abs_nonneg _)
  rw [integralAbs] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon := by
    unfold definition73AssociatedEpsilonFactor
    positivity
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans signed)

private theorem clock_port_C
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : (terminalData tree terminal).incidence.IsCMolecule) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
                (∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                ((∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  ∃ p r : target.incidence.Port, target.incidence.portAtom p = atom ∧
                    target.incidence.portAtom r = atom ∧ p ≠ r ∧
                    ‖(value.1 (target.incidence.portEdge p)).1 -
                      (value.1 (target.incidence.portEdge r)).1‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)) ∨
                  ∃ earlier : TerminalComponent tree,
                    terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
                    ∃ earlierPort : (terminalData tree earlier).incidence.Port,
                    ∀ state, q state ≠ 0 →
                    let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                    let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
                    ∃ p : target.incidence.Port, target.incidence.portAtom p = atom ∧
                      p ≠ port ∧
                      ‖(value.1 (target.incidence.portEdge p)).1 -
                        (prior.1 ((terminalData tree earlier).incidence.portEdge earlierPort)).1‖ ≤
                          epsilon ^ (1 - initialLinkUpsilon d)) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := max (((d : ℝ) + 1) * Cv + 1)
                  (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                    (((d : ℝ) + 1) * max 0 Cv +
                      if target.incidence.portSide port = .top then 3 else 2))
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    clock_position_C tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, clock, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, clock, ?_⟩
  intro tau small Cx Cv centers q measurableQ bounded support cases fixed inputs
  have range := OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)
  have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have exponent : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 2 :=
    ⟨range.1, range.2.trans_le (one_div_le_one_div_of_le (by norm_num) (by nlinarith))⟩
  let targetWf := terminalWellFormed tree terminal
  have incident (p : target.incidence.Port) (atAtom : target.incidence.portAtom p = atom) :
      target.incidence.portEdge p ∈ target.incidence.edgesAtAtom atom :=
    (target.incidence.mem_edgesAtAtom _ _).mpr ⟨p, atAtom, rfl⟩
  apply gain tau small (initialLinkUpsilon d) exponent Cx Cv centers q measurableQ bounded support ?_ fixed inputs
  rcases cases with internal | ⟨earlier, before, earlierPort, external⟩
  · apply Or.inl
    intro state nonzero
    obtain ⟨p, r, ownerP, ownerR, different, near⟩ := internal state nonzero
    have legal : target.incidence.portEdge p ≠ target.incidence.portEdge r := by
      intro same
      exact different (target.incidence.portEdge_injOn_portsAtAtom targetWf.linePathWellFormed
        targetWf.parentAcyclic atom ((target.incidence.mem_portsAtAtom _ _).mpr ownerP)
          ((target.incidence.mem_portsAtAtom _ _).mpr ownerR) same)
    exact ⟨_, _, incident p ownerP, incident r ownerR, legal, near⟩
  · refine Or.inr ⟨earlier, before, (terminalData tree earlier).incidence.portEdge earlierPort, ?_⟩
    intro state nonzero
    obtain ⟨p, ownerP, different, near⟩ := external state nonzero
    have legal : target.incidence.portEdge p ≠ target.incidence.portEdge port := by
      intro same
      exact different (target.incidence.portEdge_injOn_portsAtAtom targetWf.linePathWellFormed
        targetWf.parentAcyclic atom ((target.incidence.mem_portsAtAtom _ _).mpr ownerP)
          ((target.incidence.mem_portsAtAtom _ _).mpr owner) same)
    exact ⟨_, incident p ownerP, legal, near⟩

private theorem clock_causal_C
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : (terminalData tree terminal).incidence.IsCMolecule) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (selected : target.incidence.Port), target.incidence.portAtom selected = atom →
              ∀ location : NearLocation tree terminal,
                (match location with
                | .inl other => target.incidence.portAtom other = atom ∧ selected ≠ other
                | .inr _ => selected ≠ port) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
                  (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
                  selected location (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := max (((d : ℝ) + 1) * Cv + 1)
                  (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                    (((d : ℝ) + 1) * max 0 Cv +
                      if target.incidence.portSide port = .top then 3 else 2))
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    clock_port_C tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, clock, gain⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, clock, ?_⟩
  intro tau small Cx Cv centers selected selectedOwner location admissible fixed inputs
  let q := envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
    (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
  have support := envelope_support tree d terminal tau centers (|Real.log epsilon| ^ Cx)
    (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
  apply gain tau small Cx Cv centers q
    (measurable_envelope tree d terminal tau centers _ _ _ selected location)
    (envelope_nonnegative_le_one tree d terminal tau centers _ _ _ selected location)
    (fun state nonzero => (support state nonzero).1) ?_ fixed inputs
  cases location with
  | inl other =>
      apply Or.inl
      intro state nonzero
      exact ⟨selected, other, selectedOwner, admissible.1, admissible.2, (support state nonzero).2⟩
  | inr previous =>
      refine Or.inr ⟨previous.1.val, previous.1.property, previous.2, ?_⟩
      intro state nonzero
      exact ⟨selected, selectedOwner, admissible, (support state nonzero).2⟩

private theorem clock_terminal_O
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
      (∀ a : (terminalData tree terminal).incidence.Atom,
        (terminalData tree terminal).incidence.atomKind a = .O) →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                    ∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                  let legalPair := fun edge edge' : target.incidence.Edge =>
                    edge ≠ edge' ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}
                  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                        edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
                  let selected := event.indicator Q
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  ∀ fixed, Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape kind
      exact section14_actual_O_three_clock_and_event_gain data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization
        shape kind
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape kind
      cases terminal with
      | inl terminal => exact ihFree terminal shape kind
      | inr terminal => exact ihFixed terminal shape kind

private theorem clock_position_O
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : ∀ a : (terminalData tree terminal).incidence.Atom,
      (terminalData tree terminal).incidence.atomKind a = .O) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
                (∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                ((∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  ∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge' ∈ target.incidence.edgesAtAtom atom ∧ (edge ≠ edge' ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}) ∧
                    ‖(value.1 edge).1 - (value.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)) ∨
                  ∃ earlier : TerminalComponent tree,
                    terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
                    ∃ earlierEdge : (terminalData tree earlier).incidence.Edge,
                    ∀ state, q state ≠ 0 →
                    let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                    let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
                    ∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                      (edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                    edge ≠ (presentations atom).bottomEdgeAtSlot 0) ∧
                      ‖(value.1 edge).1 - (prior.1 earlierEdge).1‖ ≤ epsilon ^ (1 - upsilon)) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := max (((d : ℝ) + 1) * Cv + 1)
                  (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                let bound := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    clock_terminal_O tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, clock, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, clock, ?_⟩
  intro tau small upsilon hu Cx Cv centers q measurableQ bounded support cases fixed inputs localQ native P bound
  obtain ⟨test, measurableTest, testBound, testSupport, transport, readback⟩ :=
    exists_supported_terminal_test tree d fixed inputs terminal tau centers
      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) q measurableQ bounded support
  have nearCenter : ∃ center : Position d,
      ∀ state, test state ≠ 0 →
        (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          (edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                    edge ≠ (presentations atom).bottomEdgeAtSlot 0) ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
        (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          edge' ∈ target.incidence.edgesAtAtom atom ∧ (edge ≠ edge' ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}) ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)) := by
    rcases cases with internal | ⟨earlier, before, earlierEdge, external⟩
    · refine ⟨0, ?_⟩
      intro state nonzero
      apply Or.inr
      have transferred := internal _ (transport state nonzero).1
      dsimp only at transferred
      rwa [(transport state nonzero).2] at transferred
    · refine ⟨(definition73GlueFixedPhase d (terminalData tree earlier).incidence
        (terminalFixedParameters tree d fixed inputs earlier) (inputs earlier).1 earlierEdge).1, ?_⟩
      intro state nonzero
      apply Or.inl
      have transferred := external _ (transport state nonzero).1
      dsimp only at transferred
      rw [(transport state nonzero).2,
        earlier_terminal_readback tree d fixed inputs terminal earlier before state] at transferred
      exact transferred
  obtain ⟨center, nearCenter⟩ := nearCenter
  let legalPair := fun edge edge' : target.incidence.Edge =>
    edge ≠ edge' ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}
  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - (0 : ℝ)| ≤ epsilon ^ upsilon ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                        edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
  have selected_eq : event.indicator test = test := by
    funext state
    by_cases nonzero : test state ≠ 0
    · apply Set.indicator_of_mem
      exact Or.inr (Or.inr (by simpa only [legalPair, and_assoc] using nearCenter state nonzero))
    · simp only [not_not] at nonzero
      simp only [Set.indicator_apply, nonzero, ite_self]
  have result := gain tau small upsilon hu 0 center Cx Cv centers test measurableTest
    1 (by norm_num) (fun state => (testBound state).2) testSupport
    (terminalFixedParameters tree d fixed inputs terminal)
  change Integrable (event.indicator test) native ∧
    |definition73AssociatedEpsilonFactor d target.incidence epsilon *
      ∫ state, event.indicator test state ∂native| ≤ bound * 1 at result
  rw [selected_eq, mul_one] at result
  have same : test =ᵐ[native] localQ := by
    filter_upwards [sourceReadback (terminalFixedParameters tree d fixed inputs terminal)] with state hstate
    exact readback state hstate
  have integrable : Integrable localQ native := result.1.congr same
  have signed : |definition73AssociatedEpsilonFactor d target.incidence epsilon *
      ∫ state, localQ state ∂native| ≤ bound := by
    rw [integral_congr_ae same] at result
    exact result.2
  refine ⟨integrable, signed, ?_⟩
  have nonnegative (state) : 0 ≤ localQ state := (bounded _).1
  have integralAbs : (∫ state, |localQ state| ∂native) = ∫ state, localQ state ∂native := by
    apply integral_congr_ae
    exact ae_of_all _ fun state => abs_of_nonneg (nonnegative state)
  have conversion := ofReal_integral_eq_lintegral_ofReal integrable.abs (ae_of_all _ fun _ => abs_nonneg _)
  rw [integralAbs] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon := by
    unfold definition73AssociatedEpsilonFactor
    positivity
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans signed)

private theorem clock_port_O
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : ∀ a : (terminalData tree terminal).incidence.Atom,
      (terminalData tree terminal).incidence.atomKind a = .O) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
                (∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                ((∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  ∃ p r : target.incidence.Port, target.incidence.portAtom p = atom ∧
                    target.incidence.portAtom r = atom ∧ p ≠ r ∧ ¬ target.incidence.SerialPortsAt p r ∧
                    ‖(value.1 (target.incidence.portEdge p)).1 -
                      (value.1 (target.incidence.portEdge r)).1‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)) ∨
                  ∃ earlier : TerminalComponent tree,
                    terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
                    ∃ earlierPort : (terminalData tree earlier).incidence.Port,
                    ∀ state, q state ≠ 0 →
                    let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                    let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                      (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
                    ∃ p : target.incidence.Port, target.incidence.portAtom p = atom ∧
                      p ≠ port ∧ ¬ target.incidence.SerialPortsAt p port ∧
                      ‖(value.1 (target.incidence.portEdge p)).1 -
                        (prior.1 ((terminalData tree earlier).incidence.portEdge earlierPort)).1‖ ≤
                          epsilon ^ (1 - initialLinkUpsilon d)) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := max (((d : ℝ) + 1) * Cv + 1)
                  (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    clock_position_O tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, clock, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, clock, ?_⟩
  intro tau small Cx Cv centers q measurableQ bounded support cases fixed inputs
  have range := OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)
  have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have exponent : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 2 :=
    ⟨range.1, range.2.trans_le (one_div_le_one_div_of_le (by norm_num) (by nlinarith))⟩
  let targetWf := terminalWellFormed tree terminal
  have incident (p : target.incidence.Port) (atAtom : target.incidence.portAtom p = atom) :
      target.incidence.portEdge p ∈ target.incidence.edgesAtAtom atom :=
    (target.incidence.mem_edgesAtAtom _ _).mpr ⟨p, atAtom, rfl⟩
  apply gain tau small (initialLinkUpsilon d) exponent Cx Cv centers q measurableQ bounded support ?_ fixed inputs
  rcases cases with internal | ⟨earlier, before, earlierPort, external⟩
  · apply Or.inl
    intro state nonzero
    obtain ⟨p, r, ownerP, ownerR, different, nonserial, near⟩ := internal state nonzero
    have legal := section14_three_internal_edge_exclusions target.incidence
      targetWf.linePathWellFormed targetWf.parentAcyclic atom (presentations atom)
        p r ownerP ownerR different nonserial
    exact ⟨_, _, incident p ownerP, incident r ownerR, legal, near⟩
  · refine Or.inr ⟨earlier, before, (terminalData tree earlier).incidence.portEdge earlierPort, ?_⟩
    intro state nonzero
    obtain ⟨p, ownerP, different, nonserial, near⟩ := external state nonzero
    have anchored : (presentations atom).topPortAtSlot 0 = port ∨
        (presentations atom).bottomPortAtSlot 0 = port :=
      orientation.elim (fun top => Or.inl top.2.1) (fun bottom => Or.inr bottom.2.1)
    have legal := section14_three_external_edge_exclusions target.incidence
      targetWf.linePathWellFormed targetWf.parentAcyclic atom (presentations atom)
        port p ownerP anchored different nonserial
    exact ⟨_, incident p ownerP, legal, near⟩

private theorem clock_causal_O
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : ∀ a : (terminalData tree terminal).incidence.Atom,
      (terminalData tree terminal).incidence.atomKind a = .O) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (selected : target.incidence.Port), target.incidence.portAtom selected = atom →
              ∀ location : NearLocation tree terminal,
                (match location with
                | .inl other => target.incidence.portAtom other = atom ∧ selected ≠ other ∧ ¬ target.incidence.SerialPortsAt selected other
                | .inr _ => selected ≠ port ∧ ¬ target.incidence.SerialPortsAt selected port) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
                  (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
                  selected location (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := max (((d : ℝ) + 1) * Cv + 1)
                  (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
    clock_port_O tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, clock, gain⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, clock, ?_⟩
  intro tau small Cx Cv centers selected selectedOwner location admissible fixed inputs
  let q := envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
    (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
  have support := envelope_support tree d terminal tau centers (|Real.log epsilon| ^ Cx)
    (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
  apply gain tau small Cx Cv centers q
    (measurable_envelope tree d terminal tau centers _ _ _ selected location)
    (envelope_nonnegative_le_one tree d terminal tau centers _ _ _ selected location)
    (fun state nonzero => (support state nonzero).1) ?_ fixed inputs
  cases location with
  | inl other =>
      apply Or.inl
      intro state nonzero
      exact ⟨selected, other, selectedOwner, admissible.1, admissible.2.1, admissible.2.2, (support state nonzero).2⟩
  | inr previous =>
      refine Or.inr ⟨previous.1.val, previous.1.property, previous.2, ?_⟩
      intro state nonzero
      exact ⟨selected, selectedOwner, admissible.1, admissible.2, (support state nonzero).2⟩

private theorem clock_near_exponent_le (d : ℕ) (dimension : 2 ≤ d) (Cv : ℝ)
    (kind : AtomKind) (side : Side) :
    (if kind = .C then
      max (((d : ℝ) + 1) * Cv + 1)
        (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
          (((d : ℝ) + 1) * max 0 Cv + if side = .top then 3 else 2))
      else max (((d : ℝ) + 1) * Cv + 1) (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))) + 1 ≤
        ((d : ℝ) + 1) * max 0 Cv + 4 := by
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast dimension
  have hCv : Cv ≤ max 0 Cv := le_max_right _ _
  have nonnegative : 0 ≤ max 0 Cv := le_max_left _ _
  have multiplied := mul_le_mul_of_nonneg_left hCv (by linarith : 0 ≤ (d : ℝ))
  have multiplied' := mul_le_mul_of_nonneg_left hCv (by linarith : 0 ≤ (d : ℝ) + 1)
  have two := mul_le_mul_of_nonneg_right hd nonnegative
  have boundOne : 1 ≤ ((d : ℝ) + 1) * max 0 Cv + 2 := by nlinarith
  have boundD : (d : ℝ) * Cv + 1 ≤ ((d : ℝ) + 1) * max 0 Cv + 2 := by nlinarith
  have boundTwo : 2 * Cv + 1 ≤ ((d : ℝ) + 1) * max 0 Cv + 2 := by nlinarith
  have inner : max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1 ≤
      ((d : ℝ) + 1) * max 0 Cv + 3 := by
    have bound := max_le boundOne (max_le boundD boundTwo)
    linarith
  have first : ((d : ℝ) + 1) * Cv + 1 ≤ ((d : ℝ) + 1) * max 0 Cv + 3 := by nlinarith
  have sideBound : ((d : ℝ) + 1) * max 0 Cv + (if side = .top then 3 else 2) ≤
      ((d : ℝ) + 1) * max 0 Cv + 3 := by split_ifs <;> linarith
  by_cases kindC : kind = .C
  · simp only [ite_eq_left kindC]
    have bound := max_le first (max_le inner sideBound)
    linarith
  · simp only [ite_eq_right kindC]
    have bound := max_le first (max_le (by nlinarith : (1 : ℝ) ≤ ((d : ℝ) + 1) * max 0 Cv + 3)
        (by linarith : ((d : ℝ) + 1) * max 0 Cv + 2 ≤ ((d : ℝ) + 1) * max 0 Cv + 3))
    linarith

/-- One actual C/O source supplies both original-clock and causal near bounds. -/
theorem exists_three_supported_clock_and_causal_near_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : Section14SelectedNativeIntegration.Inputs tree d),
                let localQ := fun state =>
                  G ((originalRead tree d terminal
                    (reassemble tree d fixed inputs terminal state)).2 atom) *
                    ENNReal.ofReal |Section14SupportedCausalNormal.envelope tree d terminal
                      presentations tau epsilon beta (reassemble tree d fixed inputs terminal state)|
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, localQ state
                    ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-1) →
              epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
                (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (selected : target.incidence.Port), target.incidence.portAtom selected = atom →
              ∀ location : NearLocation tree terminal,
                (match location with
                | .inl other => target.incidence.portAtom other = atom ∧ selected ≠ other ∧
                    (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt selected other)
                | .inr _ => selected ≠ port ∧
                    (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt selected port)) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
                  (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
                  selected location (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let bound := epsilon ^ initialLinkUpsilon d *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target schedule
  have shapeCopy := shape
  obtain ⟨sole, whole, _degree⟩ := shapeCopy
  have only (a : target.incidence.Atom) : a = sole :=
    Finset.mem_singleton.mp (whole ▸ Finset.mem_univ a)
  cases soleKind : target.incidence.atomKind sole with
  | C =>
      have kind (a : target.incidence.Atom) : target.incidence.atomKind a = .C := by rw [only a, soleKind]
      obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
        clock_causal_C tree terminal shape kind
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
      intro d dimension epsilon positive
      obtain ⟨source, sfinite, joint, readback, clock, gain⟩ := factory d dimension epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_, ?_⟩
      · intro tau beta G measurableG fixed inputs localQ
        have result := clock tau beta G measurableG
          (terminalFixedParameters tree d fixed inputs terminal)
        have agreement : localQ =ᵐ[
            source (terminalFixedParameters tree d fixed inputs terminal)]
            (fun state => G (state.2 atom) * ENNReal.ofReal
              |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                (beta / 8) state|) := by
          filter_upwards [readback (terminalFixedParameters tree d fixed inputs terminal)]
            with state boundary
          dsimp only [localQ, Section14SupportedCausalNormal.envelope, originalRead]
          rw [Section14TerminalTest.readback tree d fixed inputs terminal state boundary]
        rw [lintegral_congr_ae agreement]
        exact result
      · intro tau smallLog small Cx Cv centers selected selectedOwner location admissible fixed inputs
        have smallNative : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) :=
          small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
        have logBound : 1 ≤ |Real.log epsilon| := by
          have logLe := Real.log_le_log positive smallLog
          rw [Real.log_exp] at logLe
          exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
        have exponentBound := clock_near_exponent_le d dimension Cv .C (target.incidence.portSide port)
        simp only [↓reduceIte] at exponentBound
        have enlarged := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le logBound exponentBound)
          (Real.rpow_nonneg positive.le (initialLinkUpsilon d))
        have result := gain tau smallNative Cx Cv centers selected selectedOwner location
          (by cases location with
              | inl other => exact ⟨admissible.1, admissible.2.1⟩
              | inr previous => exact admissible.1) fixed inputs
        exact ⟨result.1, result.2.1.trans enlarged,
          result.2.2.trans (ENNReal.ofReal_le_ofReal enlarged)⟩
  | O =>
      have kind (a : target.incidence.Atom) : target.incidence.atomKind a = .O := by rw [only a, soleKind]
      obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
        clock_causal_O tree terminal shape kind
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
      intro d dimension epsilon positive
      obtain ⟨source, sfinite, joint, readback, clock, gain⟩ := factory d dimension epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_, ?_⟩
      · intro tau beta G measurableG fixed inputs localQ
        have result := clock tau beta G measurableG
          (terminalFixedParameters tree d fixed inputs terminal)
        have agreement : localQ =ᵐ[
            source (terminalFixedParameters tree d fixed inputs terminal)]
            (fun state => G (state.2 atom) * ENNReal.ofReal
              |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                (beta / 8) state|) := by
          filter_upwards [readback (terminalFixedParameters tree d fixed inputs terminal)]
            with state boundary
          dsimp only [localQ, Section14SupportedCausalNormal.envelope, originalRead]
          rw [Section14TerminalTest.readback tree d fixed inputs terminal state boundary]
        rw [lintegral_congr_ae agreement]
        exact result
      · intro tau smallLog small Cx Cv centers selected selectedOwner location admissible fixed inputs
        have smallNative : epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) :=
          small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
        have logBound : 1 ≤ |Real.log epsilon| := by
          have logLe := Real.log_le_log positive smallLog
          rw [Real.log_exp] at logLe
          exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
        have exponentBound := clock_near_exponent_le d dimension Cv .O (target.incidence.portSide port)
        simp only [reduceCtorEq, ↓reduceIte] at exponentBound
        have enlarged := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le logBound exponentBound)
          (Real.rpow_nonneg positive.le (initialLinkUpsilon d))
        have result := gain tau smallNative Cx Cv centers selected selectedOwner location
          (by cases location with
              | inl other => exact ⟨admissible.1, admissible.2.1, admissible.2.2 (kind atom)⟩
              | inr previous => exact ⟨admissible.1, admissible.2 (kind atom)⟩) fixed inputs
        exact ⟨result.1, result.2.1.trans enlarged,
          result.2.2.trans (ENNReal.ofReal_le_ofReal enlarged)⟩

end
end Boltzmann.Molecule.Section14TerminalTest
