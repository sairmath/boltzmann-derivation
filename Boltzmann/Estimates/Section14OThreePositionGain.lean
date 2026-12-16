module

public import Boltzmann.Molecule.Section14EarlierTerminalReadback
public import Boltzmann.Estimates.Section14OThreeTerminalReadback

/-!
# The original Section 14 input receives the O Three position gain

Only the paper's internal-near or strictly-earlier-position alternatives
are used. Earlier states are constant along the actual current fiber.
The same native factory is chosen before the observable and other inputs;
its fixed readback transfers the local estimate to the original input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality
open scoped ENNReal
noncomputable section

/-- Near-position cases of the actual original input have the paper's
native epsilon gain, at every inherited causal fixed tuple. -/
theorem exists_O_three_position_gain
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
    section14_actual_O_three_terminal_gain_with_readback tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, ?_⟩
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

end
end Boltzmann.Molecule.Section14TerminalTest
