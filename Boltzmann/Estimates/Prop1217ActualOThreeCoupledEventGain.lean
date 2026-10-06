module

public import Boltzmann.Estimates.Prop1217ActualNativeRestRealTest
public import Boltzmann.Estimates.Prop1217ActualOThreeMeasurableGain

/-!
# Genuine O Three legal-event gain for complete coupled original/native tests

The actual complete terminal supplies its native O event kernel and fixed
port geometry. Both forbidden serial pairs and both forbidden external
edges are retained in its four-event gain. The proved original singleton joint source inserts that
SAME kernel after its genuine ALL-fixed disintegration; construction-choice
invariance reconciles native and inherited presentations. The actual rest
preserves amplitude and native support of the complete real joint test.

Thus both fixed-side O event estimates act on the actual correlated
original rest at every native fixed input. The witness time and center
are external parameters of this estimate, not yet produced from physical
strict-earlier terminal data. No canonical fixed-tail or global closure
is inferred, and every other original component remains in the rest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualCutTreeRegularContact BackwardPrefixSuccessor
open FixedTopLiveLineSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_gain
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
      exact q1217_actual_O_three_measurable_event_gain data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization
        shape kind
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape kind
      cases terminal with
      | inl terminal => exact ihFree terminal shape kind
      | inr terminal => exact ihFixed terminal shape kind

/-- The actual O Three kernel retains the complete original joint law
and its four-event estimate after the genuine original rest. Geometry is
chosen before analytic inputs, and the source before all tests. -/
theorem q1217_actual_O_three_coupled_event_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (originalSchedule : data.incidence.Definition73AtomLinearization)
    (originalP : data.incidence.Definition73AtomBranchPresentationFamily) :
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
            (let index := originalSchedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
             let owners := actualBottomOwnerPair originalSchedule originalP index
             ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
                 Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
               Measurable Q →
               (∫⁻ state, Q (state, terminalState tree d
                   (definition73RestrictFixedPhase d data.incidence state.1)
                   (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal)
                 ∂originalSchedule.definition73ScheduledRegularJointMeasure originalP epsilon) =
                 ∫⁻ spectators : Spectators d owners.2 owners.1,
                   ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                     ∫⁻ native, ∫⁻ state, Q (state, native)
                       ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP
                         (terminalPresentations tree originalP terminal) epsilon (spectators, native)
                       ∂source fixed) ∧
            let index := originalSchedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
            let owners := actualBottomOwnerPair originalSchedule originalP index
            ∀ (spectators : Spectators d owners.2 owners.1),
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
                    Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ pair, |Q pair| ≤ B) →
                  (∀ pair, Q pair ≠ 0 →
                    pair.2.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                    ∀ edge : target.incidence.Edge,
                      ‖(pair.2.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(pair.2.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                  let test := fun native => ∫ state, Q (state, native)
                    ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP
                      (terminalPresentations tree originalP terminal) epsilon (spectators, native)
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
                  let selected := event.indicator test
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  ∀ fixed, Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
  intro terminal shape kind target schedule
  obtain ⟨one, port, presentations, atAtom, unique, sides, bottom, top, supply⟩ :=
    terminal_gain tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let inherited := terminalPresentations tree originalP terminal
  refine ⟨one, port, presentations, atAtom, unique, sides, bottom, top, ?_⟩
  intro d hd epsilon he
  obtain ⟨source, finite, joint, gain⟩ := supply d hd epsilon he
  refine ⟨source, finite, joint, ?_, ?_⟩
  · intro index owners Q hQ
    have original := q1217_actual_singleton_native_joint_source tree originalSchedule terminal
      one atom originalP (by omega : 0 < d) he hQ
    have same := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      (terminalWellFormed tree terminal).linePathWellFormed inherited presentations epsilon (d := d)
    rw [same] at original
    refine original.trans ?_
    apply lintegral_congr
    intro spectators
    let rest := q1217ActualNativeRestKernel (d := d)
      tree originalSchedule terminal atom originalP inherited epsilon
    letI : IsSFiniteKernel rest := q1217_actual_native_rest_kernel_sfinite
      tree originalSchedule terminal atom originalP inherited epsilon
    let L := rest.comap (fun native => (spectators, native))
      (measurable_const.prodMk measurable_id)
    letI : IsSFiniteKernel L := by dsimp only [L]; infer_instance
    have htest : Measurable (fun pair :
        Definition73AllEdgeRealAssociatedVariables d target.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence => Q (pair.2, pair.1)) :=
      hQ.comp measurable_swap
    have hrest : Measurable (fun native => ∫⁻ state, Q (state, native)
        ∂rest (spectators, native)) := htest.lintegral_kernel_prod_right' (κ := L)
    exact joint (fun pair => ∫⁻ state, Q (state, pair.2) ∂rest (spectators, pair.2))
      (hrest.comp measurable_snd)
  · intro index owners spectators tau small upsilon hupsilon tstar center Cx Cv centers
      Q hQ B hB bounded support
    obtain ⟨measurableTest, testFacts, testSupport⟩ := q1217_actual_native_rest_real_test
      tree originalSchedule terminal atom originalP inherited he hQ hB bounded
    let test := fun native => ∫ state, Q (state, native)
      ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP inherited epsilon
        (spectators, native)
    have htest : Measurable test :=
      measurableTest.comp (measurable_const.prodMk measurable_id)
    have testBound : ∀ native, |test native| ≤ B :=
      fun native => (testFacts (spectators, native)).2.1
    have supported : ∀ native, test native ≠ 0 →
        native.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
          ∀ edge : target.incidence.Edge,
            ‖(native.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
            ‖(native.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
      intro native nonzero
      exact testSupport {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
        ∀ edge : target.incidence.Edge,
          ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv} support (spectators, native) nonzero
    exact gain tau small upsilon hupsilon tstar center Cx Cv centers test htest B hB testBound supported

end

end Boltzmann.HardSphere
