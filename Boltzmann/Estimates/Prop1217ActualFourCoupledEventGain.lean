module

public import Boltzmann.Estimates.Prop1217ActualComponentFourMeasurableGain
public import Boltzmann.Estimates.Prop1217ActualThreeCoupledNormalBound

/-!
# Actual Four three-way gain for complete coupled original/native tests

The actual Four component chooses full native geometry and the genuine
three-way measurable-test gain before analytic inputs. The SAME native
source participates in the exact complete original/native joint law.
The actual rest preserves the joint real test's amplitude and all supplied
native support, including its three-way event. Therefore the original
inverse epsilon power, epsilon gain, legal pair and both O exclusions
remain valid for the complete coupled test after that rest.

Native event witnesses and physical support are still parameters here;
no identification of the correlated complement with the canonical fixed
tail, or completed global estimate, is asserted.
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
      (terminalData tree terminal).incidence.PieceIsFour Finset.univ Finset.univ →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
    ∃ atom : target.incidence.Atom,
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        let edge : Fin 4 → target.incidence.Edge :=
          Fin.append (p atom).bottomEdgeAtSlot (p atom).topEdgeAtSlot
        ∀ (d : ℕ), 2 ≤ d → ∀ (i j : Fin 4), i ≠ j →
          (target.incidence.atomKind atom = .O →
            ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3}) →
          ∀ (tau : PositiveLayerWidth) (epsilon : ℝ), 0 < epsilon →
            (let sigma := (collisionSphereMeasure d Set.univ).toReal
             let c := (Estimates.euclideanBallVolumeConstant d).toReal
             let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
               ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
             let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ)
             let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
             epsilon ≤ Real.exp (-(max 3 (max Kv (max Kp Ke))))) →
            ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d) (xStar : Position d)
                (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                (∀ state, Q state ≠ 0 →
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  (∀ original : target.incidence.Edge,
                    ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
                  (‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon) ∨
                    ‖(state.1 (edge i)).1 - xStar‖ ≤ epsilon ^ (1 - upsilon) ∨
                    ‖(state.1 (edge i)).2 - (state.1 (edge j)).2‖ ≤ epsilon ^ upsilon)) →
                let Pv := max ((d : ℝ) * (Cx + Cv))
                  (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
                let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
                let Pe := (2 * (d : ℝ) + 1) * Cv + 1
                let P := max Pv (max Pp Pe)
                Integrable Q (schedule.definition73ScheduledRegularJointMeasure p epsilon) ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon| ≤
                    (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
                      |Real.log epsilon| ^ (P + 1) := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape
      let schedule := (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization
      obtain ⟨full, one, presentations, gain⟩ :=
        q1217_actual_component_four_measurable_event_gain data wellFormed terminal schedule shape
      exact ⟨full, one, schedule.atomAt (Fin.cast one.symm (0 : Fin 1)), presentations, gain⟩
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape
      cases terminal with
      | inl terminal => exact ihFree terminal shape
      | inr terminal => exact ihFixed terminal shape

private def coupledStatement
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (originalSchedule : data.incidence.Definition73AtomLinearization)
    (originalP : data.incidence.Definition73AtomBranchPresentationFamily)
    (terminal : TerminalComponent tree) : Prop :=
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
    ∃ atom : target.incidence.Atom,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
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
                ∫⁻ native, ∫⁻ state, Q (state, native)
                  ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP
                    (terminalPresentations tree originalP terminal) epsilon
                    (spectators, native)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
          let index := originalSchedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
          let owners := actualBottomOwnerPair originalSchedule originalP index
          let edge : Fin 4 → target.incidence.Edge :=
            Fin.append (presentations atom).bottomEdgeAtSlot (presentations atom).topEdgeAtSlot
          ∀ (spectators : Spectators d owners.2 owners.1), ∀ (i j : Fin 4), i ≠ j →
          (target.incidence.atomKind atom = .O →
            ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3}) →
          ∀ (tau : PositiveLayerWidth),
            (let sigma := (collisionSphereMeasure d Set.univ).toReal
             let c := (Estimates.euclideanBallVolumeConstant d).toReal
             let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
               ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
             let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ)
             let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
             epsilon ≤ Real.exp (-(max 3 (max Kv (max Kp Ke))))) →
            ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d) (xStar : Position d)
                (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
                  Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ pair, |Q pair| ≤ B) →
                (∀ pair, Q pair ≠ 0 →
                  pair.2.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  (∀ original : target.incidence.Edge,
                    ‖(pair.2.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(pair.2.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
                  (‖(pair.2.1 (edge i)).1 - (pair.2.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon) ∨
                    ‖(pair.2.1 (edge i)).1 - xStar‖ ≤ epsilon ^ (1 - upsilon) ∨
                    ‖(pair.2.1 (edge i)).2 - (pair.2.1 (edge j)).2‖ ≤ epsilon ^ upsilon)) →
                let test := fun native => ∫ state, Q (state, native)
                  ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP
                    (terminalPresentations tree originalP terminal) epsilon
                    (spectators, native)
                let Pv := max ((d : ℝ) * (Cx + Cv))
                  (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
                let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
                let Pe := (2 * (d : ℝ) + 1) * Cv + 1
                let P := max Pv (max Pp Pe)
                Integrable test (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ native, test native ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon| ≤
                    (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
                      |Real.log epsilon| ^ (P + 1)

/-- The actual Four source estimates the complete coupled test under
the SAME native three-way event and original phase/time support. -/
theorem q1217_actual_four_coupled_event_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (originalSchedule : data.incidence.Definition73AtomLinearization)
    (originalP : data.incidence.Definition73AtomBranchPresentationFamily)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsFour Finset.univ Finset.univ) :
    coupledStatement tree originalSchedule originalP terminal := by
  unfold coupledStatement
  intro target schedule
  obtain ⟨full, one, atom, presentations, gain⟩ := terminal_gain tree terminal shape
  let inherited := terminalPresentations tree originalP terminal
  refine ⟨full, one, atom, presentations, ?_⟩
  intro d hd epsilon he
  constructor
  · intro index owners Q hQ
    have original := q1217_actual_singleton_native_joint_source tree originalSchedule terminal
      one atom originalP (by omega : 0 < d) he hQ
    have same := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      (terminalWellFormed tree terminal).linePathWellFormed inherited presentations epsilon (d := d)
    rw [same] at original
    exact original
  · dsimp only
    intro spectators i j distinct legal tau small upsilon hupsilon
      Cx Cv centers xStar Q hQ B hB bounded support
    let test := fun native => ∫ state, Q (state, native)
      ∂q1217ActualNativeRestKernel tree originalSchedule terminal atom originalP inherited epsilon
        (spectators, native)
    obtain ⟨measurableTest, testFacts, testSupport⟩ := q1217_actual_native_rest_real_test
      tree originalSchedule terminal atom originalP inherited he hQ hB bounded
    have htest : Measurable test :=
      measurableTest.comp (measurable_const.prodMk measurable_id)
    have testBound : ∀ native, |test native| ≤ B :=
      fun native => (testFacts (spectators, native)).2.1
    apply gain d hd i j distinct legal tau epsilon he small upsilon hupsilon
      Cx Cv centers xStar test htest B hB testBound
    intro state nonzero
    obtain ⟨original, originalNonzero⟩ := testSupport
      {native | ∃ original, Q (original, native) ≠ 0}
      (fun pair nonzero => ⟨pair.1, nonzero⟩) (spectators, state) nonzero
    exact support (original, state) originalNonzero


end

end Boltzmann.HardSphere
