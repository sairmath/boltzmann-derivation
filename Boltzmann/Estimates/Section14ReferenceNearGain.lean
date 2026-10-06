module

public import Boltzmann.Estimates.Section14ReferenceNearTerminal
public import Boltzmann.Estimates.Section14CThreePortPositionGain
public import Boltzmann.Estimates.Section14OThreePortPositionGain
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback

/-!
# The original near reference branch gives the SAME input's actual gain

The recorded reference order chooses the actual Three terminal before q.
Its original atom kind selects the existing C or O native factory. Every
native shape, port exclusion and position/order condition is constructed
from the original tally, contacts and near branch. The exact paper upsilon,
C/O logarithmic powers and small-epsilon thresholds are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition
open Section14TerminalWitnessReadback ActualThreeOriginalAtomReadback
open scoped ENNReal
noncomputable section

/-- The same near reference case constructs the native kernel and the
signed and absolute epsilon gains, for every actual causal boundary. -/
theorem exists_reference_near_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : Section14FreeReference data.incidence (blocks index).steps)
    (notSame : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
      (data.incidence.portEdge second.port))
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    ∃ ref : Section14FreeReference data.incidence (blocks index).steps,
      let terminal := terminalOfOriginalAtom tree ref.creator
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
              epsilon ≤ Real.exp (-(if data.incidence.atomKind ref.creator = .C then
                ActualCompositeWeakEventGain.thresholdCoefficient d tau
              else ActualOCompositeWeakEventGain.thresholdCoefficient d tau)) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
                Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
                (∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                    ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                (∀ state, q state ≠ 0 → ∀ atom,
                  state ∈ (original atom).definition73RegularContactStateSet epsilon) →
                (GoodnessContext.mk epsilon (Function.support q) data.links data.layers).PositionsNear
                  (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) →
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                  (inputs : ∀ part : TerminalComponent tree,
                    Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let P := if data.incidence.atomKind ref.creator = .C then
                  max (((d : ℝ) + 1) * Cv + 1)
                  (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                    (((d : ℝ) + 1) * max 0 Cv +
                      if target.incidence.portSide port = .top then 3 else 2))
                  else max (((d : ℝ) + 1) * Cv + 1) (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (P + 1)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree
  obtain ⟨ref, shape, _nativeRegular, labels, geometry⟩ :=
    section14_reference_near_terminal data wf regular blocks T start record shapes index first second notSame
  refine ⟨ref, ?_⟩
  intro terminal target schedule
  have atomEq (a b : target.incidence.Atom) : a = b := by
    obtain ⟨atom, whole, _⟩ := shape
    exact (Finset.mem_singleton.mp (whole ▸ Finset.mem_univ a)).trans
      (Finset.mem_singleton.mp (whole ▸ Finset.mem_univ b)).symm
  cases originalKind : data.incidence.atomKind ref.creator with
  | C =>
      have nativeKind : ∀ a : target.incidence.Atom, target.incidence.atomKind a = .C := by
        intro a
        exact (terminalAtomSigmaEquiv_kind tree terminal a).symm.trans
          ((congrArg data.incidence.atomKind (labels a)).trans originalKind)
      obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
        exists_C_three_port_position_gain tree terminal shape nativeKind
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      have fixedPort : target.incidence.portForm Finset.univ port = .nonemptyEnd .fixed :=
        (target.incidence.portForm_univ port).trans ((uniqueFixed port).mpr rfl)
      refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
      intro d hd epsilon positive
      obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d hd epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_⟩
      intro tau small Cx Cv centers q measurableQ bounded support contacts near fixed inputs
      have smallNative : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) := by
        simpa only [originalKind, reduceCtorEq, ↓reduceIte] using small
      dsimp only
      simp only [↓reduceIte]
      apply gain tau smallNative Cx Cv centers q measurableQ bounded support ?_ fixed inputs
      rcases geometry d epsilon original (Function.support q) contacts near with
        ⟨p, r, pOwner, rOwner, different, nonserial, positions⟩ |
        ⟨p, pOwner, free, nonserial, earlier, before, earlierPort, positions⟩
      · apply Or.inl
        intro state nonzero
        have atSupport : state ∈ Function.support q := nonzero
        with_reducible exact ⟨p, r, pOwner.trans (atomEq _ atom), rOwner.trans (atomEq _ atom),
          different, positions state atSupport⟩
      · refine Or.inr ⟨earlier, before, earlierPort, ?_⟩
        intro state nonzero
        have atSupport : state ∈ Function.support q := nonzero
        have different : p ≠ port := fun same => free (same.symm ▸ fixedPort)
        with_reducible exact ⟨p, pOwner.trans (atomEq _ atom), different, positions state atSupport⟩
  | O =>
      have nativeKind : ∀ a : target.incidence.Atom, target.incidence.atomKind a = .O := by
        intro a
        exact (terminalAtomSigmaEquiv_kind tree terminal a).symm.trans
          ((congrArg data.incidence.atomKind (labels a)).trans originalKind)
      obtain ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
        exists_O_three_port_position_gain tree terminal shape nativeKind
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      have fixedPort : target.incidence.portForm Finset.univ port = .nonemptyEnd .fixed :=
        (target.incidence.portForm_univ port).trans ((uniqueFixed port).mpr rfl)
      refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
      intro d hd epsilon positive
      obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d hd epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_⟩
      intro tau small Cx Cv centers q measurableQ bounded support contacts near fixed inputs
      have smallNative : epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) := by
        simpa only [originalKind, reduceCtorEq, ↓reduceIte] using small
      dsimp only
      simp only [reduceCtorEq, ↓reduceIte]
      apply gain tau smallNative Cx Cv centers q measurableQ bounded support ?_ fixed inputs
      rcases geometry d epsilon original (Function.support q) contacts near with
        ⟨p, r, pOwner, rOwner, different, nonserial, positions⟩ |
        ⟨p, pOwner, free, nonserial, earlier, before, earlierPort, positions⟩
      · apply Or.inl
        intro state nonzero
        have atSupport : state ∈ Function.support q := nonzero
        with_reducible exact ⟨p, r, pOwner.trans (atomEq _ atom), rOwner.trans (atomEq _ atom),
          different, nonserial (nativeKind _), positions state atSupport⟩
      · refine Or.inr ⟨earlier, before, earlierPort, ?_⟩
        intro state nonzero
        have atSupport : state ∈ Function.support q := nonzero
        have different : p ≠ port := fun same => free (same.symm ▸ fixedPort)
        have avoids : ¬ target.incidence.SerialPortsAt p port := by
          with_reducible exact nonserial port (owner.trans (pOwner.trans (atomEq _ atom)).symm) fixedPort (nativeKind _)
        with_reducible exact ⟨p, pOwner.trans (atomEq _ atom), different, avoids, positions state atSupport⟩

end
end Boltzmann.Molecule.Section14TerminalTest
