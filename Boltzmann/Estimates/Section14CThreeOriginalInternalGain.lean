module

public import Boltzmann.Molecule.Section14OriginalNearPorts
public import Boltzmann.Estimates.Section14CThreePortPositionGain

/-!
# The original internal near-position case gives the actual C Three gain

The SAME original input support supplies its two distinct incident ports
and the paper's near-position condition. Actual port lifting and regular
contact readback construct the native witnesses. The native factory is
chosen before the original observable and retains its exact joint law,
fixed readback and every-causal-boundary integral estimates.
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

/-- Original contact-supported internal position witnesses imply the
same original input's native Three gain with the paper's exact exponent. -/
theorem exists_C_three_original_internal_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (kind : (terminalData tree terminal).incidence.IsCMolecule)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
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
                (∀ state, q state ≠ 0 → ∀ atom,
                  state ∈ (original atom).definition73RegularContactStateSet epsilon) →
                (∃ p r : data.incidence.Port,
                  data.incidence.portAtom p = terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∧
                  data.incidence.portAtom r = terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∧
                  p ≠ r ∧
                  (GoodnessContext.mk epsilon (Function.support q) data.links data.layers).PositionsNear
                    (data.incidence.portEdge p) (data.incidence.portEdge r)) →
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
    exists_C_three_port_position_gain tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, ?_⟩
  intro tau small Cx Cv centers q measurableQ bounded support contacts near fixed inputs
  obtain ⟨p, r, ownerP, ownerR, different, near⟩ := near
  have nonserial : data.incidence.atomKind (data.incidence.portAtom p) = .O →
      ¬ data.incidence.SerialPortsAt p r := by
    intro isO
    rw [ownerP, terminalAtomSigmaEquiv_kind, kind atom] at isO
    cases isO
  obtain ⟨u, v, ownerU, ownerV, differentNative, nonserialNative, _, _, position⟩ :=
    terminal_internal_near_ports tree terminal atom p r ownerP ownerR different nonserial
  have position := position d epsilon original (Function.support q) contacts near
  apply gain tau small Cx Cv centers q measurableQ bounded support (Or.inl ?_) fixed inputs
  intro state nonzero
  exact ⟨u, v, ownerU, ownerV, differentNative, position state nonzero⟩

end
end Boltzmann.Molecule.Section14TerminalTest
