module

public import Boltzmann.Estimates.Section14OThreePortPositionGain
public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# Actual O Three gain for the causal near envelope

Apply the existing native factory to the explicit local box/near indicator.
The envelope has no future-terminal dependence and can survive elimination
of later variables, unlike an arbitrary coupled original q. The same actual
kernel is chosen before the event, its ports, analytical box and boundary.
Consumer: reverse integration of Section 14 reserved near events in (14.28).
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

/-- Genuine native gain of the explicit causal envelope, with its original
O exponent and threshold, joint source law and every-boundary readback. -/
theorem exists_O_three_causal_near_gain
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
    exists_O_three_port_position_gain tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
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

end
end Boltzmann.Molecule.Section14TerminalTest
