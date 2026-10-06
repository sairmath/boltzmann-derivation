module

public import Boltzmann.Molecule.Section14ThreePortExclusions
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight
public import Boltzmann.Estimates.Section14CThreePositionGain

/-!
# Actual C Three port witnesses give the paper's epsilon gain

The original-input position witnesses are expressed using incident ports,
as in Section 14's recorded near case. The literal port-to-edge laws supply
the native factory's exact admissibility conditions. The gain uses the
paper's fixed upsilon and the SAME original reassembled observable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality
open scoped ENNReal
noncomputable section

/-- Actual terminal near-port witnesses imply the same-input native
position gain with exactly the paper's initial-link exponent. -/
theorem exists_C_three_port_position_gain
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
    exists_C_three_position_gain tree terminal shape kind
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
  intro d hd epsilon positive
  obtain ⟨source, sfinite, joint, sourceReadback, gain⟩ := factory d hd epsilon positive
  refine ⟨source, sfinite, joint, sourceReadback, ?_⟩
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

end
end Boltzmann.Molecule.Section14TerminalTest
