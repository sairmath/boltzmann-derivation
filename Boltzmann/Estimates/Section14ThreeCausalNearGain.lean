module

public import Boltzmann.Estimates.Section14CThreeCausalNearGain
public import Boltzmann.Estimates.Section14OThreeCausalNearGain

/-!
# The common C/O gain for one actual causal Three envelope

The actual one-atom shape decides C or O internally. The existing native
factory is reused; its source is selected before the analytical envelope.
Both literal admissibility alternatives and the O nonserial exclusions
remain. Consumer: the actual recorded near-reference envelope in (14.28).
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

private theorem near_exponent_le (d : ℕ) (dimension : 2 ≤ d) (Cv : ℝ)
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

/-- Actual C/O Three envelope gain with the same common paper bound. -/
theorem exists_three_causal_near_gain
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
        exists_C_three_causal_near_gain tree terminal shape kind
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
      intro d dimension epsilon positive
      obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d dimension epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_⟩
      intro tau smallLog small Cx Cv centers selected selectedOwner location admissible fixed inputs
      have smallNative : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) :=
        small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
      have logBound : 1 ≤ |Real.log epsilon| := by
        have logLe := Real.log_le_log positive smallLog
        rw [Real.log_exp] at logLe
        exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
      have exponentBound := near_exponent_le d dimension Cv .C (target.incidence.portSide port)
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
        exists_O_three_causal_near_gain tree terminal shape kind
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      refine ⟨one, port, presentations, owner, uniqueFixed, orientation, bottom, top, ?_⟩
      intro d dimension epsilon positive
      obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d dimension epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_⟩
      intro tau smallLog small Cx Cv centers selected selectedOwner location admissible fixed inputs
      have smallNative : epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) :=
        small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
      have logBound : 1 ≤ |Real.log epsilon| := by
        have logLe := Real.log_le_log positive smallLog
        rw [Real.log_exp] at logLe
        exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
      have exponentBound := near_exponent_le d dimension Cv .O (target.incidence.portSide port)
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
