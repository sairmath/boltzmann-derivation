module

public import Boltzmann.Estimates.Section14ReferenceNearGain

/-!
# One logarithmic cap for the actual C/O near gain

The SAME actual recorded Three, its native source and its complete q are
retained. Both original C/O bounds fit the common power used for the
selected terminal product before (14.28)/P6.1. The source is still chosen
before q and its actual causal boundary. No integral estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition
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

/-- Actual near gains with one common exponent for C and O; the exact
recorded reference, port geometry, native kernel and same q are preserved. -/
theorem exists_reference_near_common_gain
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
              epsilon ≤ Real.exp (-1) →
              epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
                (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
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
                let bound := epsilon ^ initialLinkUpsilon d *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree
  obtain ⟨ref, one, port, presentations, owner, fixedPort, fixedShape, bottom, top, factory⟩ :=
    exists_reference_near_gain data wf regular blocks T start record shapes index first second notSame original
  refine ⟨ref, one, port, presentations, owner, fixedPort, fixedShape, bottom, top, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, gain⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau smallLog small Cx Cv centers q measurableQ bounded support contacts near fixed inputs
  have originalSmall : epsilon ≤ Real.exp (-(if data.incidence.atomKind ref.creator = .C then
      ActualCompositeWeakEventGain.thresholdCoefficient d tau else
      ActualOCompositeWeakEventGain.thresholdCoefficient d tau)) := by
    apply small.trans
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨finite, signed, absolute⟩ := gain tau originalSmall Cx Cv centers q measurableQ bounded
    support contacts near fixed inputs
  have logBound : 1 ≤ |Real.log epsilon| := by
    have logLe := Real.log_le_log positive smallLog
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
  have power := Real.rpow_le_rpow_of_exponent_le logBound
    (near_exponent_le d dimension Cv (data.incidence.atomKind ref.creator)
      ((terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.portSide port))
  have bound := mul_le_mul_of_nonneg_left power (Real.rpow_nonneg positive.le (initialLinkUpsilon d))
  exact ⟨finite, signed.trans bound, absolute.trans (ENNReal.ofReal_le_ofReal bound)⟩

end
end Boltzmann.Molecule.Section14TerminalTest
