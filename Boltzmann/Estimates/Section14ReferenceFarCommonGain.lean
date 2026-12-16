module

public import Boltzmann.Estimates.Section14ReferenceFarGain

/-!
# The actual 33A far gain in the common nonnegative integral form

The SAME actual pair terminal and native source retain their original
threshold and paper upsilon. Proved signed integrability makes the absolute
lower integral finite before converting its real bound. The common log
power matches the C/O near bounds for the selected terminal product in
(14.28)/P6.1. No infinite mass is hidden by ENNReal.toReal.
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

/-- The actual far source has the same normalized ENNReal gain and common
logarithmic cap as the near sources, at EVERY actual causal boundary. -/
theorem exists_reference_far_common_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : data.incidence.Port)
    (pair : Section14FirstPairWitness data.incidence (blocks index).steps first second)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree pair.firstAtom
    let target := terminalData tree terminal
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
    ∀ (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (schedule : target.incidence.Definition73AtomLinearization),
    ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
        (Definition73AllEdgeRealAssociatedVariables d target.incidence),
      IsSFiniteKernel source ∧
      (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
          Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
        Measurable T →
          (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
            ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
      (∀ fixed, ∀ᵐ state ∂source fixed,
        definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
          ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ Real.exp (-1) →
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d target.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
          (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
          Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
          (∀ state, q state ≠ 0 →
            (read state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge, ‖((read state).1 edge).1 - centers edge‖ ≤ radius ∧
                ‖((read state).1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
          (∀ state, q state ≠ 0 → ∀ atom,
            state ∈ (original atom).definition73RegularContactStateSet epsilon) →
          (∀ state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first) (data.incidence.portEdge second) 1) →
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
  intro tree terminal target read presentations schedule
  obtain ⟨source, sfinite, joint, contact, gain⟩ := exists_reference_far_gain data wf regular blocks
    T start record shapes index first second pair d dimension epsilon positive original presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau smallLog small Cv radius centers q measurableQ bounded support contacts far fixed inputs localQ native bound
  obtain ⟨finite, signed, absolute⟩ := gain tau small Cv radius centers q measurableQ bounded
    support contacts far fixed inputs
  have logBound : 1 ≤ |Real.log epsilon| := by
    have logLe := Real.log_le_log positive smallLog
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
  have power := Real.rpow_le_rpow_of_exponent_le logBound
    (by linarith : ((d : ℝ) + 1) * max 0 Cv + 3 ≤ ((d : ℝ) + 1) * max 0 Cv + 4)
  have boundLe := mul_le_mul_of_nonneg_left power (Real.rpow_nonneg positive.le (initialLinkUpsilon d))
  have absoluteFinite : (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun state => abs_nonneg (localQ state))).mp
      finite.abs.hasFiniteIntegral).ne
  have converted := ENNReal.ofReal_le_ofReal (absolute.trans boundLe)
  rw [ENNReal.ofReal_mul (show 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon from
      (zpow_pos positive _).le), ENNReal.ofReal_toReal absoluteFinite] at converted
  exact ⟨finite, signed.trans boundLe, converted⟩

end
end Boltzmann.Molecule.Section14TerminalTest
