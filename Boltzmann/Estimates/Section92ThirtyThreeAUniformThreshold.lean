module

public import Boltzmann.Estimates.Section92ThirtyThreeAOriginalObservable

/-!
# A fixed numerical threshold for the original good 33A consumer

All three literal native threshold coefficients are nonnegative-polynomial
functions of the physical clock width. A numerical Delta fixed before
epsilon therefore gives one threshold for every physical tau in (0,Delta].
Apply that threshold to the same original nonnegative Q and native source;
neither the strict clock domain nor the physical reader is changed.
This only supplies the local good 33A threshold, not a full legal-word rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ThirtyThreeAUniformThreshold

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14TerminalTest
open OriginalThirtyThreeCommonThreshold
open scoped ENNReal

noncomputable section

private theorem fixed_log_coefficient_nonnegative : 0 ≤ 1 + 1 / Real.log 2 :=
  add_nonneg zero_le_one (div_nonneg zero_le_one (Real.log_pos (by norm_num)).le)

private theorem coefficientO_mono (d ellHi : ℕ) {tau Delta : ℝ}
    (nonnegative : 0 ≤ tau) (width : tau ≤ Delta) :
    coefficientO d ellHi tau ≤ coefficientO d ellHi Delta := by
  have referenceNonnegative := nonnegative.trans width
  have logCoefficient := fixed_log_coefficient_nonnegative
  dsimp only [coefficientO]
  gcongr

private theorem coefficientC_mono (d ellHi : ℕ) {tau Delta : ℝ}
    (nonnegative : 0 ≤ tau) (width : tau ≤ Delta) :
    coefficientC d ellHi tau ≤ coefficientC d ellHi Delta := by
  have referenceNonnegative := nonnegative.trans width
  have logCoefficient := fixed_log_coefficient_nonnegative
  dsimp only [coefficientC]
  gcongr

private theorem coefficientTwoTopO_mono (d ellHi : ℕ) {tau Delta : ℝ}
    (nonnegative : 0 ≤ tau) (width : tau ≤ Delta) :
    coefficientTwoTopO d ellHi tau ≤ coefficientTwoTopO d ellHi Delta := by
  have referenceNonnegative := nonnegative.trans width
  have logCoefficient := fixed_log_coefficient_nonnegative
  dsimp only [coefficientTwoTopO]
  gcongr

/-- The literal original native threshold at fixed Delta works at every
smaller nonnegative physical width, with no inverse-tau requirement. -/
theorem commonThreshold_reference_le_physical (d ellHi : ℕ) {tau Delta : ℝ}
    (nonnegative : 0 ≤ tau) (width : tau ≤ Delta) :
    commonThreshold d ellHi Delta ≤ commonThreshold d ellHi tau := by
  unfold commonThreshold
  exact Real.exp_le_exp.mpr (neg_le_neg
    (max_le_max (le_refl (1 : ℝ))
      (max_le_max (max_le_max (coefficientO_mono d ellHi nonnegative width)
        (coefficientC_mono d ellHi nonnegative width))
          (coefficientTwoTopO_mono d ellHi nonnegative width))))

/-- The Def9.4 good event consumes the complete original nonnegative Q,
under one fixed numerical Delta threshold for every actual physical tau.
The genuine native source is selected before Delta, tau and Q. -/
theorem exists_good_terminal_thirtyThreeA_fixed_reference_bound
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (schedule : (terminalData tree terminal).incidence.Definition73AtomLinearization) :
    let target := terminalData tree terminal
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
    ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
        (Definition73AllEdgeRealAssociatedVariables d target.incidence),
      IsSFiniteKernel source ∧
      (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
          Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
        Measurable T →
          (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
            ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
      ∀ (Delta tau : PositiveLayerWidth), (tau.1 : ℝ) ≤ (Delta.1 : ℝ) →
        epsilon ≤ commonThreshold d target.layers.bounds.ellHi (Delta.1 : ℝ) →
        ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
          Measurable Q → (∀ state, Q state ≤ 1) →
          (∀ state, Q state ≠ 0 →
            (read state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge, ‖((read state).1 edge).1 - centers edge‖ ≤ radius ∧
                ‖((read state).1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
          (GoodnessContext.mk epsilon (read '' Function.support Q) target.links target.layers).IsGoodThirtyThreeA
            ((CutComponent.remainderOf target.incidence Finset.univ).piece Finset.univ) →
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => Q (reassemble tree d fixed inputs terminal state)
            let native := source (terminalFixedParameters tree d fixed inputs terminal)
            Integrable (fun state => (localQ state).toReal) native ∧
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                (∫⁻ state, localQ state ∂native) ≤
                ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) := by
  intro target read
  obtain ⟨source, finite, joint, _normal, good⟩ :=
    Section92ThirtyThreeAOriginalObservable.exists_terminal_thirtyThreeA_original_classification_bound
      tree terminal shape regular d dimension epsilon positive presentations schedule
  refine ⟨source, finite, joint, ?_⟩
  intro Delta tau width small
  have physicalSmall : epsilon ≤ commonThreshold d target.layers.bounds.ellHi (tau.1 : ℝ) :=
    small.trans (commonThreshold_reference_le_physical d target.layers.bounds.ellHi
      tau.1.2 width)
  exact good tau physicalSmall

end

end Boltzmann.Estimates.Section92ThirtyThreeAUniformThreshold
