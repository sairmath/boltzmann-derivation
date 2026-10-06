module

public import Boltzmann.Estimates.Section14TerminalThirtyThreeNormalGain
public import Boltzmann.Molecule.Section14GoodPairSeparation
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight

/-!
# Definition 9.4 normal and good 33A on the same nonnegative original Q

Keep the existing genuine joint native kernel, its fixed ports and the
complete original reassembly. Normal and good estimates use that SAME
kernel. Definition 9.4 on the actual terminal image supplies the good
event at the factory's own ports. Native integrability proves finiteness
before a real-valued gain is converted to the nonnegative integral bound
needed inside the complete graph word.

This local classification consumer does not identify a full legal word
with an arbitrary terminal tree, supply its shapes, or transfer a source
AE fact to a fixed root. The physical clock width and native threshold
remain explicit. Its complete Q may contain the original PLUS scalar
and once-only initial gain after the actual unit normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ThirtyThreeAOriginalObservable

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14TerminalTest
open scoped ENNReal

noncomputable section

/-- The actual normal and Def9.4 good 33A branches act on the same complete
nonnegative original observable and the same native source, chosen before
the test and every inherited boundary. -/
theorem exists_terminal_thirtyThreeA_original_classification_bound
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
      (∀ (tau : PositiveLayerWidth) (radius R : ℝ), 0 ≤ R →
        ∀ (centers : target.incidence.Edge → Position d)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
          Measurable Q → (∀ state, Q state ≤ 1) →
          (∀ state, Q state ≠ 0 →
            (read state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge, ‖((read state).1 edge).1 - centers edge‖ ≤ radius ∧
                ‖((read state).1 edge).2‖ ≤ R) →
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => Q (reassemble tree d fixed inputs terminal state)
            let native := source (terminalFixedParameters tree d fixed inputs terminal)
            Integrable (fun state => (localQ state).toReal) native ∧
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                (∫⁻ state, localQ state ∂native) ≤
              ENNReal.ofReal (2 * R) *
                (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
                ENNReal.ofReal (tau.1 : ℝ)) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d target.layers.bounds.ellHi (tau.1 : ℝ) →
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
  obtain ⟨F, G, first, second, different, exhaustive, ownerFirst, ownerSecond,
      fixedFirst, fixedSecond, _differentFixed, _fixedShape, factory⟩ :=
    exists_terminal_thirtyThree_normal_and_gain tree terminal shape regular
  obtain ⟨source, finite, joint, _contact, normal, gain⟩ :=
    factory d dimension epsilon positive presentations schedule
  refine ⟨source, finite, joint, ?_, ?_⟩
  · intro tau radius R nonnegativeR centers Q measurableQ amplitude support fixed inputs localQ native
    let q := fun state => (Q state).toReal
    have bounded (state) : 0 ≤ q state ∧ |q state| ≤ 1 := by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (amplitude state)).trans_eq ENNReal.toReal_one
    have realSupport (state) (nonzero : q state ≠ 0) : Q state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [q, zero, ENNReal.toReal_zero])
    have result := normal tau radius R nonnegativeR centers q
      (ENNReal.measurable_toReal.comp measurableQ) bounded
      (fun state nonzero => support state (realSupport state nonzero)) fixed inputs
    refine ⟨result.1, ?_⟩
    have same : (fun state => ENNReal.ofReal |q (reassemble tree d fixed inputs terminal state)|) =
        localQ := by
      funext state
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (amplitude _))
    simpa only [same] using result.2.1
  · intro tau small Cv radius centers Q measurableQ amplitude support good fixed inputs localQ native
    let q := fun state => (Q state).toReal
    have bounded (state) : 0 ≤ q state ∧ |q state| ≤ 1 := by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (amplitude state)).trans_eq ENNReal.toReal_one
    have realSupport (state) (nonzero : q state ≠ 0) : Q state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [q, zero, ENNReal.toReal_zero])
    let ctx : GoodnessContext d target.incidence :=
      ⟨epsilon, read '' Function.support Q, target.links, target.layers⟩
    let targetWf := terminalWellFormed tree terminal
    have separation := section14_good_pair_separation targetWf.linePathWellFormed targetWf.parentAcyclic
      regular targetWf.atomsHaveTwoTopPorts targetWf.atomsHaveTwoBottomPorts ctx F G different exhaustive
        first second ownerFirst ownerSecond fixedFirst fixedSecond good
    have range := OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)
    have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dimension
    have exponent : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 3 :=
      ⟨range.1, range.2.trans_le (one_div_le_one_div_of_le (by norm_num) (by nlinarith))⟩
    have paperCases : target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
        ∀ state, q state ≠ 0 →
          epsilon ^ (1 - initialLinkUpsilon d) ≤
            max ‖((read state).1 (target.incidence.portEdge first)).1 -
                ((read state).1 (target.incidence.portEdge second)).1‖
              ‖((read state).1 (target.incidence.portEdge first)).2 -
                ((read state).1 (target.incidence.portEdge second)).2‖ ∨
            epsilon ^ initialLinkUpsilon d ≤ |(read state).2 F - (read state).2 G| := by
      apply separation.imp_right
      intro event state nonzero
      have selected := event (read state) ⟨state, realSupport state nonzero, rfl⟩
      simpa only [ctx, nearThreshold, farThreshold, initialLinkFarFactor, Real.rpow_eq_pow,
        dist_eq_norm] using selected
    have result := gain tau small (initialLinkUpsilon d) exponent Cv radius centers q
      (ENNReal.measurable_toReal.comp measurableQ) bounded
      (fun state nonzero => support state (realSupport state nonzero)) paperCases fixed inputs
    refine ⟨result.1, ?_⟩
    have same : (fun state => ENNReal.ofReal |q (reassemble tree d fixed inputs terminal state)|) =
        localQ := by
      funext state
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (amplitude _))
    have realGain := result.2.2
    rw [same] at realGain
    have conversion := ofReal_integral_eq_lintegral_ofReal result.1.abs
      (ae_of_all _ fun _ => abs_nonneg _)
    rw [same] at conversion
    have notTop : (∫⁻ state, localQ state ∂native) ≠ ⊤ := by
      rw [← conversion]
      exact ENNReal.ofReal_ne_top
    have factor : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon :=
      (zpow_pos positive _).le
    rw [← ENNReal.ofReal_toReal notTop, ← ENNReal.ofReal_mul factor]
    exact ENNReal.ofReal_le_ofReal realGain

end

end Boltzmann.Estimates.Section92ThirtyThreeAOriginalObservable
