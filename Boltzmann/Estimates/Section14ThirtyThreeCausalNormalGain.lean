module

public import Boltzmann.Estimates.Section14TerminalThirtyThreeNormalGain
public import Boltzmann.Molecule.Section14CausalSupportEnvelope
public import Boltzmann.Molecule.Section14CausalFarEnvelope
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight

/-!
# SAME actual 33A kernel integrates normal and far causal support factors

The original support factor and the original far/time event factor are
fed to ONE actual supported native factory, chosen before any envelope
parameters. Both retain the complete original terminal readback and causal
fixed tuple. Normal integration uses no gain event or smallness; selected
far integration retains the original upsilon, common threshold and log.
Consumer: retaining normal and selected factors in reverse14.28/P6.1.
No arbitrary whole mixed cut-spine identity is supplied as a premise.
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

private theorem common_gain {N : RawIncidence} {d : ℕ} {epsilon Cv : ℝ}
    (positive : 0 < epsilon) (smallLog : epsilon ≤ Real.exp (-1))
    (q : Definition73AllEdgeRealAssociatedVariables d N → ℝ)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d N))
    (finite : Integrable q mu)
    (signed : |definition73AssociatedEpsilonFactor d N epsilon * ∫ state, q state ∂mu| ≤
      epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3))
    (absolute : definition73AssociatedEpsilonFactor d N epsilon *
      (∫⁻ state, ENNReal.ofReal |q state| ∂mu).toReal ≤
        epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) :
    Integrable q mu ∧
      |definition73AssociatedEpsilonFactor d N epsilon * ∫ state, q state ∂mu| ≤
        epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4) ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
        (∫⁻ state, ENNReal.ofReal |q state| ∂mu) ≤
          ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
            |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  have logBound : 1 ≤ |Real.log epsilon| := by
    have logLe := Real.log_le_log positive smallLog
    rw [Real.log_exp] at logLe
    exact (by linarith : (1 : ℝ) ≤ -Real.log epsilon).trans (neg_le_abs _)
  have power := Real.rpow_le_rpow_of_exponent_le logBound
    (by linarith : ((d : ℝ) + 1) * max 0 Cv + 3 ≤ ((d : ℝ) + 1) * max 0 Cv + 4)
  have enlarged := mul_le_mul_of_nonneg_left power (Real.rpow_nonneg positive.le (initialLinkUpsilon d))
  have absoluteFinite : (∫⁻ state, ENNReal.ofReal |q state| ∂mu) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun state => abs_nonneg (q state))).mp
      finite.abs.hasFiniteIntegral).ne
  have converted := ENNReal.ofReal_le_ofReal (absolute.trans enlarged)
  rw [ENNReal.ofReal_mul (show 0 ≤ definition73AssociatedEpsilonFactor d N epsilon from
      (zpow_pos positive _).le), ENNReal.ofReal_toReal absoluteFinite] at converted
  exact ⟨finite, signed.trans enlarged, converted⟩


/-- Independently constructed actual 33A kernel and genuine uniform
signed/L1/absolute gain of the causal far envelope at every boundary. -/
theorem exists_terminal_thirtyThree_causal_normal_and_far_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular) :
    let target := terminalData tree terminal
    ∃ (F G : target.incidence.Atom) (firstPort secondPort : target.incidence.Port),
      F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
      target.incidence.portAtom firstPort = F ∧ target.incidence.portAtom secondPort = G ∧
      target.incidence.edgeForm (target.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      target.incidence.edgeForm (target.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      target.incidence.portEdge firstPort ≠ target.incidence.portEdge secondPort ∧
      (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge firstPort ∨ edge = target.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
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
              ∀ atom : target.incidence.Atom,
                state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
          (∀ (tau : PositiveLayerWidth) (radius R : ℝ), 0 ≤ R →
            ∀ (centers : target.incidence.Edge → Position d)
              (fixed : Definition73FixedPhaseConfiguration d data.incidence)
              (inputs : ∀ part : TerminalComponent tree,
                Definition73RealAssociatedVariables d (terminalData tree part).incidence),
              let localQ := fun state => Section14CausalSupportEnvelope.envelope tree d terminal tau centers radius R
                (reassemble tree d fixed inputs terminal state)
              let native := source (terminalFixedParameters tree d fixed inputs terminal)
              let coefficient := ENNReal.ofReal (2 * R) *
                (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
                ENNReal.ofReal (tau.1 : ℝ)
              Integrable localQ native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ coefficient.toReal) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-1) →
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d),
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : ∀ part : TerminalComponent tree,
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => Section14CausalFarEnvelope.envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
                  epsilon (initialLinkUpsilon d) F G firstPort secondPort (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, factory⟩ :=
    exists_terminal_thirtyThree_normal_and_gain tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d dimension epsilon positive presentations schedule
  obtain ⟨source, sfinite, joint, contact, normal, gain⟩ := factory d dimension epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_, ?_⟩
  · intro tau radius R nonnegativeRadius centers fixed inputs localQ native coefficient
    let q := Section14CausalSupportEnvelope.envelope tree d terminal tau centers radius R
    have binary := Section14CausalSupportEnvelope.envelope_binary tree d terminal tau centers radius R
    have bounded (state) : 0 ≤ q state ∧ |q state| ≤ 1 := by
      rcases binary state with zero | one
      · simp only [q, zero, abs_zero, le_refl, zero_le_one, and_self]
      · simp only [q, one, abs_one, le_refl, zero_le_one, and_self]
    with_reducible exact (normal tau radius R nonnegativeRadius centers q
      (Section14CausalSupportEnvelope.measurable_envelope tree d terminal tau centers radius R) bounded
      (fun state nonzero => by
        simpa only [originalRead] using
          Section14CausalSupportEnvelope.envelope_support tree d terminal tau centers radius R state nonzero)
      fixed inputs)
  · intro tau smallLog small Cv radius centers fixed inputs localQ native bound
    let q := Section14CausalFarEnvelope.envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
      epsilon (initialLinkUpsilon d) F G firstPort secondPort
    have support := Section14CausalFarEnvelope.envelope_support tree d terminal tau centers radius
      (|Real.log epsilon| ^ Cv) epsilon (initialLinkUpsilon d) F G firstPort secondPort
    have range := OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)
    have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dimension
    have exponent : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 3 :=
      ⟨range.1, range.2.trans_le (one_div_le_one_div_of_le (by norm_num) (by nlinarith))⟩
    have condition : target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
        ∀ state, q state ≠ 0 →
          epsilon ^ (1 - initialLinkUpsilon d) ≤
            max ‖((originalRead tree d terminal state).1 (target.incidence.portEdge firstPort)).1 -
                ((originalRead tree d terminal state).1 (target.incidence.portEdge secondPort)).1‖
              ‖((originalRead tree d terminal state).1 (target.incidence.portEdge firstPort)).2 -
                ((originalRead tree d terminal state).1 (target.incidence.portEdge secondPort)).2‖ ∨
            epsilon ^ initialLinkUpsilon d ≤
              |(originalRead tree d terminal state).2 F - (originalRead tree d terminal state).2 G| := by
      by_cases differentLayers : target.layers.atomLayer F ≠ target.layers.atomLayer G
      · exact Or.inl differentLayers
      · exact Or.inr (fun state nonzero => ((support state nonzero).2).resolve_left differentLayers)
    obtain ⟨finite, signed, absolute⟩ := gain tau small (initialLinkUpsilon d) exponent Cv radius centers q
      (Section14CausalFarEnvelope.measurable_envelope tree d terminal tau centers radius _ epsilon _ F G firstPort secondPort)
      (Section14CausalFarEnvelope.envelope_nonnegative_le_one tree d terminal tau centers radius _ epsilon _ F G firstPort secondPort)
      (fun state nonzero => by simpa only [originalRead] using (support state nonzero).1)
      (by simpa only [originalRead] using condition) fixed inputs
    with_reducible exact common_gain positive smallLog localQ native finite signed absolute
end
end Boltzmann.Molecule.Section14TerminalTest
