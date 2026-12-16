module

public import Boltzmann.Estimates.Section14ActualThirtyThreeSignedGaussian
public import Boltzmann.Estimates.Section14SupportedCausalNormal
public import Boltzmann.Estimates.Section14TerminalThirtyThreeNormalGain
public import Boltzmann.Molecule.Section14CausalSupportEnvelope
public import Boltzmann.Molecule.Section14CausalFarEnvelope

/-!
# Original actual33A Gaussian integration at every copied boundary

The actual signed end energy is nonnegative on every regular33A contact.
The SAME complete original factor is consequently a bounded real test,
without an additional fixed-bottom cost. One actual native source chosen
before beta/tests retains its full joint law and supplies both normal
and far gains at EVERY standard copied boundary.
Consumer: the actual33A reverse-integration factor of14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14OriginalThirtyThreeEndGaussian
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14CausalNearEnvelope Section14SelectedNativeIntegration
open scoped ENNReal
noncomputable section

private theorem measurable_factor (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) (d : ℕ) :
    Measurable (Section14SupportedTerminalAmplitude.factor (d := d) data p tau epsilon weight) := by
  have contact : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon
  have amplitude : Measurable (Section14NormalizedTerminalAmplitude.amplitude (d := d) data p weight) := by
    unfold Section14NormalizedTerminalAmplitude.amplitude
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Real.exp (-weight * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (∏ atom : data.incidence.Atom, ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)))
    fun_prop
  exact Measurable.ite
    (((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd).inter contact)
    amplitude measurable_const

private theorem envelope_measurable {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal : TerminalComponent tree)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ) :
    Measurable (Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta) :=
  (measurable_factor (terminalData tree terminal) p tau epsilon (beta / 8) d).comp
    (measurable_originalRead tree d terminal)

private theorem envelope_bound {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon : ℝ) {beta : ℝ} (nonnegative : 0 ≤ beta)
    (mask : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (bounded : ∀ state, 0 ≤ mask state ∧ |mask state| ≤ 1)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta state * mask state ∧
      |Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta state * mask state| ≤ 1 := by
  have factor := Section14ActualThirtyThreeSignedGaussian.factor_bound tree terminal shape regular p tau epsilon
    (weight := beta / 8) (div_nonneg nonnegative (by norm_num)) (originalRead tree d terminal state)
  refine ⟨mul_nonneg factor.1 (bounded state).1, ?_⟩
  rw [abs_mul]
  exact (mul_le_mul factor.2 (bounded state).2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

private theorem lower_conversion {N : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (mu : Measure (Definition73AllEdgeRealAssociatedVariables d N))
    (Q : Definition73AllEdgeRealAssociatedVariables d N → ℝ) (finite : Integrable Q mu) (bound : ℝ)
    (absolute : definition73AssociatedEpsilonFactor d N epsilon *
      (∫⁻ state, ENNReal.ofReal |Q state| ∂mu).toReal ≤ bound) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
      (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≤ ENNReal.ofReal bound := by
  have finiteMass : (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun state => abs_nonneg (Q state))).mp
      finite.abs.hasFiniteIntegral).ne
  have result := ENNReal.ofReal_le_ofReal absolute
  rwa [ENNReal.ofReal_mul (show 0 ≤ definition73AssociatedEpsilonFactor d N epsilon from (zpow_pos positive _).le),
    ENNReal.ofReal_toReal finiteMass] at result

/-- Original supported factor, with no extra Gaussian cost, on the SAME
actual33A source at every inherited fixed tuple. -/
theorem terminal_thirtyThree_original_gaussian_normal_and_far_gain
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
        ∀ (p : target.incidence.Definition73AtomBranchPresentationFamily)
          (schedule : target.incidence.Definition73AtomLinearization),
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
              ∀ atom : target.incidence.Atom,
                state ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
          (∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 ≤ beta →
            ∀ (radius R : ℝ), 0 ≤ R → ∀ (centers : target.incidence.Edge → Position d)
              (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
              let boundary := terminalFixedParameters tree d fixed inputs terminal
              let localQ := fun state => Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta
                (reassemble tree d fixed inputs terminal state) *
                  Section14CausalSupportEnvelope.envelope tree d terminal tau centers radius R
                    (reassemble tree d fixed inputs terminal state)
              let native := source boundary
              let coefficient := ENNReal.ofReal (2 * R) *
                (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
                ENNReal.ofReal (tau.1 : ℝ)
              Integrable localQ native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ coefficient.toReal) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (beta : ℝ), 0 ≤ beta → ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
            ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
              (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
              let boundary := terminalFixedParameters tree d fixed inputs terminal
              let localQ := fun state => Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta
                (reassemble tree d fixed inputs terminal state) *
                  Section14CausalFarEnvelope.envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
                    epsilon upsilon F G firstPort secondPort (reassemble tree d fixed inputs terminal state)
              let native := source boundary
              let bound := epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)
              Integrable localQ native ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, localQ state ∂native| ≤ bound := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, factory⟩ :=
    exists_terminal_thirtyThree_normal_and_gain tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d dimension epsilon positive p schedule
  obtain ⟨source, sfinite, joint, contact, normal, gain⟩ := factory d dimension epsilon positive p schedule
  refine ⟨source, sfinite, joint, contact, ?_, ?_⟩
  · intro tau beta betaNonnegative radius R nonnegativeRadius centers fixed inputs boundary localQ native coefficient
    let mask := Section14CausalSupportEnvelope.envelope tree d terminal tau centers radius R
    let q := fun state => Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta state * mask state
    have maskBound (state) : 0 ≤ mask state ∧ |mask state| ≤ 1 := by
      rcases Section14CausalSupportEnvelope.envelope_binary tree d terminal tau centers radius R state with zero | one
      · simp only [mask, zero, abs_zero, le_refl, zero_le_one, and_self]
      · simp only [mask, one, abs_one, le_refl, zero_le_one, and_self]
    exact normal tau radius R nonnegativeRadius centers q
      ((envelope_measurable tree d terminal p tau epsilon beta).mul
        (Section14CausalSupportEnvelope.measurable_envelope tree d terminal tau centers radius R))
      (envelope_bound tree d terminal shape regular p tau epsilon betaNonnegative mask maskBound)
      (fun state nonzero => by
        simpa only [originalRead] using Section14CausalSupportEnvelope.envelope_support
          tree d terminal tau centers radius R state (right_ne_zero_of_mul nonzero)) fixed inputs
  · intro tau small beta betaNonnegative upsilon range Cv radius centers fixed inputs boundary localQ native bound
    let mask := Section14CausalFarEnvelope.envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
      epsilon upsilon F G firstPort secondPort
    let q := fun state => Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta state * mask state
    have maskBound := Section14CausalFarEnvelope.envelope_nonnegative_le_one tree d terminal tau centers radius
      (|Real.log epsilon| ^ Cv) epsilon upsilon F G firstPort secondPort
    have support := Section14CausalFarEnvelope.envelope_support tree d terminal tau centers radius
      (|Real.log epsilon| ^ Cv) epsilon upsilon F G firstPort secondPort
    have cases : target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
        ∀ state, q state ≠ 0 →
          epsilon ^ (1 - upsilon) ≤
            max ‖((originalRead tree d terminal state).1 (target.incidence.portEdge firstPort)).1 -
                ((originalRead tree d terminal state).1 (target.incidence.portEdge secondPort)).1‖
              ‖((originalRead tree d terminal state).1 (target.incidence.portEdge firstPort)).2 -
                ((originalRead tree d terminal state).1 (target.incidence.portEdge secondPort)).2‖ ∨
            epsilon ^ upsilon ≤ |(originalRead tree d terminal state).2 F - (originalRead tree d terminal state).2 G| := by
      by_cases layers : target.layers.atomLayer F ≠ target.layers.atomLayer G
      · exact Or.inl layers
      · exact Or.inr fun state nonzero => ((support state (right_ne_zero_of_mul nonzero)).2).resolve_left layers
    have result := gain tau small upsilon range Cv radius centers q
      ((envelope_measurable tree d terminal p tau epsilon beta).mul
        (Section14CausalFarEnvelope.measurable_envelope tree d terminal tau centers radius _ epsilon upsilon F G firstPort secondPort))
      (envelope_bound tree d terminal shape regular p tau epsilon betaNonnegative mask maskBound)
      (fun state nonzero => by simpa only [originalRead] using (support state (right_ne_zero_of_mul nonzero)).1)
      (by simpa only [originalRead] using cases) fixed inputs
    exact ⟨result.1, lower_conversion positive native localQ result.1 bound result.2.2, result.2.1⟩

end
end Boltzmann.Molecule.Section14OriginalThirtyThreeEndGaussian
