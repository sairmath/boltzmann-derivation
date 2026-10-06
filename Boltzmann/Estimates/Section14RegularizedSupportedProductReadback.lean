module

public import Boltzmann.Estimates.Section14UniformSupportedTerminalInput
public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Estimates.Section14RootSegmentGaussianReadback
public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# The actual Point4 terminal product keeps the original supported factor

The original strict clocks and contacts supply every actual terminal
mask. The complete normalized product is its signed end Gaussian divided
by the original speed product. Point4 copying preserves both quantities.
Consumer: the original uniform B and Gaussian allocation on the actual
regularized terminal word in14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14RegularizedSupportedProductReadback
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact Section14CausalNearEnvelope
open Section14RootSegment RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

private theorem product_eq_amplitude {source : MoleculeData} {wf : source.WellFormed}
    (tree : CutTree source wf) (d : ℕ)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (contact : ∀ atom : source.incidence.Atom,
      state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    (∏ terminal : TerminalComponent tree,
      Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
        (terminalPresentations tree p terminal) tau epsilon weight
        (originalRead tree d terminal state)) =
      Section14NormalizedTerminalAmplitude.amplitude source p weight state := by
  let fixed := definition73RestrictFixedPhase d source.incidence state.1
  let input : Definition73RealAssociatedVariables d source.incidence :=
    (definition73RestrictStarPhase d source.incidence state.1, state.2)
  have phaseEq : definition73GlueFixedPhase d source.incidence fixed input.1 = state.1 :=
    congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d source.incidence fixed).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)
  have contacts : ∀ (terminal : TerminalComponent tree)
      (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon :=
    terminal_regularContact_of_allEdge tree d p epsilon state contact
  have masks : (∏ terminal : TerminalComponent tree,
      Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
        (terminalPresentations tree p terminal) tau epsilon weight
        (originalRead tree d terminal state)) =
      ∏ terminal : TerminalComponent tree,
        Section14NormalizedTerminalAmplitude.amplitude (terminalData tree terminal)
          (terminalPresentations tree p terminal) weight (terminalState tree d fixed input terminal) := by
    apply Finset.prod_congr rfl
    intro terminal _
    exact ite_eq_left ⟨terminal_time_domain tree d tau input domain terminal, contacts terminal⟩
  rw [masks, Section14NormalizedTerminalAmplitude.terminal_amplitude_product
    tree d p epsilon weight fixed input contacts,
    Section14TerminalGaussianAllocation.terminal_endGaussian_product
      tree d p epsilon weight fixed input contacts]
  unfold Section14NormalizedTerminalAmplitude.amplitude
  change Real.exp (-weight * ((∑ edge ∈ source.incidence.bottomEndEdges,
      ‖(definition73GlueFixedPhase d source.incidence fixed input.1 edge).2‖ ^ 2) -
    ∑ edge ∈ source.incidence.fixedEndEdges,
      ‖(definition73GlueFixedPhase d source.incidence fixed input.1 edge).2‖ ^ 2)) /
    (∏ atom : source.incidence.Atom, ((1 : ℝ) +
      ‖(definition73GlueFixedPhase d source.incidence fixed input.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (definition73GlueFixedPhase d source.incidence fixed input.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) = _
  rw [phaseEq]
  rfl

/-- The complete supported product on the actual regularized data reads
exactly the original supported factor, with the ORIGINAL strict domain. -/
theorem supported_terminal_product_stateCopy
    (source : MoleculeData) (wf : source.WellFormed) (root : FixedTopEdge source.incidence)
    (noLinks : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (tree : CutTree (data source wf root noLinks) (data_wellFormed source wf root noLinks singleLayer))
    (d : ℕ) (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (contact : ∀ atom : source.incidence.Atom,
      state ∈ (original atom).definition73RegularContactStateSet epsilon) :
    (∏ terminal : TerminalComponent tree,
      Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
        (terminalPresentations tree (presentations root original) terminal) tau epsilon weight
        (originalRead tree d terminal (stateCopy root state))) =
      Section14SupportedTerminalAmplitude.factor source original tau epsilon weight state := by
  have nativeDomain : (stateCopy root state).2 ∈
      definition73RealAssociatedTimeDomain (data source wf root noLinks).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    exact domain.2 parent child (raw_parent_original root parent child relation)
  rw [product_eq_amplitude tree d (presentations root original) tau epsilon weight
    (stateCopy root state) nativeDomain (stateCopy_regularContact root original epsilon state contact)]
  rw [Section14SupportedTerminalAmplitude.factor, ite_eq_left ⟨domain, contact⟩]
  have retained := Section14RootSegmentGaussianReadback.signed_end_and_speed_product_stateCopy
    root wf.linePathWellFormed wf.parentAcyclic original d state
  unfold Section14NormalizedTerminalAmplitude.amplitude
  change Real.exp (-weight * ((∑ edge ∈ (incidence root).bottomEndEdges,
      ‖((stateCopy root state).1 edge).2‖ ^ 2) -
    ∑ edge ∈ (incidence root).fixedEndEdges, ‖((stateCopy root state).1 edge).2‖ ^ 2)) /
    (∏ atom : (incidence root).Atom, ((1 : ℝ) +
      ‖((presentations root original atom).incomingPhasePair (stateCopy root state).1).1.2 -
        ((presentations root original atom).incomingPhasePair (stateCopy root state).1).2.2‖)) =
    Real.exp (-weight * ((∑ edge ∈ source.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ source.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
    (∏ atom : source.incidence.Atom, ((1 : ℝ) +
      ‖((original atom).incomingPhasePair state.1).1.2 - ((original atom).incomingPhasePair state.1).2.2‖))
  rw [retained.1, retained.2]

end
end Boltzmann.Molecule.Section14RegularizedSupportedProductReadback

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact Section14CausalNearEnvelope
open Section14RegularizedSupportedProductReadback Section14RootSegment
open scoped ENNReal BigOperators
noncomputable section

/-- The original B, selected before all trees and native presentations,
pays the complete supported product on the ACTUAL Point4 data. Every
Gaussian and V/R/layer budget is still read from the ORIGINAL state. -/
theorem section14_exactT_regularized_supported_input_uniform
    (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative parameters M)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (parameters.L : ℝ))
    (timeBudget : (parameters.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (nonnegativeSpeed : 0 ≤ speed) :
    let uniqueRoot := member.2.2.2.1
    let connected := section14_exact_T_connected member
    let data := (M.section14RootBoundary uniqueRoot connected hasAtom).data
    let _wf := (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let _gamma := beta / (100000 * parameters.L)
    let terminalWeight := beta / 8
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (parameters.recollisionCap : ℝ))
    let clockConstant := Real.exp (64 * A ^ 3) * c
    let target := M.section14RegularizedData uniqueRoot connected hasAtom member.2.2.1
    let targetWf := M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∃ B : ℝ, 1 ≤ B ∧ 0 < terminalWeight ∧
        beta / 4 ≤ section14IntermediateBeta parameters.L beta (parameters.ell - 1) - terminalWeight ∧
        (∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
          (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (tau.1 : ℝ)⁻¹ ≤ scale →
          ∀ omitted : Finset M.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              M.data.layers tau omitted) ≤
              ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
                (Real.exp (32 * A ^ 3)) ^ M.definition71Rho *
                (clockConstant * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^
                  M.data.incidence.atomCount * scale ^ ((K + 1) * (omitted.card : ℝ)))) ∧
        ∀ original : data.incidence.Definition73AtomBranchPresentationFamily,
          ∀ (d : ℕ) (epsilon : ℝ), 0 < epsilon →
          ∀ (R : ℝ), 0 ≤ R → ∀ (f remainder : PhasePoint d → ℝ),
          bolNormReal beta f ≤ ENNReal.ofReal R →
          bolNormReal (Boltzmann.layerBeta parameters.L beta (parameters.ell - 1)) remainder ≤
            ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta parameters.L d (parameters.ell - 1)) →
          ∀ (tree : CutTree target targetWf)
            (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
            (V : Finset data.incidence.Edge), V ⊆ data.incidence.bottomEndEdges →
            state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau →
            (∀ atom : data.incidence.Atom,
              state ∈ (original atom).definition73RegularContactStateSet epsilon) →
            (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed) →
            Real.exp (Boltzmann.layerBeta parameters.L beta parameters.ell * ‖(state.1 root.1.1).2‖ ^ 2) *
                |data.section14SubleadingInputQ tau f remainder V state| ≤
              B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
                R ^ (data.incidence.bottomEndEdges \ V).card) *
                (Real.exp (-(beta / (40 * parameters.L)) * ‖(state.1 root.1.1).2‖ ^ 2) *
                  Real.exp (-(beta / (80 * parameters.L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
                  Real.exp (-(beta / 4) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
                  Real.exp (-(section14IntermediateBeta parameters.L beta (parameters.ell - 1) - terminalWeight) *
                    (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) *
                (∏ terminal : TerminalComponent tree,
                  Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
                    (terminalPresentations tree (presentations root original) terminal) tau epsilon terminalWeight
                    (originalRead tree d terminal (stateCopy root state))) := by
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant target targetWf
  obtain ⟨B, one, positiveWeight, remaining, clockBound, allocation⟩ :=
    section14_exactT_supported_terminal_input_uniform parameters M member hasAtom tau
      betaPositive betaUpper timeBudget speed nonnegativeSpeed
  refine ⟨B, one, positiveWeight, remaining, clockBound, ?_⟩
  intro original d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree state V subset domain contact cutoff
  let before : CutTree data wf := .leaf data wf
  let fixed := definition73RestrictFixedPhase d data.incidence state.1
  let input : Definition73RealAssociatedVariables d data.incidence :=
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  have phaseEq : definition73GlueFixedPhase d data.incidence fixed input.1 = state.1 :=
    congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence fixed).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)
  have contacts : ∀ (terminal : TerminalComponent before)
      (atom : (terminalData before terminal).incidence.Atom),
      terminalState before d fixed input terminal ∈
        (terminalPresentations before original terminal atom).definition73RegularContactStateSet epsilon :=
    terminal_regularContact_of_allEdge before d original epsilon state contact
  have given := allocation original d epsilon positive R nonnegativeR f remainder
    solutionBound remainderBound before fixed input V subset contacts (by
      change ∀ edge : data.incidence.Edge,
        ‖(definition73GlueFixedPhase d data.incidence fixed input.1 edge).2‖ ≤ speed
      rw [phaseEq]
      exact cutoff)
  dsimp only at given
  rw [phaseEq] at given
  have originalProduct : (∏ terminal : TerminalComponent before,
      Section14SupportedTerminalAmplitude.factor (terminalData before terminal)
        (terminalPresentations before original terminal) tau epsilon terminalWeight
        (terminalState before d fixed input terminal)) =
      Section14SupportedTerminalAmplitude.factor data original tau epsilon terminalWeight state := by
    change (∏ terminal : TerminalComponent before,
      Section14SupportedTerminalAmplitude.factor (terminalData before terminal)
        (terminalPresentations before original terminal) tau epsilon terminalWeight
        (originalRead before d terminal state)) = _
    rw [product_eq_amplitude before d original tau epsilon terminalWeight state domain contact]
    exact (ite_eq_left ⟨domain, contact⟩).symm
  have actualProduct := supported_terminal_product_stateCopy data wf root member.2.2.1
    (member.1.trans member.2.1.symm) tree d original tau epsilon terminalWeight state domain contact
  rw [originalProduct, ← actualProduct] at given
  convert given using 1 <;> simp only [fixed, input, definition73RestrictFixedPhase]
  all_goals with_unfolding_all rfl

end
end Boltzmann.Molecule.LabeledMolecule
