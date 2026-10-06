module

public import Boltzmann.Estimates.Section14SupportedTerminalInput
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# One original B before all terminal presentation choices

Every genuine branch family differs only by direct or simultaneous swaps.
The complete supported terminal amplitude is unchanged pointwise: the
regular contact set is identical and the original incoming speed norm is
unchanged. Thus a single reference family supplies the SAME B for ALL
families before dimension/epsilon/tree/native geometric choices. The
actual original clock budget is retained, with no finite-family loss.
Consumer: aligning actual Two/Three/33A native factories in14.28/P6.1.
No whole-source identity, Gaussian loss or target estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14SupportedTerminalAmplitude
open Classical
open RawIncidence.Definition73AtomBranchPresentation
open scoped BigOperators
noncomputable section

private theorem incoming_speed_eq {M : RawIncidence} {atom : M.Atom} {d : ℕ}
    (path : M.LinePathWellFormed) (first second : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    ((1 : ℝ) + ‖(phases (first.bottomEdgeAtSlot 0)).2 -
      (phases (first.bottomEdgeAtSlot 1)).2‖) =
      ((1 : ℝ) + ‖(phases (second.bottomEdgeAtSlot 0)).2 -
        (phases (second.bottomEdgeAtSlot 1)).2‖) := by
  change ((1 : ℝ) + ‖(first.incomingPhasePair phases).1.2 -
    (first.incomingPhasePair phases).2.2‖) = _
  rcases direct_or_simultaneouslySwapped path first second with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct phases]
    rfl
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped phases]
    change ((1 : ℝ) + ‖(second.incomingPhasePair phases).2.2 -
      (second.incomingPhasePair phases).1.2‖) = _
    rw [norm_sub_rev]
    rfl

private theorem amplitude_eq (data : MoleculeData) (path : data.incidence.LinePathWellFormed)
    (first second : data.incidence.Definition73AtomBranchPresentationFamily)
    (weight : ℝ) {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section14NormalizedTerminalAmplitude.amplitude data first weight state =
      Section14NormalizedTerminalAmplitude.amplitude data second weight state := by
  have speeds : (∏ atom : data.incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((first atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((first atom).bottomEdgeAtSlot 1)).2‖)) =
      (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((second atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((second atom).bottomEdgeAtSlot 1)).2‖)) := by
    apply Finset.prod_congr rfl
    intro atom _
    exact incoming_speed_eq path (first atom) (second atom) state.1
  change Real.exp _ / (∏ atom : data.incidence.Atom,
    ((1 : ℝ) + ‖(state.1 ((first atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((first atom).bottomEdgeAtSlot 1)).2‖)) = _
  rw [speeds]
  rfl

/-- Genuine native presentation choices leave the SAME supported
signed-end/speed amplitude unchanged at every raw state. -/
theorem factor_eq_of_presentation (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed)
    (first second : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    factor data first tau epsilon weight state = factor data second tau epsilon weight state := by
  have contacts : (∀ atom : data.incidence.Atom,
      state ∈ (first atom).definition73RegularContactStateSet epsilon) ↔
      (∀ atom : data.incidence.Atom,
        state ∈ (second atom).definition73RegularContactStateSet epsilon) := by
    apply forall_congr'
    intro atom
    rw [definition73RegularContactStateSet_eq_of_presentation path (first atom) (second atom) epsilon]
  unfold factor
  simp only [contacts]
  split_ifs
  · exact amplitude_eq data path first second weight state
  · rfl

end
end Boltzmann.Molecule.Section14SupportedTerminalAmplitude

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped ENNReal BigOperators
noncomputable section

/-- One actual ORIGINAL B supplies the complete supported allocation for
ALL branch families before every tree and native presentation choice. -/
theorem section14_exactT_supported_terminal_input_uniform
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
    let wf := (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let _gamma := beta / (100000 * parameters.L)
    let terminalWeight := beta / 8
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (parameters.recollisionCap : ℝ))
    let clockConstant := Real.exp (64 * A ^ 3) * c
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
        ∀ p : data.incidence.Definition73AtomBranchPresentationFamily,
          ∀ (d : ℕ) (epsilon : ℝ), 0 < epsilon →
          ∀ (R : ℝ), 0 ≤ R → ∀ (f remainder : PhasePoint d → ℝ),
          bolNormReal beta f ≤ ENNReal.ofReal R →
          bolNormReal (Boltzmann.layerBeta parameters.L beta (parameters.ell - 1)) remainder ≤
            ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta parameters.L d (parameters.ell - 1)) →
          ∀ (tree : CutTree data wf) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (input : Definition73RealAssociatedVariables d data.incidence) (V : Finset data.incidence.Edge),
            V ⊆ data.incidence.bottomEndEdges →
            (∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
              terminalState tree d fixed input terminal ∈
                (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon) →
            let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
              (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
            let rootPhase := fixed ⟨root.1.1, root.2⟩
            (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed) →
            (Real.exp (Boltzmann.layerBeta parameters.L beta parameters.ell * ‖rootPhase.2‖ ^ 2) *
                |data.section14SubleadingInputQ tau f remainder V state|) ≤
              B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
                R ^ (data.incidence.bottomEndEdges \ V).card) *
                (Real.exp (-(beta / (40 * parameters.L)) * ‖rootPhase.2‖ ^ 2) *
                  Real.exp (-(beta / (80 * parameters.L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
                  Real.exp (-(beta / 4) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
                  Real.exp (-(section14IntermediateBeta parameters.L beta (parameters.ell - 1) - terminalWeight) *
                    (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) *
                (∏ terminal : TerminalComponent tree,
                  Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
                    (terminalPresentations tree p terminal) tau epsilon terminalWeight
                    (terminalState tree d fixed input terminal)) := by
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant
  let reference : data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty data.incidence
      wf.linePathWellFormed wf.atomsHaveTwoBottomPorts atom).some
  obtain ⟨B, one, positiveWeight, remaining, clockBound, bound⟩ :=
    section14_exactT_supported_terminal_input parameters M member hasAtom tau
      betaPositive betaUpper timeBudget speed nonnegativeSpeed reference
  refine ⟨B, one, positiveWeight, remaining, clockBound, ?_⟩
  intro p d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree fixed input V subset contacts state rootPhase cutoff
  have referenceContacts : ∀ (terminal : TerminalComponent tree)
      (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree reference terminal atom).definition73RegularContactStateSet epsilon := by
    intro terminal atom
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      (terminalWellFormed tree terminal).linePathWellFormed
      (terminalPresentations tree reference terminal atom) (terminalPresentations tree p terminal atom) epsilon]
    exact contacts terminal atom
  have factors : (∏ terminal : TerminalComponent tree,
      Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
        (terminalPresentations tree reference terminal) tau epsilon terminalWeight
        (terminalState tree d fixed input terminal)) =
      (∏ terminal : TerminalComponent tree,
        Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
          (terminalPresentations tree p terminal) tau epsilon terminalWeight
          (terminalState tree d fixed input terminal)) := by
    apply Finset.prod_congr rfl
    intro terminal _
    exact Section14SupportedTerminalAmplitude.factor_eq_of_presentation
      (terminalData tree terminal) (terminalWellFormed tree terminal).linePathWellFormed
      (terminalPresentations tree reference terminal) (terminalPresentations tree p terminal)
      tau epsilon terminalWeight (terminalState tree d fixed input terminal)
  rw [← factors]
  exact bound d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree fixed input V subset referenceContacts cutoff

end
end Boltzmann.Molecule.LabeledMolecule
