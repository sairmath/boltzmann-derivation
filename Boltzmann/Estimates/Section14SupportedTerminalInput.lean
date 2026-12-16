module

public import Boltzmann.Estimates.Section14NormalizedTerminalInput
public import Boltzmann.Estimates.Section14ActualThreeEndGaussian
public import Boltzmann.Molecule.Section14NativeTerminalSupport

/-!
# The literal original input supplies the native supported terminal factors

Original nonzero Q retains the strict original clocks. Actual inherited
clock transport and complete contact retain every terminal's strict clocks
and original contact. Thus masking the fixed1188 complete amplitudes does
not change the original allocation. At an actual one-atom terminal the
masked amplitude is precisely the SAME concrete factor consumed in1186/87.
Consumer: supported terminal integration for14.28/P6.1. No whole singular
source law or independent copied boundary is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14SupportedTerminalAmplitude
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped ENNReal BigOperators
noncomputable section

/-- The allocated terminal amplitude with its literal strict clocks and
ALL local regular contacts, also retaining atom-empty components. -/
def factor (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ∀ atom : data.incidence.Atom,
        state ∈ (p atom).definition73RegularContactStateSet epsilon then
    Section14NormalizedTerminalAmplitude.amplitude data p weight state
  else 0

private theorem factor_nonnegative (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ factor data p tau epsilon weight state := by
  unfold factor
  split_ifs
  · change 0 ≤ Real.exp _ / (∏ atom : data.incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖))
    exact div_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => by positivity)
  · exact le_refl 0

/-- At the chosen actual sole atom this is exactly the existing native
Two/Three end-Gaussian factor, for either fixed orientation. -/
theorem factor_eq_native_one_atom (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : data.incidence.Atom) (onlyAtom : ∀ other : data.incidence.Atom, other = atom)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (beta : ℝ) (side : Side) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    factor data p tau epsilon (beta / 8) state =
      section14ThreeEndGaussianFactor data tau epsilon beta atom side p state := by
  have allContact : (∀ other : data.incidence.Atom,
      state ∈ (p other).definition73RegularContactStateSet epsilon) ↔
      state ∈ (p atom).definition73RegularContactStateSet epsilon :=
    ⟨fun contacts => contacts atom, fun contact other => by rw [onlyAtom other]; exact contact⟩
  unfold factor section14ThreeEndGaussianFactor
  simp only [allContact]
  split_ifs with support
  · change (Real.exp _ / (∏ other : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p other).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p other).bottomEdgeAtSlot 1)).2‖))) = _
    have product : (∏ other : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p other).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p other).bottomEdgeAtSlot 1)).2‖)) =
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖) := by
      apply Finset.prod_eq_single atom
      · intro other _ different
        exact False.elim (different (onlyAtom other))
      · intro absent
        exact False.elim (absent (Finset.mem_univ atom))
    rw [product]
    cases side
    · rfl
    · change _ = Real.exp _ / ((1 : ℝ) +
        ‖(state.1 ((p atom).topEdgeAtSlot 0)).2 - (state.1 ((p atom).topEdgeAtSlot 1)).2‖)
      rw [section14_relative_speed_eq_of_regularContact (p atom) positive state support.2]
  · rfl

private theorem product_eq_of_original_nonzero
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (f remainder : PhasePoint d → ℝ) (V : Finset data.incidence.Edge)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon)
    (nonzero : data.section14SubleadingInputQ tau f remainder V
      (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ≠ 0) :
    (∏ terminal : TerminalComponent tree,
      factor (terminalData tree terminal) (terminalPresentations tree p terminal) tau epsilon weight
        (terminalState tree d fixed input terminal)) =
      (∏ terminal : TerminalComponent tree,
        Section14NormalizedTerminalAmplitude.amplitude (terminalData tree terminal)
          (terminalPresentations tree p terminal) weight (terminalState tree d fixed input terminal)) := by
  have clock : input.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    by_contra outside
    exact nonzero (by rw [MoleculeData.section14SubleadingInputQ, ite_eq_right outside])
  apply Finset.prod_congr rfl
  intro terminal _
  exact ite_eq_left ⟨Section14RootSegment.terminal_time_domain tree d tau input clock terminal, contacts terminal⟩

end
end Boltzmann.Molecule.Section14SupportedTerminalAmplitude

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped ENNReal BigOperators
noncomputable section

/-- The actual ORIGINAL root-weighted mixed input supplies all native
supported terminal amplitudes, deriving every terminal clock internally. -/
theorem section14_exactT_supported_terminal_input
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
    ∀ p : data.incidence.Definition73AtomBranchPresentationFamily,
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
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant p
  obtain ⟨B, one, positiveWeight, remaining, clockBound, bound⟩ :=
    section14_exactT_normalized_terminal_input parameters M member hasAtom tau
      betaPositive betaUpper timeBudget speed nonnegativeSpeed p
  have nonnegativeB : 0 ≤ B := le_trans zero_le_one one
  refine ⟨B, one, positiveWeight, remaining, clockBound, ?_⟩
  intro d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree fixed input V subset contacts state rootPhase cutoff
  by_cases nonzero : data.section14SubleadingInputQ tau f remainder V state ≠ 0
  · rw [Section14SupportedTerminalAmplitude.product_eq_of_original_nonzero tree d p tau
      epsilon terminalWeight fixed input f remainder V contacts nonzero]
    exact bound d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
      tree fixed input V subset contacts cutoff
  · have zero : data.section14SubleadingInputQ tau f remainder V state = 0 := not_not.mp nonzero
    rw [zero, abs_zero, mul_zero]
    apply mul_nonneg
    · positivity
    · exact Finset.prod_nonneg fun terminal _ =>
        Section14SupportedTerminalAmplitude.factor_nonnegative (terminalData tree terminal)
          (terminalPresentations tree p terminal) tau epsilon terminalWeight
          (terminalState tree d fixed input terminal)

end
end Boltzmann.Molecule.LabeledMolecule
