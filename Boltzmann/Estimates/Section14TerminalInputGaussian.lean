module

public import Boltzmann.Estimates.Prop1217ActualTerminalContactGluing
public import Boltzmann.Estimates.Section14SubleadingInputGain

/-!
# Original physical input Gaussian at the actual terminal tuple

Recover original contact pointwise from the SAME complete terminal
assignment and copied boundary. Original energy telescoping and the
actual solution/remainder Bol norms give (14.29) there, including its
original remainder gain, fixed root and every other original top end.
This is the physical input used in (14.28)/P6.1, without restricting an
ambient AE estimate to singular copied tuples. The whole source identity
and terminal-by-terminal Gaussian consumption remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped BigOperators ENNReal
noncomputable section

/-- The SAME original mixed input has its complete (14.29) bound on every
actual terminal contact assignment, at every original supplied fixed tuple. -/
theorem section14_terminal_subleading_input_gaussian
    {d L : ℕ} (positiveLayers : 0 < L) {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (epsilonPositive : 0 < epsilon)
    (betaNonnegative : 0 ≤ beta) (nonnegativeR : 0 ≤ R) (previous : ℕ)
    (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (root : RetainedFixedTopDisintegration.FixedTopEdge data.incidence)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (V : Finset data.incidence.Edge) (inputSubset : V ⊆ data.incidence.bottomEndEdges)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree presentations terminal atom).definition73RegularContactStateSet epsilon) :
    let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
      (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
    let rootPhase := fixed ⟨root.1.1, root.2⟩
    Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖rootPhase.2‖ ^ 2) *
        |data.section14SubleadingInputQ tau f remainder V state| ≤
      (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
        R ^ (data.incidence.bottomEndEdges \ V).card) *
        (Real.exp (-(beta / (40 * L)) * ‖rootPhase.2‖ ^ 2) *
          Real.exp (-(beta / (40 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(beta / 2) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(section14IntermediateBeta L beta previous) *
            (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) := by
  intro state rootPhase
  have originalContacts := (HardSphere.q1217_actual_terminal_contact_iff
    tree d presentations epsilon fixed input).mpr contacts
  have energy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    data.incidence wf.linePathWellFormed presentations (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (originalContacts atom))
  have rootRead : state.1 root.1.1 = rootPhase :=
    definition73GlueFixedPhase_apply_fixed d data.incidence fixed input.1 ⟨root.1.1, root.2⟩
  let selected := ∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2
  let other := ∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2
  let rootEnergy := ‖rootPhase.2‖ ^ 2
  let rest := ∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2
  have top := Finset.sum_erase_add data.incidence.topEndEdges
    (fun edge => ‖(state.1 edge).2‖ ^ 2) root.1.2
  have bottom := Finset.sum_sdiff inputSubset (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
  rw [rootRead, energy] at top
  have balance : selected + other = rootEnergy + rest := by
    dsimp only [selected, other, rootEnergy, rest]
    linarith
  have loss := section14IntermediateBeta_eq_previous_sub positiveLayers beta previous
  have current : Boltzmann.layerBeta L beta (previous + 1) =
      Boltzmann.layerBeta L beta previous - 2 * (beta / (40 * L)) := by
    unfold section14IntermediateBeta at loss
    linarith
  have bound := Boltzmann.layerBeta_le (L := L) (ell := previous) betaNonnegative
  have gain := mul_nonneg (show 0 ≤ beta / 2 - Boltzmann.layerBeta L beta previous +
      beta / (40 * L) by
        have positiveLoss : 0 ≤ beta / (40 * (L : ℝ)) := by positivity
        linarith)
    (show 0 ≤ other from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have weightedBalance := congrArg
    (fun value => section14IntermediateBeta L beta previous * value) balance
  have allocation : Boltzmann.layerBeta L beta (previous + 1) * rootEnergy +
      beta / (40 * L) * selected + beta / 2 * other + beta / (40 * L) * rootEnergy +
      section14IntermediateBeta L beta previous * rest ≤
        Boltzmann.layerBeta L beta previous * selected + beta * other := by
    rw [loss, current] at *
    nlinarith
  have inputBound := section14_subleadingInputQ_gaussian data tau epsilonPositive nonnegativeR
    previous f remainder solutionBound remainderBound V state
  have weightedInput := mul_le_mul_of_nonneg_left inputBound
    (Real.exp_pos (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy)).le
  let coefficient := epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
    R ^ (data.incidence.bottomEndEdges \ V).card
  have gaussian : Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy -
      (Boltzmann.layerBeta L beta previous * selected + beta * other)) ≤
      Real.exp (-(beta / (40 * L)) * rootEnergy) * Real.exp (-(beta / (40 * L)) * selected) *
        Real.exp (-(beta / 2) * other) * Real.exp (-(section14IntermediateBeta L beta previous) * rest) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ _ := weightedInput
    _ = coefficient * Real.exp (Boltzmann.layerBeta L beta (previous + 1) * rootEnergy -
        (Boltzmann.layerBeta L beta previous * selected + beta * other)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      dsimp only [coefficient, selected, other]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gaussian (by dsimp only [coefficient]; positivity)

end
end Boltzmann.Molecule
