module

public import Boltzmann.Estimates.Section14TerminalGaussianAllocation

/-!
# The literal single-root physical input pays the actual terminal Gaussians

Use the printed (14.29) input estimate and the complete terminal signed
energy identity at the SAME copied tuple. The prescribed gamma is
beta/(100000 L). Original root and remainder Gaussians stay intact;
only this gamma is deducted from the other-original-top weight.
No factor domination or Gaussian allocation premise is supplied.
Native source composition and native weighted kernel bounds remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalGaussianAllocation
open Classical Kinetic
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped BigOperators ENNReal
noncomputable section

/-- The original single-root (14.29) bound supplies the full product of
actual terminal signed Gaussians, without pricing copied ends twice. -/
theorem singleRoot_input_terminal_gaussians
    {d L : ℕ} (positiveLayers : 0 < L) {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (epsilonPositive : 0 < epsilon)
    (betaNonnegative : 0 ≤ beta) (nonnegativeR : 0 ≤ R) (previous : ℕ)
    (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (root : RetainedFixedTopDisintegration.FixedTopEdge data.incidence)
    (onlyRoot : data.incidence.fixedEndEdges = {root.1.1})
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (V : Finset data.incidence.Edge) (inputSubset : V ⊆ data.incidence.bottomEndEdges)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon) :
    let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
      (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
    let rootPhase := fixed ⟨root.1.1, root.2⟩
    let gamma := beta / (100000 * L)
    Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖rootPhase.2‖ ^ 2) *
        |data.section14SubleadingInputQ tau f remainder V state| ≤
      (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
        R ^ (data.incidence.bottomEndEdges \ V).card) *
        (Real.exp (-(beta / (40 * L)) * ‖rootPhase.2‖ ^ 2) *
          Real.exp (-(beta / (40 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(beta / 2) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(section14IntermediateBeta L beta previous - gamma) *
            (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) *
        (∏ terminal : TerminalComponent tree,
          Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
            ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))) := by
  intro state rootPhase gamma
  have regular := (HardSphere.q1217_actual_terminal_contact_iff tree d p epsilon fixed input).mpr contacts
  have energy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    data.incidence wf.linePathWellFormed p (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (p atom) epsilon state (regular atom))
  have rootRead : state.1 root.1.1 = rootPhase :=
    definition73GlueFixedPhase_apply_fixed d data.incidence fixed input.1 ⟨root.1.1, root.2⟩
  have top := Finset.sum_erase_add data.incidence.topEndEdges
    (fun edge => ‖(state.1 edge).2‖ ^ 2) root.1.2
  rw [rootRead, energy] at top
  have fixedSum : (∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
      ‖rootPhase.2‖ ^ 2 := by
    rw [onlyRoot, Finset.sum_singleton, rootRead]
  have endBudget : (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      (∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
      ∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2 := by
    rw [fixedSum]
    linarith
  have factors := terminal_endGaussian_product tree d p epsilon gamma fixed input contacts
  change _ = Real.exp (-gamma * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
    ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) at factors
  rw [endBudget] at factors
  have split : Real.exp (-(section14IntermediateBeta L beta previous) *
      (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)) =
      Real.exp (-(section14IntermediateBeta L beta previous - gamma) *
        (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)) *
      Real.exp (-gamma * (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have bound := section14_terminal_subleading_input_gaussian positiveLayers tree p tau
    epsilonPositive betaNonnegative nonnegativeR previous f remainder solutionBound remainderBound
    root fixed input V inputSubset contacts
  calc
    _ ≤ _ := bound
    _ = _ := by
      rw [factors, split]
      ring

end
end Boltzmann.Molecule.Section14TerminalGaussianAllocation
