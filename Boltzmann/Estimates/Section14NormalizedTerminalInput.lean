module

public import Boltzmann.Estimates.Section14ActualTTerminalGaussianFlux

/-!
# The original mixed input supplies the complete normalized terminal factors

The actual original incoming pair reads back at each terminal atom on
its complete copied contact tuple. Hence the complete terminal speed
product equals the original P9.8 speed product. Divide by this positive
product in fixed1185: the literal ORIGINAL input itself is dominated by
the complete terminal signed-Gaussian/angular amplitudes at beta/8. The
SAME B, original layer/root/V weights and omitted-clock budget remain.
Consumer: the factor allocation for reverse14.28/P6.1. This is pointwise
allocation, not the whole physical/native source identity or integration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14NormalizedTerminalAmplitude
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualTerminalAtomPartition ActualThreeOriginalAtomReadback
open scoped ENNReal BigOperators
noncomputable section

private def velocityProduct (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  ∏ atom : data.incidence.Atom,
    ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)

/-- The exact angular amplitude: the allocated signed-end Gaussian divided
by all original incoming relative-speed factors at this actual terminal.
Clock/contact support is supplied by the literal original integrand. -/
def amplitude (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  Real.exp (-weight * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
    ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) / velocityProduct data p state

private theorem terminal_velocity_product
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon) :
    (∏ terminal : TerminalComponent tree,
      velocityProduct (terminalData tree terminal) (terminalPresentations tree p terminal)
        (terminalState tree d fixed input terminal)) =
      velocityProduct data p (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) := by
  let original : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
  have regular := (q1217_actual_terminal_contact_iff tree d p epsilon fixed input).mpr contacts
  unfold velocityProduct
  calc
    _ = ∏ terminal : TerminalComponent tree,
        ∏ atom : (terminalData tree terminal).incidence.Atom,
          ((1 : ℝ) + ‖((p (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)).incomingPhasePair original.1).1.2 -
            ((p (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)).incomingPhasePair original.1).2.2‖) := by
      apply Finset.prod_congr rfl
      intro terminal _
      apply Finset.prod_congr rfl
      intro atom _
      change ((1 : ℝ) + ‖((terminalPresentations tree p terminal atom).incomingPhasePair
          (terminalState tree d fixed input terminal).1).1.2 -
        ((terminalPresentations tree p terminal atom).incomingPhasePair
          (terminalState tree d fixed input terminal).1).2.2‖) = _
      rw [(terminal_atom_readback_of_regular tree d p epsilon fixed input regular terminal atom).2.2.1]
    _ = _ := by
      change _ = ∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖((p atom).incomingPhasePair original.1).1.2 -
          ((p atom).incomingPhasePair original.1).2.2‖)
      simpa only [Fintype.prod_sigma] using (terminalAtomSigmaEquiv tree).prod_comp
        (fun atom => ((1 : ℝ) + ‖((p atom).incomingPhasePair original.1).1.2 -
          ((p atom).incomingPhasePair original.1).2.2‖))

/-- The complete actual normalized factors are the allocated terminal
Gaussian product divided by the original P9.8 velocity product. Every
terminal and both copied children remain in the finite product. -/
theorem terminal_amplitude_product
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon weight : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon) :
    (∏ terminal : TerminalComponent tree,
      amplitude (terminalData tree terminal) (terminalPresentations tree p terminal) weight
        (terminalState tree d fixed input terminal)) =
      (∏ terminal : TerminalComponent tree,
        Real.exp (-weight * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
          ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
            ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
              ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))) /
      velocityProduct data p (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) := by
  unfold amplitude
  rw [Finset.prod_div_distrib, terminal_velocity_product tree d p epsilon fixed input contacts]

private theorem consume_allocation
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon weight : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon)
    {C Q : ℝ}
    (allocation : velocityProduct data p (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) * Q ≤
      C * (∏ terminal : TerminalComponent tree,
        Real.exp (-weight * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
          ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
            ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
              ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2)))) :
    Q ≤ C * (∏ terminal : TerminalComponent tree,
      amplitude (terminalData tree terminal) (terminalPresentations tree p terminal) weight
        (terminalState tree d fixed input terminal)) := by
  have velocityPositive : 0 < velocityProduct data p
      (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) :=
    Finset.prod_pos fun _ _ => by positivity
  rw [terminal_amplitude_product tree d p epsilon weight fixed input contacts, ← mul_div_assoc]
  exact (le_div_iff₀ velocityPositive).mpr ((mul_comm Q _).trans_le allocation)

end
end Boltzmann.Molecule.Section14NormalizedTerminalAmplitude

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact
open scoped ENNReal BigOperators
noncomputable section

/-- The actual single-root ORIGINAL input itself is allocated to the
complete normalized terminal amplitudes, with no supplied factor bound. -/
theorem section14_exactT_normalized_terminal_input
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
                  Section14NormalizedTerminalAmplitude.amplitude (terminalData tree terminal)
                    (terminalPresentations tree p terminal) terminalWeight
                    (terminalState tree d fixed input terminal)) := by
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant p
  obtain ⟨B, one, positiveWeight, remaining, clockBound, bound⟩ :=
    section14_exactT_terminal_subleading_flux_gaussians parameters M member hasAtom tau
      betaPositive betaUpper timeBudget speed nonnegativeSpeed p
  refine ⟨B, one, positiveWeight, remaining, clockBound, ?_⟩
  intro d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree fixed input V subset contacts state rootPhase cutoff
  have result := bound d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree fixed input V subset contacts cutoff
  exact Section14NormalizedTerminalAmplitude.consume_allocation tree d p epsilon terminalWeight
    fixed input contacts result

end
end Boltzmann.Molecule.LabeledMolecule
