module

public import Boltzmann.Estimates.Section14ActualTSubleadingFluxAmplitude
public import Boltzmann.Estimates.Section14SingleRootTerminalGaussian

/-!
# Original exact-T speed absorption at the complete copied terminal tuple

The actual original T supplies the SAME velocity/omitted-clock B before
dimension, epsilon, input functions or terminal assignments. Genuine
terminal contact supplies original energy and O copies pointwise. The
literal mixed input pays both the P9.8 exponential with prescribed
gamma = beta/(100000 L), and the complete terminal signed-Gaussian
product with weight beta/8. The original time budget stays intact. This is the amplitude that removes existing angular fluxes;
it is not multiplied into the physical integral as another flux.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualRegularLocalEnergy
open Section14TerminalGaussianAllocation
open scoped BigOperators ENNReal
noncomputable section

private def originalPorts (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      definition57ExactComponentOfLine M line) (hasAtom : Nonempty M.data.incidence.Atom)
    {atom : M.data.incidence.Atom}
    (p : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentation atom) :
    M.data.incidence.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomFirst
  bottomSecond := p.bottomSecond
  topFirst := p.topFirst
  topSecond := p.topSecond
  bottomFirst_mem := p.bottomFirst_mem
  bottomSecond_mem := p.bottomSecond_mem
  topFirst_mem := p.topFirst_mem
  topSecond_mem := p.topSecond_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second
  topFirst_ne_second := p.topFirst_ne_second
  first_serial := p.first_serial
  second_serial := p.second_serial
  bottom_exhaustive := p.bottom_exhaustive
  top_exhaustive := p.top_exhaustive

private theorem pay_velocity_exponential {L : ℕ} (positiveLayers : 0 < L)
    {beta : ℝ} (betaNonnegative : 0 ≤ beta) {selected other root rest : ℝ}
    (selectedNonnegative : 0 ≤ selected) (otherNonnegative : 0 ≤ other) (weight : ℝ) :
    let gamma := beta / (100000 * L)
    Real.exp (gamma * (selected + other)) *
      (Real.exp (-(beta / (40 * L)) * root) * Real.exp (-(beta / (40 * L)) * selected) *
        Real.exp (-(beta / 2) * other) * Real.exp (-weight * rest)) ≤
      Real.exp (-(beta / (40 * L)) * root) * Real.exp (-(beta / (80 * L)) * selected) *
        Real.exp (-(beta / 4) * other) * Real.exp (-weight * rest) := by
  intro gamma
  have layerOne : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_iff.mpr positiveLayers
  have selectedCost : gamma ≤ beta / (80 * L) :=
    div_le_div_of_nonneg_left betaNonnegative (by positivity) (by nlinarith)
  have otherCost : gamma ≤ beta / 4 :=
    div_le_div_of_nonneg_left betaNonnegative (by norm_num) (by nlinarith)
  have paidSelected := mul_le_mul_of_nonneg_right selectedCost selectedNonnegative
  have paidOther := mul_le_mul_of_nonneg_right otherCost otherNonnegative
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have half : beta / (40 * (L : ℝ)) = 2 * (beta / (80 * L)) := by ring
  rw [half]
  nlinarith

private theorem single_root_terminal_weight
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
    let gamma := beta / 8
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


private theorem complete_flux_input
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
    (V : Finset data.incidence.Edge) (subset : V ⊆ data.incidence.bottomEndEdges)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon)
    (B : ℝ) (one : 1 ≤ B)
    (flux : (∏ atom : data.incidence.Atom,
      ((1 : ℝ) + ‖(definition73GlueFixedPhase d data.incidence fixed input.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (definition73GlueFixedPhase d data.incidence fixed input.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) ≤
      B * Real.exp ((beta / (100000 * L)) * (∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(definition73GlueFixedPhase d data.incidence fixed input.1 edge).2‖ ^ 2))) :
    let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
      (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
    let rootPhase := fixed ⟨root.1.1, root.2⟩
    let _gamma := beta / (100000 * L)
    let terminalWeight := beta / 8
    (∏ atom : data.incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) *
      (Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖rootPhase.2‖ ^ 2) *
        |data.section14SubleadingInputQ tau f remainder V state|) ≤
      B * (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
        R ^ (data.incidence.bottomEndEdges \ V).card) *
        (Real.exp (-(beta / (40 * L)) * ‖rootPhase.2‖ ^ 2) *
          Real.exp (-(beta / (80 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(beta / 4) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(section14IntermediateBeta L beta previous - terminalWeight) *
            (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) *
        (∏ terminal : TerminalComponent tree,
          Real.exp (-terminalWeight * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
            ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
              ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))) := by
  intro state rootPhase gamma terminalWeight
  have allocated := single_root_terminal_weight positiveLayers tree p tau epsilonPositive betaNonnegative
    nonnegativeR previous f remainder solutionBound remainderBound
    root onlyRoot fixed input V subset contacts
  let selected := ∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2
  let other := ∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2
  have bottom : (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) = selected + other := by
    have partition := Finset.sum_sdiff subset (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
    dsimp only [selected, other]
    linarith
  have selectedNonnegative : 0 ≤ selected := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have otherNonnegative : 0 ≤ other := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have absorption : Real.exp (gamma * (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
      (Real.exp (-(beta / (40 * L)) * ‖rootPhase.2‖ ^ 2) *
        Real.exp (-(beta / (40 * L)) * selected) * Real.exp (-(beta / 2) * other) *
        Real.exp (-(section14IntermediateBeta L beta previous - terminalWeight) *
          (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) ≤
      Real.exp (-(beta / (40 * L)) * ‖rootPhase.2‖ ^ 2) *
        Real.exp (-(beta / (80 * L)) * selected) * Real.exp (-(beta / 4) * other) *
        Real.exp (-(section14IntermediateBeta L beta previous - terminalWeight) *
          (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)) := by
    rw [bottom]
    exact pay_velocity_exponential positiveLayers betaNonnegative selectedNonnegative otherNonnegative
      (section14IntermediateBeta L beta previous - terminalWeight)

  have first := mul_le_mul flux allocated
    (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
    (mul_nonneg (zero_le_one.trans one) (Real.exp_nonneg _))
  let coefficient := epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
    R ^ (data.incidence.bottomEndEdges \ V).card
  have coefficientNonnegative : 0 ≤ coefficient := by dsimp only [coefficient]; positivity
  have terminalNonnegative : 0 ≤ (∏ terminal : TerminalComponent tree,
      Real.exp (-terminalWeight * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
          ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
            ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))) :=
    Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  calc
    _ ≤ _ := first
    _ = B * coefficient * (Real.exp (gamma * (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
        (Real.exp (-(beta / (40 * L)) * ‖rootPhase.2‖ ^ 2) *
          Real.exp (-(beta / (40 * L)) * selected) * Real.exp (-(beta / 2) * other) *
          Real.exp (-(section14IntermediateBeta L beta previous - terminalWeight) *
            (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)))) * _ := by
      dsimp only [coefficient, selected, other]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left absorption
        (mul_nonneg (zero_le_one.trans one) coefficientNonnegative)) terminalNonnegative


private theorem root_contact_velocity
    (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      definition57ExactComponentOfLine M line) (hasAtom : Nonempty M.data.incidence.Atom)
    (d : ℕ)
    (p : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon gamma B speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon)
    (cutoff : ∀ edge, ‖(state.1 edge).2‖ ≤ speed)
    (velocityBound : ∀ velocity : M.data.incidence.Edge → Velocity d,
      (∀ edge, ‖velocity edge‖ ≤ speed) →
      (∀ atom : M.data.incidence.Atom,
        let original := originalPorts M uniqueRoot connected hasAtom (p atom)
        ‖velocity (original.bottomEdgeAtSlot 0)‖ ^ 2 + ‖velocity (original.bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖velocity (original.topEdgeAtSlot 0)‖ ^ 2 + ‖velocity (original.topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        let original := originalPorts M uniqueRoot connected hasAtom (p atom)
        velocity (original.bottomEdgeAtSlot slot) = velocity (original.topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        let original := originalPorts M uniqueRoot connected hasAtom (p atom)
        ((1 : ℝ) + ‖velocity (original.bottomEdgeAtSlot 0) - velocity (original.bottomEdgeAtSlot 1)‖)) ≤
          B * Real.exp (gamma * ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) :
    (∏ atom : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) ≤
      B * Real.exp (gamma * (∑ edge ∈
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges,
          ‖(state.1 edge).2‖ ^ 2)) := by
  let data := (M.section14RootBoundary uniqueRoot connected hasAtom).data
  let original := fun atom => originalPorts M uniqueRoot connected hasAtom (p atom)
  have energy : ∀ atom : M.data.incidence.Atom,
      ‖(state.1 ((original atom).bottomEdgeAtSlot 0)).2‖ ^ 2 +
          ‖(state.1 ((original atom).bottomEdgeAtSlot 1)).2‖ ^ 2 =
        ‖(state.1 ((original atom).topEdgeAtSlot 0)).2‖ ^ 2 +
          ‖(state.1 ((original atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
    intro atom
    exact local_energy_eq_of_regularContact (p atom) epsilon state (contact atom)
  have copies : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
      ∀ slot : Fin 2,
        (state.1 ((original atom).bottomEdgeAtSlot slot)).2 =
          (state.1 ((original atom).topEdgeAtSlot slot)).2 := by
    intro atom kind slot
    have kindRead : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomKind atom = .O := kind
    have paired : (p atom).outgoingPhasePair state.1 = (p atom).incomingPhasePair state.1 := by
      simpa only [kindRead, definition73SerialOutput] using (contact atom).2.2
    fin_cases slot
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) paired).symm
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) paired).symm
  have flux := velocityBound (fun edge => (state.1 edge).2) cutoff energy copies
  have sameEnds : data.incidence.bottomEndEdges = M.data.incidence.bottomEndEdges := by
    ext edge
    exact M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .bottom edge
  change (∏ atom : data.incidence.Atom,
    ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) ≤
      B * Real.exp (gamma * (∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) at flux
  have sameBottom := congrArg (fun edges : Finset M.data.incidence.Edge =>
    ∑ edge ∈ edges, ‖(state.1 edge).2‖ ^ 2) sameEnds.symm
  exact flux.trans_eq (congrArg (fun value : ℝ => B * Real.exp (gamma * value)) sameBottom)

/-- The actual original-T prefactor and literal mixed input supply the
complete terminal Gaussian amplitude at EVERY copied contact tuple. -/
theorem section14_exactT_terminal_subleading_flux_gaussians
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
            (∏ atom : data.incidence.Atom,
              ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
                (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) *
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
                  Real.exp (-terminalWeight * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
                    ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
                      ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
                        ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))) := by
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant p
  have positiveLayers : 0 < parameters.L :=
    lt_of_lt_of_le parameters.ell_positive parameters.ell_le_L
  have current : parameters.ell - 1 + 1 = parameters.ell := by
    have := parameters.ell_positive
    omega
  have remainingWeight : beta / 4 ≤
      section14IntermediateBeta parameters.L beta (parameters.ell - 1) - terminalWeight := by
    have now := Boltzmann.layerBeta_anti (L := parameters.L) parameters.ell_le_L betaPositive.le
    have before := Boltzmann.layerBeta_anti (L := parameters.L)
      ((Nat.sub_le parameters.ell 1).trans parameters.ell_le_L) betaPositive.le
    rw [Boltzmann.layerBeta_last] at now before
    dsimp only [section14IntermediateBeta, terminalWeight]
    rw [current]
    linarith
  let original := fun atom => originalPorts M uniqueRoot connected hasAtom (p atom)
  obtain ⟨B, one, velocityBound, clockBound⟩ := section14_exactT_subleading_velocity_clock
    parameters M member original tau betaPositive betaUpper timeBudget speed nonnegativeSpeed
  refine ⟨B, one, by dsimp only [terminalWeight]; positivity, remainingWeight, clockBound, ?_⟩
  intro d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
    tree fixed input V subset contacts state rootPhase cutoff
  have contact := (q1217_actual_terminal_contact_iff tree d p epsilon fixed input).mpr contacts
  have onlyRoot : data.incidence.fixedEndEdges = {root.1.1} := by
    ext edge
    rw [data.incidence.mem_fixedEndEdges, Finset.mem_singleton]
    exact ⟨M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom edge,
      fun equal => by rw [equal]; exact (data.incidence.mem_fixedEndEdges _).mp root.2⟩
  have targetFlux := root_contact_velocity M uniqueRoot connected hasAtom d p epsilon gamma B speed
    state contact cutoff (velocityBound d)
  have result := complete_flux_input positiveLayers tree p tau positive betaPositive.le
    nonnegativeR (parameters.ell - 1) f remainder solutionBound remainderBound
    root onlyRoot fixed input V subset contacts B one targetFlux
  simpa only [current] using result

end
end Boltzmann.Molecule.LabeledMolecule
