module

public import Boltzmann.Estimates.Section14ExactTGaussianClock
public import Boltzmann.Estimates.Section14SubleadingGammaAbsorption
public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Boltzmann.Molecule.Section14TreeClassEmbedding

/-!
# Original exact-T input receives the P9.8 flux absorption

Use the SAME original paper root-boundary source, literal mixed input,
remainder subset and fixed root. The original exact-T velocity/clock
prefactor supplies B before all states and input functions. Its energy
and O-copy clauses are derived on the OWN root source. The already proved
Maxwellian allocation absorbs precisely gamma = beta/(100000 L), retaining
all original endpoint Gaussians and the original remainder epsilon gain.

The relative-speed product is the amplitude used when removing the
existing angular fluxes, not an additional flux inserted into the original
already weighted integral. Consumer: original-q allocation in (14.28)/P6.1.
No cut-source law, terminal factor allocation or final estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open ActualRegularLocalEnergy
open scoped ENNReal BigOperators
noncomputable section

private def originalPresentation (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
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

private theorem bottom_ends (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges =
      M.data.incidence.bottomEndEdges := by
  ext edge
  exact M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .bottom edge

/-- Original exact-T structure and original root-source contact supply
the complete speed-product absorption of the literal mixed input. The
SAME B retains every original omitted-clock estimate. -/
theorem section14_exactT_original_subleading_flux_amplitude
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
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (parameters.recollisionCap : ℝ))
    let clockConstant := Real.exp (64 * A ^ 3) * c
    ∀ presentations : data.incidence.Definition73AtomBranchPresentationFamily,
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
          (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (tau.1 : ℝ)⁻¹ ≤ scale →
          ∀ omitted : Finset M.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              M.data.layers tau omitted) ≤
              ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
                (Real.exp (32 * A ^ 3)) ^ M.definition71Rho *
                (clockConstant * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^
                  M.data.incidence.atomCount * scale ^ ((K + 1) * (omitted.card : ℝ)))) ∧
        ∀ (d : ℕ) (schedule : data.incidence.Definition73AtomLinearization)
          (epsilon : ℝ), 0 < epsilon →
          ∀ (R : ℝ), 0 ≤ R → ∀ (f remainder : PhasePoint d → ℝ),
          bolNormReal beta f ≤ ENNReal.ofReal R →
          bolNormReal (Boltzmann.layerBeta parameters.L beta (parameters.ell - 1)) remainder ≤
            ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta parameters.L d (parameters.ell - 1)) →
          ∀ (fixed : FixedTopPhase d data.incidence) (V : Finset data.incidence.Edge),
            V ⊆ data.incidence.bottomEndEdges →
            ∀ᵐ state ∂retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed,
              (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ speed) →
              (∏ atom : data.incidence.Atom,
                ((1 : ℝ) + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                  (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) *
                (Real.exp (Boltzmann.layerBeta parameters.L beta parameters.ell * ‖(fixed root).2‖ ^ 2) *
                  |data.section14SubleadingInputQ tau f remainder V state|) ≤
                B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
                  R ^ (data.incidence.bottomEndEdges \ V).card) *
                  (Real.exp (-(beta / (40 * parameters.L)) * ‖(fixed root).2‖ ^ 2) *
                    Real.exp (-(beta / (80 * parameters.L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
                    Real.exp (-(beta / 4) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
                    Real.exp (-(section14IntermediateBeta parameters.L beta (parameters.ell - 1)) *
                      (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2))) := by
  intro uniqueRoot connected data wf root c A clockConstant presentations
  let gamma := beta / (100000 * (parameters.L : ℝ))
  let original := fun atom => originalPresentation M uniqueRoot connected hasAtom (presentations atom)
  obtain ⟨B, one, velocityBound, clockBound⟩ := section14_exactT_subleading_velocity_clock
    parameters M member original tau betaPositive betaUpper timeBudget speed nonnegativeSpeed
  refine ⟨B, one, clockBound, ?_⟩
  intro d schedule epsilon positive R nonnegativeR f remainder solutionBound remainderBound fixed V subset
  have positiveLayers : 0 < parameters.L :=
    lt_of_lt_of_le parameters.ell_positive parameters.ell_le_L
  have current : parameters.ell - 1 + 1 = parameters.ell := by
    have := parameters.ell_positive
    omega
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
      schedule wf.linePathWellFormed presentations positive fixed,
    section14_ae_retained_subleading_gamma_absorption positiveLayers data wf schedule presentations tau
      positive betaPositive.le nonnegativeR (parameters.ell - 1) f remainder solutionBound remainderBound
      root fixed V subset] with state contact allocated
  intro cutoff
  have energy : ∀ atom : M.data.incidence.Atom,
      ‖(state.1 ((original atom).bottomEdgeAtSlot 0)).2‖ ^ 2 +
        ‖(state.1 ((original atom).bottomEdgeAtSlot 1)).2‖ ^ 2 =
      ‖(state.1 ((original atom).topEdgeAtSlot 0)).2‖ ^ 2 +
        ‖(state.1 ((original atom).topEdgeAtSlot 1)).2‖ ^ 2 := by
    intro atom
    exact local_energy_eq_of_regularContact (presentations atom) epsilon state (contact atom)
  have copies : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
      ∀ slot : Fin 2,
        (state.1 ((original atom).bottomEdgeAtSlot slot)).2 =
          (state.1 ((original atom).topEdgeAtSlot slot)).2 := by
    intro atom kind slot
    have kindRead : data.incidence.atomKind atom = .O := kind
    have paired : (presentations atom).outgoingPhasePair state.1 =
        (presentations atom).incomingPhasePair state.1 := by
      simpa only [kindRead, definition73SerialOutput] using (contact atom).2.2
    fin_cases slot
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) paired).symm
    · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) paired).symm
  have flux := velocityBound d (fun edge => (state.1 edge).2) cutoff energy copies
  have sameEnds := bottom_ends M uniqueRoot connected hasAtom
  rw [← sameEnds] at flux
  change (∏ atom : data.incidence.Atom,
    ((1 : ℝ) + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
      B * Real.exp (gamma * (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) at flux
  rw [current] at allocated
  have nonnegativeInput : 0 ≤ Real.exp
      (Boltzmann.layerBeta parameters.L beta parameters.ell * ‖(fixed root).2‖ ^ 2) *
        |data.section14SubleadingInputQ tau f remainder V state| :=
    mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have first := mul_le_mul_of_nonneg_right flux nonnegativeInput
  have second := mul_le_mul_of_nonneg_left allocated (zero_le_one.trans one)
  exact first.trans (by simpa only [gamma, mul_assoc] using second)

end
end Boltzmann.Molecule.LabeledMolecule
