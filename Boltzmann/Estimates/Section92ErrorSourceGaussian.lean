module

public import Boltzmann.Estimates.Section92ErrorProposition98
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# P9.8 on the genuine bounded error source

The error-family factory chooses one B before the schedule and source state.
The scheduled regular source itself supplies energy conservation and O-slot
copying. Every projected-clock inequality uses this identical B. No volume-AE
assertion is restricted to a copied diagonal, and no extra flux is inserted.

This is the source application of fixed-width P9.8. It neither removes the
normal-three density factors nor proves the joint reordering (9.66), the
velocity-image volume step (9.75), or a uniform-in-final-time leaf rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ErrorSourceGaussian

open Classical MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

/-- Actual regular contact supplies the hypotheses of P9.8 on this same
bounded error source; the full family of clock bounds retains the same B. -/
theorem boundedError_fixedWidth_source_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ schedule : source.molecule.data.incidence.Definition73AtomLinearization,
                ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
                    (d := d) presentations parameters.epsilon,
                  (∀ edge : source.molecule.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                  (∏ atom : source.molecule.data.incidence.Atom,
                    (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
                    B * Real.exp (gamma *
                      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                        ‖(state.1 edge).2‖ ^ 2)) ∧
              ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have original := Section92ErrorProposition98.boundedError_fixedWidth_common_prefactor
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member
    presentations gamma gammaLower gammaUpper
  obtain ⟨B, bOne, velocityBound, clockBound⟩ :=
    prefactors parameters dimensionEq layersEq gammaEq small ell source member
      presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, clockBound⟩
  intro schedule
  filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
    schedule source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon,
    schedule.ae_definition73ScheduledRegularJointMeasure_contact
      source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon]
    with state energy contact
  intro cutoff
  apply velocityBound (fun edge => (state.1 edge).2) cutoff energy
  intro atom kind slot
  have copies : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [kind, definition73SerialOutput] using (contact atom).2.2
  fin_cases slot
  · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies).symm
  · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies).symm

end

end Boltzmann.Estimates.Section92ErrorSourceGaussian
