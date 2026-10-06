module

public import Boltzmann.Estimates.ActualProposition98RealScale
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# The original P9.8 common prefactor on its genuine scheduled joint source

The complete original real-scale prefactor is consumed, not re-proved.
Its local energy and O-copy hypotheses are supplied internally by the
actual scheduled regular joint measure on the SAME original incidence,
ordered presentations, all-edge phases and clocks. The velocity cutoff
remains exactly the original logarithmic support condition.

ONE B is chosen before the schedule and any test or source assignment.
Its entire family of original projected-clock inequalities is retained.
The statement is not the old single-parent descendant estimate: original
multilayer clauses (1a)/(1c), rho and all omitted-clock sets stay in scope.

This is actual source-AE product domination, not flux deweighting, an
unweighted angular AE assertion, a factorization of the continuation, or
a completed (9.68)/(9.74) application. No extra flux is inserted into the
already flux-weighted original source. Fixed and empty edges are retained.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSourceGaussianPrefactor

open Classical MeasureTheory Section10
open scoped ENNReal BigOperators

noncomputable section

/-- Original regular-source contact supplies (9.83) inside the full real-scale
P9.8 producer. Its SAME uniform B controls both the actual source product and
every literal projected-clock domain, with no supplied conservation/copy law. -/
theorem original_real_scale_source_common_prefactor
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          M.data.layers.bounds.ellLo = 1 → M.data.layers.bounds.ellHi = ell.1 →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (component : M.data.ExactLayerComponent layer),
            (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
              (Gamma : ℤ)) →
          M.data.ExactDefinition320ClauseC M.wellFormed →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ schedule : M.data.incidence.Definition73AtomLinearization,
                ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure
                    (d := d) presentations scales.epsilon,
                  (∀ edge : M.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                  (∏ atom : M.data.incidence.Atom,
                    (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
                      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
                    B * Real.exp (gamma *
                      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ∧
              ∀ omitted : Finset M.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  M.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                      (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have original := ActualProposition98RealScale.original_real_scale_common_prefactor
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, velocityBound, clockBound⟩ :=
    prefactors scales dimensionEq layersEq positive small ell M lowest highest
      crossings componentClusters clusterParticles clusterRecollisions clauseC
      presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, clockBound⟩
  intro schedule
  filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
    schedule M.wellFormed.linePathWellFormed presentations scales.epsilon,
    schedule.ae_definition73ScheduledRegularJointMeasure_contact
      M.wellFormed.linePathWellFormed presentations scales.epsilon] with state energy contact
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

end Boltzmann.Molecule.ActualSourceGaussianPrefactor
