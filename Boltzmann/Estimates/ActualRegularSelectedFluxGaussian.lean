module

public import Boltzmann.Estimates.ActualProposition98RealScale
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# Pointwise supported selected-flux Gaussian with the original P9.8 constant

The original real-scale common prefactor is consumed on an arbitrary
all-edge state with regular contact and the original all-edge cutoff.
Literal regular contact supplies local energy and O-copy identities;
its radial equation supplies the unit normal for each selected flux.
ONE B is chosen before states and selected finite sets, and the SAME
complete omitted-clock family is preserved unchanged.

This pointwise bound can be used inside the supported unweighted retained
word. It transfers no weighted-source AE claim to another measure, and
does not assume a source identity, support law, density positivity or
finite mass. It does not reorder kept kernels or identify remainder R.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRegularSelectedFluxGaussian

open Classical MeasureTheory Section10
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

private theorem selected_flux_le_full_speed
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (selected : Finset M.Atom) :
    (∏ atom ∈ selected, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)) ≤
      ENNReal.ofReal (∏ atom : M.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) := by
  let speed : M.Atom → ℝ := fun atom =>
    1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖
  have one_le_speed (atom : M.Atom) : 1 ≤ speed atom := by
    dsimp only [speed]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have localBound (atom : M.Atom) :
      definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1) ≤
        ENNReal.ofReal (speed atom) := by
    let input : ℝ × (PhasePoint d × PhasePoint d) :=
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
    have radius : ‖input.2.1.1 - input.2.2.1 +
        input.1 • (input.2.1.2 - input.2.2.2)‖ = epsilon := (regular atom).2.1
    have unit := norm_definition73ContactNormal hepsilon input radius
    have innerBound :
        |⟪input.2.1.2 - input.2.2.2, definition73ContactNormal epsilon input⟫_ℝ| ≤
          ‖input.2.1.2 - input.2.2.2‖ := by
      simpa only [unit, mul_one] using
        abs_real_inner_le_norm (input.2.1.2 - input.2.2.2)
          (definition73ContactNormal epsilon input)
    have negativeBound :
        -min (⟪input.2.1.2 - input.2.2.2,
          definition73ContactNormal epsilon input⟫_ℝ) 0 ≤
          ‖input.2.1.2 - input.2.2.2‖ := by
      rw [← max_neg_neg, neg_zero]
      exact max_le ((neg_le_abs _).trans innerBound) (norm_nonneg _)
    change ENNReal.ofReal (-min (⟪input.2.1.2 - input.2.2.2,
      definition73ContactNormal epsilon input⟫_ℝ) 0) ≤
        ENNReal.ofReal (1 + ‖input.2.1.2 - input.2.2.2‖)
    exact ENNReal.ofReal_le_ofReal
      (negativeBound.trans (le_add_of_nonneg_left zero_le_one))
  calc
    (∏ atom ∈ selected, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) ≤
        ∏ atom ∈ selected, ENNReal.ofReal (speed atom) :=
      Finset.prod_le_prod (fun atom _ => localBound atom)
    _ = ENNReal.ofReal (∏ atom ∈ selected, speed atom) :=
      (ENNReal.ofReal_prod_of_nonneg
        (fun atom _ => zero_le_one.trans (one_le_speed atom))).symm
    _ ≤ ENNReal.ofReal (∏ atom : M.Atom, speed atom) :=
      ENNReal.ofReal_le_ofReal
        (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ selected)
          (fun atom _ => zero_le_one.trans (one_le_speed atom))
          (fun atom _ _ => one_le_speed atom))

/-- The SAME full real-scale P9.8 B and clock estimates, with the selected
Gaussian inequality pointwise on original regular-contact states and the
original logarithmic all-edge cutoff. No source or AE premise is used. -/
theorem original_real_scale_regular_selected_flux_gaussian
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
              (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
                (∀ atom : M.data.incidence.Atom,
                  state ∈ (presentations atom).definition73RegularContactStateSet
                    scales.epsilon) →
                  (∀ edge : M.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                  ∀ selected : Finset M.data.incidence.Atom,
                    (∏ atom ∈ selected, definition73IncomingFlux scales.epsilon
                      (state.2 atom, (presentations atom).incomingPhasePair state.1)) *
                      ENNReal.ofReal (Real.exp (-2 * gamma *
                        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤
                    ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma *
                      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) ∧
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
  intro state regular cutoff selected
  have bound :
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
        B * Real.exp (gamma *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
    apply velocityBound (fun edge => (state.1 edge).2) cutoff
    · intro atom
      exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact
        (presentations atom) scales.epsilon state (regular atom)
    · intro atom kind slot
      have copies : (presentations atom).outgoingPhasePair state.1 =
          (presentations atom).incomingPhasePair state.1 := by
        simpa only [kind, definition73SerialOutput] using (regular atom).2.2
      fin_cases slot
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies).symm
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies).symm
  let energy : ℝ :=
    ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  have selectedBound :
      (∏ atom ∈ selected, definition73IncomingFlux scales.epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) ≤
      ENNReal.ofReal (B * Real.exp (gamma * energy)) :=
    (selected_flux_le_full_speed presentations scales.epsilon positive
      state regular selected).trans (ENNReal.ofReal_le_ofReal bound)
  have scalar : (B * Real.exp (gamma * energy)) * Real.exp (-2 * gamma * energy) =
      B * Real.exp (-gamma * energy) := by
    rw [mul_assoc, ← Real.exp_add]
    have exponent : gamma * energy + (-2 * gamma * energy) = -gamma * energy := by ring
    rw [exponent]
  calc
    (∏ atom ∈ selected, definition73IncomingFlux scales.epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) *
        ENNReal.ofReal (Real.exp (-2 * gamma * energy)) ≤
        ENNReal.ofReal (B * Real.exp (gamma * energy)) *
          ENNReal.ofReal (Real.exp (-2 * gamma * energy)) :=
      mul_le_mul_left selectedBound _
    _ = ENNReal.ofReal ((B * Real.exp (gamma * energy)) *
        Real.exp (-2 * gamma * energy)) :=
      (ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans bOne) (Real.exp_nonneg _))).symm
    _ = ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy)) := by
      rw [scalar, ENNReal.ofReal_mul (zero_le_one.trans bOne)]

end

end Boltzmann.Molecule.ActualRegularSelectedFluxGaussian
