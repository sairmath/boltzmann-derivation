module

public import Boltzmann.HardSphere.Proposition512Equation533DensityCovariance
public import Boltzmann.HardSphere.Proposition512Equation536CurrentLayerBridge

/-!
# Transport naturality for the equation-(5.33) density

The preceding truncated density in Proposition 5.12 is permutation invariant
at every layer once each selected truncated point map commutes with particle
relabeling.  This file records that exact dynamical premise and propagates it
through the nonnegative fiber-sum operator and the ordered product in equation
(4.14).

No equivariance of an arbitrary selected modified-dynamics realization is
asserted.  Such equivariance requires a compatible choice of trajectories (or
an existence-and-uniqueness theorem for the governing dynamics) and remains an
explicit field below.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Statistical
open scoped NNReal

noncomputable section

/-! ## Relabeling one modified-flow fiber -/

/-- Particle relabeling as a plain configuration equivalence.  Its forward
map is definitionally the relabeling used in permutation invariance. -/
def definition48ConfigurationRelabelEquiv
    {d N : ℕ} (permutation : Equiv.Perm (Fin N)) :
    Boltzmann.Configuration d N ≃ Boltzmann.Configuration d N where
  toFun := relabelConfiguration permutation
  invFun := relabelConfiguration permutation.symm
  left_inv := relabelConfiguration_symm permutation
  right_inv := by
    intro configuration
    exact relabelConfiguration_symm permutation.symm configuration

@[simp]
theorem definition48ConfigurationRelabelEquiv_apply
    {d N : ℕ} (permutation : Equiv.Perm (Fin N))
    (configuration : Boltzmann.Configuration d N) :
    definition48ConfigurationRelabelEquiv permutation configuration =
      relabelConfiguration permutation configuration :=
  rfl

/-- A selected modified flow commutes with particle relabeling at one fixed
time.  This is the minimal point-map premise needed to transport the
equation-(3.4) fiber sum at that time. -/
def ModifiedDynamicsPermutationEquivarianceAt
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0) :
    Prop :=
  ∀ (permutation : Equiv.Perm (Fin N))
    (initial : Boltzmann.Configuration d N),
    modifiedFlowMap realization t
        (relabelConfiguration permutation initial) =
      relabelConfiguration permutation
        (modifiedFlowMap realization t initial)

/-- All-time permutation equivariance of one selected modified flow.  The
ordered equation-(4.14) product below uses only its fixed-step specialization
at `tau`; this stronger interface is retained as a reusable convenience. -/
structure ModifiedDynamicsPermutationEquivariance
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) : Prop where
  flow_relabel :
    ∀ (t : ℝ≥0) (permutation : Equiv.Perm (Fin N))
      (initial : Boltzmann.Configuration d N),
      modifiedFlowMap realization t
          (relabelConfiguration permutation initial) =
        relabelConfiguration permutation
          (modifiedFlowMap realization t initial)

/-- Specialize all-time selected-flow equivariance to one time. -/
theorem ModifiedDynamicsPermutationEquivariance.atTime
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {realization : ModifiedDynamicsRealization epsilon Pro}
    (equivariance : ModifiedDynamicsPermutationEquivariance realization)
    (t : ℝ≥0) :
    ModifiedDynamicsPermutationEquivarianceAt realization t :=
  equivariance.flow_relabel t

/-- Particle relabeling gives an exact equivalence between the corresponding
fibers of an equivariant modified flow. -/
def modifiedFlowPreimageRelabelEquiv
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0)
    (equivariance : ModifiedDynamicsPermutationEquivarianceAt realization t)
    (permutation : Equiv.Perm (Fin N))
    (output : Boltzmann.Configuration d N) :
    ModifiedFlowPreimage realization t output ≃
      ModifiedFlowPreimage realization t
        (relabelConfiguration permutation output) :=
  definition512FlowPreimageEquiv
    (definition48ConfigurationRelabelEquiv permutation)
    (modifiedFlowMap realization t) (modifiedFlowMap realization t)
    (fun initial ↦ (equivariance permutation initial).symm)
    output

@[simp]
theorem modifiedFlowPreimageRelabelEquiv_apply_val
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0)
    (equivariance : ModifiedDynamicsPermutationEquivarianceAt realization t)
    (permutation : Equiv.Perm (Fin N))
    (output : Boltzmann.Configuration d N)
    (input : ModifiedFlowPreimage realization t output) :
    (modifiedFlowPreimageRelabelEquiv realization t equivariance permutation
        output input).1 =
      relabelConfiguration permutation input.1 :=
  rfl

/-- The equation-(3.4) nonnegative fiber-sum operator sends a symmetric
density to a symmetric density whenever its selected point map is equivariant.
No summability premise is required for an `ENNReal` sum. -/
theorem modifiedFlowOperatorENNReal_permutationInvariant
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (t : ℝ≥0)
    (equivariance : ModifiedDynamicsPermutationEquivarianceAt realization t)
    (density : ConfigurationDensity d N)
    (densityInvariant : PermutationInvariant density) :
    PermutationInvariant
      (modifiedFlowOperatorENNReal realization t density) := by
  intro permutation output
  rw [modifiedFlowOperatorENNReal_eq_tsum,
    modifiedFlowOperatorENNReal_eq_tsum]
  let reindex := modifiedFlowPreimageRelabelEquiv realization t equivariance
    permutation output
  calc
    (∑' input : ModifiedFlowPreimage realization t
          (relabelConfiguration permutation output), density input.1) =
        ∑' input : ModifiedFlowPreimage realization t output,
          density (relabelConfiguration permutation input.1) := by
      simpa [reindex] using
        (reindex.tsum_eq
          (fun input : ModifiedFlowPreimage realization t
            (relabelConfiguration permutation output) ↦ density input.1)).symm
    _ = ∑' input : ModifiedFlowPreimage realization t output,
          density input.1 := by
      apply tsum_congr
      intro input
      exact densityInvariant permutation input.1

/-! ## Symmetry through equation (4.14) -/

/-- Every selected truncated realization in one sector is permutation
equivariant. -/
structure Definition48TruncatedDynamicsPermutationEquivariance
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters) : Prop where
  truncated : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    ModifiedDynamicsPermutationEquivarianceAt
      (dynamics.truncated ell) parameters.tau

/-- All-time equivariance of every selected layer supplies the minimal
fixed-step boundary used by equation (4.14). -/
theorem Definition48TruncatedDynamicsPermutationEquivariance.of_allTime
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (equivariance : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      ModifiedDynamicsPermutationEquivariance (dynamics.truncated ell)) :
    Definition48TruncatedDynamicsPermutationEquivariance dynamics where
  truncated ell := (equivariance ell).atTime parameters.tau

/-- One truncated positive transport preserves particle-permutation
invariance under the exact selected-flow equivariance premise. -/
theorem Definition48SectorDynamics.truncatedPositiveTransport_permutationInvariant
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (equivariance :
      Definition48TruncatedDynamicsPermutationEquivariance dynamics)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : ConfigurationDensity d N)
    (densityInvariant : PermutationInvariant density) :
    PermutationInvariant
      (dynamics.truncatedPositiveTransport ell density) :=
  modifiedFlowOperatorENNReal_permutationInvariant
    (dynamics.truncated ell) parameters.tau (equivariance.truncated ell)
    density densityInvariant

/-- A property preserved by every positive-layer operator is preserved by the
recursive ordered product through any natural layer bound. -/
theorem definition48ApplyOrderedLayersAux_preserves
    {L : ℕ} {D : Type*} (property : D → Prop)
    (operator : Definition48PositiveLayerIndex L → D → D)
    (preserves : ∀ ell input, property input → property (operator ell input))
    (n : ℕ) (hn : n ≤ L) (input : D) (hinput : property input) :
    property (definition48ApplyOrderedLayersAux operator n hn input) := by
  induction n with
  | zero => exact hinput
  | succ n ih =>
      exact preserves _ _ (ih ((Nat.le_succ n).trans hn))

/-- The ordered layer product preserves any property preserved by every
individual layer operator. -/
theorem definition48ApplyOrderedLayers_preserves
    {L : ℕ} {D : Type*} (property : D → Prop)
    (operator : Definition48PositiveLayerIndex L → D → D)
    (preserves : ∀ ell input, property input → property (operator ell input))
    (ell : Definition48LayerIndex L) (input : D)
    (hinput : property input) :
    property (definition48ApplyOrderedLayers operator ell input) :=
  definition48ApplyOrderedLayersAux_preserves property operator preserves
    ell.1 (Nat.le_of_lt_succ ell.isLt) input hinput

/-- Selected truncated-flow equivariance in every grand-canonical sector. -/
structure Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) : Prop where
  sector : ∀ N : ℕ,
    Definition48TruncatedDynamicsPermutationEquivariance (data.sector N)

/-- Equivariance of every selected truncated layer propagates the symmetric
equation-(1.7) initial sector density to every equation-(4.14) layer. -/
theorem definition48TruncatedPositiveSectorDensity_permutationInvariant
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (equivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data)
    (ell : Definition48LayerIndex parameters.L) :
    PermutationInvariant
      (definition48TruncatedPositiveSectorDensity
        (data.sector N) (data.initial N) ell) := by
  unfold definition48TruncatedPositiveSectorDensity
  apply definition48ApplyOrderedLayers_preserves PermutationInvariant
  · intro layer density densityInvariant
    exact (data.sector N).truncatedPositiveTransport_permutationInvariant
      (equivariance.sector N) layer density densityInvariant
  · rw [data.initial_eq_equation17 N]
    exact permutationInvariant_initialSectorDensity parameters.epsilon
      data.initialOneParticleDensity

/-- The layerwise selected-flow equivariance boundary supplies the exact
preceding-sector symmetry consumed by Proposition 5.12 for every layer. -/
theorem
    Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance.previousTruncatedSectorPermutationInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (equivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data)
    (i : Fin parameters.L) :
    Definition533PreviousTruncatedSectorPermutationInvariant data i := by
  intro N
  exact definition48TruncatedPositiveSectorDensity_permutationInvariant
    (N := N) data equivariance (definition48PreviousLayerOfFin i)

/-- Selected-flow permutation equivariance makes the preceding density
commute with every equivalence between finite coordinate carriers at every
positive layer. -/
theorem
    Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance.previousTruncatedDensity_finEquivInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (equivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data)
    (i : Fin parameters.L) :
    Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) :=
  definition533PreviousTruncatedDensity_finEquivInvariant
    data boundary analytic i
      (equivariance.previousTruncatedSectorPermutationInvariant data i)

/-- Consequently, selected-flow permutation equivariance constructs the
molecule-data covariance field required by the equation-(5.32) class descent
at every positive layer. -/
theorem
    Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance.previousTruncatedDensity_moleculeDataIsoInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (equivariance :
      Definition48GrandCanonicalTruncatedDynamicsPermutationEquivariance data)
    (i : Fin parameters.L) :
    Definition57RealDensityMoleculeDataIsoInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) :=
  definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant _
    (equivariance.previousTruncatedDensity_finEquivInvariant
      data boundary analytic i)

end

end Boltzmann.HardSphere
