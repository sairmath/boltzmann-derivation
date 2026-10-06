module

public import Boltzmann.HardSphere.Proposition512Equation533Parameters
public import Boltzmann.HardSphere.Remark513Equation532PhysicalCovariance

/-!
# Density covariance for equation (5.33)

The equation-(5.32) density in Proposition 5.12 is the preceding discrete
truncated-correlation snapshot.  Its covariance under molecule-data
isomorphisms follows from ordinary permutation symmetry of the truncated
sector densities entering equation (4.17).

This file isolates that exact sector-level premise and proves the complete
implication.  A root permutation is extended by the identity on every tail
fiber, so each equation-(4.17) `lintegral` is unchanged pointwise; no
change-of-variables or hidden integrability premise is needed.  The resulting
correlation symmetry is converted through the existing finite-coordinate
and molecule-data-isomorphism covariance bridges.

At the first positive paper layer, the preceding layer is zero.  The ordered
truncated product is then the initial sector density, whose permutation
symmetry follows unconditionally from equation (1.7).  The final section
therefore constructs the required density covariance at that first layer
without a new dynamics-covariance premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped ENNReal

noncomputable section

/-! ## The exact sector-level premise -/

/-- Permutation symmetry of every particle-number sector at the preceding
truncated layer used by Proposition 5.12.

This is the precise dynamics-covariance input needed below.  It does not
assume finiteness of a molecule quotient or any symmetry of an error-sector
density. -/
def Definition533PreviousTruncatedSectorPermutationInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) : Prop :=
  ∀ N : ℕ,
    Boltzmann.Statistical.PermutationInvariant
      (definition48TruncatedPositiveSectorDensity
        (data.sector N) (data.initial N)
        (definition48PreviousLayerOfFin i))

/-! ## Root permutations inside equation (4.17) -/

/-- Extend a permutation of the first `s` coordinates by the identity on the
last `n` coordinates. -/
private def definition533RootPermutationExtension
    (s n : ℕ) (permutation : Equiv.Perm (Fin s)) :
    Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm |>.trans
    (permutation.sumCongr (Equiv.refl (Fin n))) |>.trans
    finSumFinEquiv

@[simp]
private theorem definition533RootPermutationExtension_castAdd
    (s n : ℕ) (permutation : Equiv.Perm (Fin s)) (root : Fin s) :
    definition533RootPermutationExtension s n permutation
        (Fin.castAdd n root) =
      Fin.castAdd n (permutation root) := by
  simp [definition533RootPermutationExtension]

@[simp]
private theorem definition533RootPermutationExtension_natAdd
    (s n : ℕ) (permutation : Equiv.Perm (Fin s)) (tail : Fin n) :
    definition533RootPermutationExtension s n permutation
        (Fin.natAdd s tail) =
      Fin.natAdd s tail := by
  simp [definition533RootPermutationExtension]

/-- Relabeling the root block before concatenating a tail is the same as
relabeling the complete configuration by the root permutation extended by
the identity on that tail. -/
private theorem definition533_appendConfiguration_relabelRoot
    {d s n : ℕ} (permutation : Equiv.Perm (Fin s))
    (z : Boltzmann.Configuration d s)
    (zTail : Boltzmann.Configuration d n) :
    Boltzmann.Statistical.appendConfiguration
        (Boltzmann.Statistical.relabelConfiguration permutation z) zTail =
      Boltzmann.Statistical.relabelConfiguration
        (definition533RootPermutationExtension s n permutation)
        (Boltzmann.Statistical.appendConfiguration z zTail) := by
  funext index
  refine Fin.addCases ?_ ?_ index
  · intro root
    simp
  · intro tail
    simp

/-! ## From sector symmetry to correlation symmetry -/

/-- Sector permutation symmetry makes the preceding-layer truncated
correlation invariant under every permutation of its retained coordinates.

For each tail size `n`, the root permutation is extended by the identity on
the tail.  The sector premise then identifies the two `lintegral` integrands
pointwise.  Consequently every factorial summand, the complete nonnegative
`tsum`, and its real realization are unchanged. -/
theorem definition48TruncatedCorrelation_previousLayer_permutationInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (s : ℕ) (permutation : Equiv.Perm (Fin s))
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelation data boundary analytic
        (definition48PreviousLayerOfFin i) s
        (Boltzmann.Statistical.relabelConfiguration permutation z) =
      definition48TruncatedCorrelation data boundary analytic
        (definition48PreviousLayerOfFin i) s z := by
  apply congrArg ENNReal.toReal
  apply congrArg
    (fun series : ℝ≥0∞ ↦
      Boltzmann.Statistical.correlationRescaling d parameters.epsilon s *
        series)
  apply tsum_congr
  intro n
  apply congrArg
    (fun tailIntegral : ℝ≥0∞ ↦
      Boltzmann.Statistical.inverseFactorial n * tailIntegral)
  apply lintegral_congr
  intro zTail
  rw [definition533_appendConfiguration_relabelRoot]
  exact sectorInvariant (s + n)
    (definition533RootPermutationExtension s n permutation)
    (Boltzmann.Statistical.appendConfiguration z zTail)

/-- The preceding equation-(5.32) density is permutation invariant whenever
all truncated sector densities at that layer are permutation invariant. -/
theorem definition533PreviousTruncatedDensity_permutationInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i) :
    Definition57RealDensityPermutationInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) := by
  intro particleNumber _time permutation z
  exact definition48TruncatedCorrelation_previousLayer_permutationInvariant
    data boundary analytic i sectorInvariant particleNumber permutation z

/-- The same preceding density commutes with every equivalence between finite
coordinate carriers. -/
theorem definition533PreviousTruncatedDensity_finEquivInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i) :
    Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) :=
  (definition57RealDensityFinEquivInvariant_iff_permutationInvariant _).2
    (definition533PreviousTruncatedDensity_permutationInvariant
      data boundary analytic i sectorInvariant)

/-- Sector permutation symmetry supplies exactly the molecule-data
isomorphism covariance required by the equation-(5.32) Definition-5.11
descent. -/
theorem definition533PreviousTruncatedDensity_moleculeDataIsoInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i) :
    Definition57RealDensityMoleculeDataIsoInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) :=
  definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant _
    (definition533PreviousTruncatedDensity_finEquivInvariant
      data boundary analytic i sectorInvariant)

/-! ## The unconditional first positive layer -/

/-- At the first positive paper layer, the preceding truncated sector density
is the equation-(1.7) initial density and is therefore permutation invariant.

The hypothesis `i.1 = 0` says that the zero-based positive-layer index `i`
represents paper layer `1`. -/
theorem
    Definition533PreviousTruncatedSectorPermutationInvariant.of_firstLayer
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (hi : i.1 = 0) :
    Definition533PreviousTruncatedSectorPermutationInvariant data i := by
  intro N
  have previous_eq_zero :
      definition48PreviousLayerOfFin i =
        (⟨0, Nat.zero_lt_succ parameters.L⟩ :
          Definition48LayerIndex parameters.L) := by
    apply Fin.ext
    exact hi
  unfold definition48TruncatedPositiveSectorDensity
  rw [previous_eq_zero, definition48ApplyOrderedLayers_zero,
    data.initial_eq_equation17 N]
  exact Boltzmann.Statistical.permutationInvariant_initialSectorDensity
    parameters.epsilon data.initialOneParticleDensity

/-- At paper layer `1`, the preceding equation-(5.32) density commutes with
every equivalence between finite coordinate carriers, with no additional
dynamics-covariance boundary. -/
theorem
    definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L) (hi : i.1 = 0) :
    Definition57RealDensityFinEquivInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) :=
  definition533PreviousTruncatedDensity_finEquivInvariant
    data boundary analytic i
      (Definition533PreviousTruncatedSectorPermutationInvariant.of_firstLayer
        data i hi)

/-- The preceding equation-(5.32) density at paper layer `1` has the required
molecule-data-isomorphism covariance with no additional dynamics-covariance
boundary. -/
theorem
    definition533PreviousTruncatedDensity_moleculeDataIsoInvariant_of_firstLayer
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (i : Fin parameters.L) (hi : i.1 = 0) :
    Definition57RealDensityMoleculeDataIsoInvariant
      (definition533PreviousTruncatedDensity data boundary analytic i) :=
  definition57RealDensityMoleculeDataIsoInvariant_of_finEquivInvariant _
    (definition533PreviousTruncatedDensity_finEquivInvariant_of_firstLayer
      data boundary analytic i hi)

end

end Boltzmann.HardSphere
