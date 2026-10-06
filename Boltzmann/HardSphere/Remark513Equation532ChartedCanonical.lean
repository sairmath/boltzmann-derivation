module

public import Boltzmann.HardSphere.Remark513Equation532ChartedCovariance

/-!
# Canonical-chart identity for chart-conjugated equation (5.32)

The chart-conjugated realization is a genuine change of coordinates, not a
new operator.  In the canonical internal line chart the coordinate change is
the identity, so the charted Penrose operator, its integrability predicate,
and its signed equation-(5.32) term reduce exactly to the pre-existing
canonical forms.

This identity is the baseline for migrating the physical-chart orbit and
Proposition-5.12 consumers.  It does not identify an arbitrary physical
`j |-> j - 1` chart with the canonical internal chart.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The chart-induced configuration equivalence from the canonical chart to
itself is the identity equivalence. -/
theorem MoleculeDataIso.refl_normalizedLineConfigurationEquiv_canonical
    (d : ℕ) (data : MoleculeData) :
    (MoleculeDataIso.refl data).normalizedLineConfigurationEquiv d
        (MoleculeDataIso.canonicalNormalizedLineLabeling data)
        (MoleculeDataIso.canonicalNormalizedLineLabeling data) =
      Equiv.refl (Boltzmann.Configuration d data.incidence.lineCount) := by
  apply Equiv.ext
  intro configuration
  funext index
  rfl

/-- Conjugating a carrier-exact Penrose operator into its canonical internal
line chart leaves the operator unchanged. -/
theorem definition57ChartedPenroseOperator_canonical
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell) :
    definition57ChartedPenroseOperator penrose M
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data) =
      penrose M := by
  unfold definition57ChartedPenroseOperator
  rw [MoleculeDataIso.refl_normalizedLineConfigurationEquiv_canonical]
  apply LinearMap.ext
  intro input
  funext configuration
  rfl

/-- In the canonical chart, charted and ordinary signed integrability are
equivalent definitionally after the identity conjugation is removed. -/
theorem definition57Equation532ChartedSignedIntegrable_canonical_iff
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth) (density : Definition57RealDensityEvolution d) :
    Definition57Equation532ChartedSignedIntegrable penrose M tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data) ↔
      Definition57Equation532SignedIntegrable penrose M tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data) := by
  unfold Definition57Equation532ChartedSignedIntegrable
  unfold Definition57Equation532SignedIntegrable
  rw [definition57ChartedPenroseOperator_canonical]

/-- The chart-conjugated signed equation-(5.32) term in the canonical chart
is exactly the ordinary canonical-chart term.  Both proof arguments remain
explicit, but neither definition depends on their proof identity. -/
theorem definition57Equation532ChartedSignedTerm_canonical
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (chartedIntegrable : Definition57Equation532ChartedSignedIntegrable
      penrose M tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data))
    (ordinaryIntegrable : Definition57Equation532SignedIntegrable
      penrose M tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data))
    (root : MoleculeRootConfiguration d M.molecule.data) :
    definition57Equation532ChartedSignedTerm penrose M epsilon tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data)
        chartedIntegrable root =
      definition57Equation532SignedTerm penrose M epsilon tau density
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data)
        ordinaryIntegrable root := by
  unfold definition57Equation532ChartedSignedTerm
  unfold definition57Equation532SignedTerm
  rw [definition57ChartedPenroseOperator_canonical]

end

end Boltzmann.HardSphere
