module

public import Boltzmann.HardSphere.Remark513Equation532PhysicalConfigurationEquiv
public import Boltzmann.HardSphere.Remark513Equation532PhysicalCovariance

/-!
# Equation (5.15) after changing normalized line charts

Carrier-exact equation (5.15) is stated in the canonical internal line
coordinates.  The paper-coordinate equation-(5.32) terms instead use a
selected normalized line chart, in particular the physical chart
`j |-> j - 1` from Remark 5.13.

This file conjugates every Penrose operator from the internal chart into an
arbitrary selected chart.  The charted family is covariant through the
chart-induced configuration equivalence without any raw-index compatibility
assumption.  The proof is a commuting-square calculation; it does not assert
that the chart-induced equivalence equals the internal one.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Conjugation algebra -/

/-- Successive coordinate changes compose in the same order as their
underlying equivalences. -/
theorem definition57ConjugateLinearOperator_trans
    {Source Middle Target : Type*}
    (outer : Middle ≃ Source) (inner : Target ≃ Middle)
    (operator : Definition57LinearOperator Target) :
    definition57ConjugateLinearOperator outer
        (definition57ConjugateLinearOperator inner operator) =
      definition57ConjugateLinearOperator (inner.trans outer) operator := by
  apply LinearMap.ext
  intro f
  funext sourceZ
  rfl

/-! ## A Penrose operator in a selected chart -/

/-- Conjugate one carrier-exact Penrose operator from the canonical internal
line chart into a selected normalized line chart. -/
def definition57ChartedPenroseOperator
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (labels : NormalizedLineLabeling M.molecule.data.incidence) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  definition57ConjugateLinearOperator
    ((MoleculeDataIso.refl M.molecule.data).normalizedLineConfigurationEquiv d
      labels (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data))
    (penrose M)

/-- Carrier-exact equation (5.15) remains exact after independently changing
the source and target to arbitrary normalized line charts.  The coordinate
map between the charted operators is the chart-induced map, not the internal
`lineFinEquiv` unless the separate compatibility criterion holds. -/
theorem definition57ChartedPenroseOperator_equation515
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceLabels :
      NormalizedLineLabeling source.molecule.data.incidence)
    (targetLabels :
      NormalizedLineLabeling target.molecule.data.incidence) :
    definition57ConjugateLinearOperator
        (relabeling.dataIso.normalizedLineConfigurationEquiv d
          sourceLabels targetLabels)
        (definition57ChartedPenroseOperator penrose target targetLabels) =
      definition57ChartedPenroseOperator penrose source sourceLabels := by
  let targetChart :=
    (MoleculeDataIso.refl target.molecule.data)
      |>.normalizedLineConfigurationEquiv d targetLabels
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          target.molecule.data)
  let sourceChart :=
    (MoleculeDataIso.refl source.molecule.data)
      |>.normalizedLineConfigurationEquiv d sourceLabels
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          source.molecule.data)
  let chartTransport :=
    relabeling.dataIso.normalizedLineConfigurationEquiv d
      sourceLabels targetLabels
  let internalTransport := relabeling.dataIso.configurationEquiv d
  have coordinateSquare : targetChart.trans chartTransport =
      internalTransport.trans sourceChart := by
    exact relabeling.dataIso.canonicalToNormalized_trans_normalized d
      sourceLabels targetLabels
  have internalCovariance := equation515 source target relabeling
  rw [definition57MoleculeDataIsoConfigurationEquiv_eq_canonical]
    at internalCovariance
  change definition57ConjugateLinearOperator chartTransport
      (definition57ConjugateLinearOperator targetChart (penrose target)) =
    definition57ConjugateLinearOperator sourceChart (penrose source)
  calc
    definition57ConjugateLinearOperator chartTransport
        (definition57ConjugateLinearOperator targetChart (penrose target)) =
      definition57ConjugateLinearOperator
        (targetChart.trans chartTransport) (penrose target) :=
          definition57ConjugateLinearOperator_trans chartTransport
            targetChart (penrose target)
    _ = definition57ConjugateLinearOperator
          (internalTransport.trans sourceChart) (penrose target) := by
        rw [coordinateSquare]
    _ = definition57ConjugateLinearOperator sourceChart
          (definition57ConjugateLinearOperator internalTransport
            (penrose target)) := by
        symm
        exact definition57ConjugateLinearOperator_trans sourceChart
          internalTransport (penrose target)
    _ = definition57ConjugateLinearOperator sourceChart (penrose source) := by
        rw [internalCovariance]

/-! ## Physical normalized charts -/

/-- For normalized physical representatives, the charted equation-(5.15)
coordinate map acts by the value-preserving finite-count cast.  No equality
between that cast and the internal `lineFinEquiv` is required. -/
theorem definition57ChartedPenroseOperator_physicalIso
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (source target : Definition57OneLayerMolecule ell)
    (iso : PhysicalLabeledMoleculeIso source.molecule target.molecule)
    (sourceNormalized : Remark513NormalizedLabelSet source.molecule)
    (targetNormalized : Remark513NormalizedLabelSet target.molecule) :
    definition57ConjugateLinearOperator
        (iso.dataIso.normalizedLineConfigurationEquiv d
          (remark513PhysicalNormalizedLineLabeling
            source.molecule sourceNormalized)
          (remark513PhysicalNormalizedLineLabeling
            target.molecule targetNormalized))
        (definition57ChartedPenroseOperator penrose target
          (remark513PhysicalNormalizedLineLabeling
            target.molecule targetNormalized)) =
      definition57ChartedPenroseOperator penrose source
        (remark513PhysicalNormalizedLineLabeling
          source.molecule sourceNormalized) :=
  definition57ChartedPenroseOperator_equation515 equation515 source target
    (PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
      iso)
    (remark513PhysicalNormalizedLineLabeling source.molecule sourceNormalized)
    (remark513PhysicalNormalizedLineLabeling target.molecule targetNormalized)

end

end Boltzmann.HardSphere
