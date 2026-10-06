module

public import Boltzmann.HardSphere.Remark513Equation515ChartConjugation
public import Boltzmann.HardSphere.Remark513Equation532Definition511

/-!
# Normalized physical equation-(5.15) boundary

The active equation-(5.32)--(5.33) descent in Proposition 5.12 applies the
Penrose operator only to exact regular Definition-5.7 representatives whose
complete physical label set is normalized.  Its change of representative is
only an all-label-preserving physical labeled-molecule isomorphism.

This module records that weakest active recurrence covariance boundary.
Only source normalization is assumed; target normalization follows from
physical label preservation and is not an additional equation-(5.15)
premise.  The global carrier-exact equation (5.15) projects to this boundary,
so existing constructions remain usable.  A separate pairwise conjugation
lemma exposes the precise single covariance equality required to transport
the operator between selected normalized charts.

No recurrence theorem is changed here, and no covariance is asserted for
arbitrary one-layer molecules outside the exact regular domain.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Recurrence-local carrier covariance -/

/-- Equation (5.15) restricted to normalized exact regular representatives
and all-label-preserving physical carrier isomorphisms.

Target normalization is deliberately absent: a physical labeled-molecule
isomorphism preserves both the complete physical label set and the particle
line number, so it is derived when the charted consumer needs it. -/
def Definition57ExactFNormalizedPhysicalEquation515
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell) : Prop :=
  ∀ (source target : Definition57ExactF parameters ell s)
    (_sourceNormalized : Remark513NormalizedLabelSet source.1)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv (d := d) iso.dataIso)
        (penrose
          (definition57ExactFToOneLayerMolecule parameters ell s target)) =
      penrose
        (definition57ExactFToOneLayerMolecule parameters ell s source)

/-- The global carrier-exact equation (5.15) projects to the weakest
recurrence-local covariance boundary used by Proposition 5.12. -/
theorem definition57ExactFNormalizedPhysicalEquation515_of_carrierExact
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose) :
    Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose := by
  intro source target _sourceNormalized iso
  exact equation515
    (definition57ExactFToOneLayerMolecule parameters ell s source)
    (definition57ExactFToOneLayerMolecule parameters ell s target)
    (PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
      iso)

/-! ## Pairwise chart transport -/

/-- The normalized-chart conjugation square needs only the displayed
covariance equality for its single source-target pair.

Unlike the global chart-transport theorem, this statement does not quantify
over or assume covariance for any other molecules. -/
theorem definition57ChartedPenroseOperator_equation515_of_pair
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (source target : Definition57OneLayerMolecule ell)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pairCovariance :
      definition57ConjugateLinearOperator
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso)
          (penrose target) =
        penrose source)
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
  have internalCovariance := pairCovariance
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

end

end Boltzmann.HardSphere
