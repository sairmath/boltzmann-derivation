module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalDockingWitness
public import Boltzmann.HardSphere.ExactPenroseEquation510PermutedCoherence
public import Boltzmann.HardSphere.PenroseOperatorBridge

/-!
# The fixed-N bounded molecule domain

At fixed ambient particle number `N`, the paper uses only molecules whose
literal particle-label set satisfies `p(M) subset [N]`.  In the implemented
one-based convention this is exactly
`M.molecule.labels.labelSet subset Finset.Icc 1 N`.

The earlier uniform equation-(5.10) family quantifies over every
`Definition57OneLayerMolecule ell`, whose labels are arbitrary injective
natural numbers.  Consequently that fixed-`N` family is empty on every
nontrivial one-layer domain: shifting the labels of one molecule with a line
beyond `N` produces a member for which no exact ambient realization can
exist.  This is a domain defect, not an additional paper premise.

This module introduces the paper-correct bounded subtype and the corresponding
uniform boundary, relabeling, canonical-witness, permuted-coherence, Penrose
family, and equation-(5.15) interfaces.  It does not yet migrate the
factorized equation-(5.29) wiring to the bounded domain.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ}

/-! ## The paper-literal fixed-N domain -/

/-- The paper condition `p(M) subset [N]`, expressed by the literal set of
particle labels and the implemented one-based ambient range. -/
def Definition57LabelsInAmbientRange
    (N : ℕ) (M : Definition57OneLayerMolecule ell) : Prop :=
  M.molecule.labels.labelSet ⊆ Finset.Icc 1 N

/-- Literal label-set containment is equivalent to the pointwise label bound
used by the earlier canonical ambient-realization constructor. -/
theorem definition57LabelsInAmbientRange_iff_pointwise
    (M : Definition57OneLayerMolecule ell) :
    Definition57LabelsInAmbientRange N M ↔
      ∀ line : M.molecule.data.incidence.Line,
        M.molecule.labels line ∈ Finset.Icc 1 N := by
  constructor
  · intro bounded line
    apply bounded
    exact (M.molecule.labels.mem_labelSet
      (M.molecule.labels line)).2 ⟨line, rfl⟩
  · intro bounded label hlabel
    obtain ⟨line, rfl⟩ :=
      (M.molecule.labels.mem_labelSet label).1 hlabel
    exact bounded line

/-- A molecule admits an exact realization by a subset of the fixed ambient
one-based labels `[N]` if and only if its literal label set lies in `[N]`.
Thus boundedness is both necessary and sufficient, rather than a convenience
of the canonical construction. -/
theorem definition57ExactAmbientRealization_nonempty_iff_labelsInAmbientRange
    (M : Definition57OneLayerMolecule ell) :
    Nonempty (Definition57ExactAmbientRealization N M) ↔
      Definition57LabelsInAmbientRange N M := by
  constructor
  · rintro ⟨ambient⟩
    rw [definition57LabelsInAmbientRange_iff_pointwise]
    intro line
    rw [← ambient.label_eq line]
    exact (ambient.lineLabelEquiv line).1.2
  · intro bounded
    rw [definition57LabelsInAmbientRange_iff_pointwise] at bounded
    exact ⟨definition57ExactCanonicalAmbientRealization M
      bounded M.molecule.labels.injective⟩

/-! ## Failure of the old all-molecule fixed-N domain -/

private def definition57ShiftLineLabels
    {data : MoleculeData} (labels : LineLabeling data.incidence ℕ)
    (shift : ℕ) : LineLabeling data.incidence ℕ where
  toEmbedding :=
    { toFun := fun line => labels line + shift
      inj' := fun _ _ equality =>
        labels.injective (Nat.add_right_cancel equality) }

private def definition57ShiftOneLayerMoleculeLabels
    (M : Definition57OneLayerMolecule ell) (shift : ℕ) :
    Definition57OneLayerMolecule ell where
  molecule :=
    { M.molecule with
      labels := definition57ShiftLineLabels M.molecule.labels shift }
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq

/-- If the one-layer domain contains one molecule with a particle line, no
fixed finite ambient range can contain the labels of every one-layer
molecule.  The counterexample keeps all molecule data and shifts every label
by `N + 1`. -/
theorem definition57_not_forall_labelsInAmbientRange_of_line
    (M : Definition57OneLayerMolecule ell)
    (line : M.molecule.data.incidence.Line) :
    ¬ ∀ X : Definition57OneLayerMolecule ell,
      Definition57LabelsInAmbientRange N X := by
  intro globalBounds
  let shifted := definition57ShiftOneLayerMoleculeLabels M (N + 1)
  have pointwise :=
    (definition57LabelsInAmbientRange_iff_pointwise shifted).1
      (globalBounds shifted)
  have upper := (Finset.mem_Icc.mp (pointwise line)).2
  change M.molecule.labels line + (N + 1) ≤ N at upper
  omega

/-- On any nontrivial one-layer domain, the old fixed-`N` uniform boundary
family is empty.  Each boundary would provide an ambient realization, while
the shifted-label molecule cannot admit one. -/
theorem
    definition57ExactEquation510UniformCarrierBoundaryFamily_isEmpty_of_line
    (M : Definition57OneLayerMolecule ell)
    (line : M.molecule.data.incidence.Line) :
    IsEmpty (Definition57ExactEquation510UniformCarrierBoundaryFamily
      N ell) :=
  ⟨fun family =>
    definition57_not_forall_labelsInAmbientRange_of_line M line
      (fun X =>
        (definition57ExactAmbientRealization_nonempty_iff_labelsInAmbientRange
          X).1 ⟨(family X).ambient⟩)⟩

/-! ## Bounded molecule, relabeling, and carrier-boundary families -/

/-- A one-layer molecule in the fixed ambient particle domain: its literal
particle-label set is a subset of the paper's `[N]`. -/
def Definition57BoundedOneLayerMolecule (N ell : ℕ) :=
  { M : Definition57OneLayerMolecule ell //
    Definition57LabelsInAmbientRange N M }

/-- An order-preserving non-root relabeling between two members of the same
fixed-`N` bounded molecule domain. -/
abbrev Definition57BoundedOrderPreservingNonrootRelabeling
    (source target : Definition57BoundedOneLayerMolecule N ell) :=
  Definition57OrderPreservingNonrootRelabeling
    source.1.molecule target.1.molecule

/-- One certified equation-(5.10) carrier boundary for every one-layer
molecule whose particle labels actually lie in the fixed ambient `[N]`. -/
def Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
    (N ell : ℕ) : Type :=
  ∀ M : Definition57BoundedOneLayerMolecule N ell,
    Definition57ExactEquation510CarrierBoundary N ell M.1

/-- The canonical bounded uniform family.  Label containment is stored by the
bounded molecule, and injectivity is intrinsic to its `LineLabeling`; the only
input is the selected all-O deletion for each bounded molecule. -/
noncomputable def definition57ExactCanonicalBoundedUniformCarrierBoundaryFamily
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data) :
    Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily N ell :=
  fun M =>
    definition57ExactCanonicalCarrierBoundary_of_labels M.1
      (globalDeletion M)
      ((definition57LabelsInAmbientRange_iff_pointwise M.1).1 M.2)
      M.1.molecule.labels.injective

/-! ## Endpoint-local canonical normal-form witnesses -/

/-- The canonical docking witness for two selected endpoint deletions.  This
form does not demand deletion data for molecules outside the chosen domain. -/
structure Definition57ExactCanonicalDockingWitnessAt
    {source target : Definition57OneLayerMolecule ell}
    (sourceDeletion : AllODeletedCMolecule source.molecule.data)
    (targetDeletion : AllODeletedCMolecule target.molecule.data)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) where
  normalForm : AllODeletionIsoNormalFormWitness relabeling.dataIso
    sourceDeletion.deletion targetDeletion.deletion

/-- The global all-O normal-form criterion selects the endpoint-local
canonical docking witness for any two chosen deletions. -/
noncomputable def
    definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    (criterion : AllODeletionIsoNormalFormCriterion)
    {source target : Definition57OneLayerMolecule ell}
    (sourceDeletion : AllODeletedCMolecule source.molecule.data)
    (targetDeletion : AllODeletedCMolecule target.molecule.data)
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
    Definition57ExactCanonicalDockingWitnessAt
      sourceDeletion targetDeletion relabeling :=
  { normalForm := Classical.choice
      (criterion relabeling.dataIso
        sourceDeletion.deletion targetDeletion.deletion) }

/-- Pointwise criterion selection gives endpoint-local canonical witnesses
for every relabeling inside the bounded molecule domain. -/
noncomputable def
    definition57ExactCanonicalBoundedDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
    (criterion : AllODeletionIsoNormalFormCriterion)
    (globalDeletion : ∀ M : Definition57BoundedOneLayerMolecule N ell,
      AllODeletedCMolecule M.1.molecule.data) :
    ∀ (source target : Definition57BoundedOneLayerMolecule N ell)
      (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
        source target),
      Definition57ExactCanonicalDockingWitnessAt
        (globalDeletion source) (globalDeletion target) relabeling :=
  fun source target relabeling =>
    definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
      criterion (globalDeletion source) (globalDeletion target) relabeling

/-! ## Bounded carrier-exact equation (5.15) -/

/-- A carrier-exact Penrose operator family indexed by the fixed-`N` bounded
one-layer molecule domain. -/
abbrev Definition57BoundedCarrierExactPenroseFamily
    (d N ell : ℕ) :=
  (M : Definition57BoundedOneLayerMolecule N ell) →
    Definition57LinearOperator
      (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount)

/-- Carrier-exact equation (5.15) on the paper-correct fixed-`N` domain.
Covariance is required only between bounded molecules related by an
order-preserving non-root relabeling. -/
def Definition57BoundedEquation515CarrierExact
    (d N ell : ℕ)
    (penrose : Definition57BoundedCarrierExactPenroseFamily d N ell) : Prop :=
  ∀ (source target : Definition57BoundedOneLayerMolecule N ell)
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target),
    definition57ConjugateLinearOperator
        (definition57MoleculeDataIsoConfigurationEquiv relabeling.dataIso)
        (penrose target) =
      penrose source

/-! ## Bounded permuted ambient coherence -/

variable {d : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

/-- Permutation-conjugated ambient coherence on the fixed-`N` bounded
molecule domain.  The three clauses are the same cluster, joined-pair, and
order-event clauses as the earlier interface, but every source and target now
satisfies the paper's required `p(M) subset [N]` condition. -/
structure Definition57ExactEquation510BoundedPermutedAmbientCoherenceBoundary
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule)
    (family :
      Definition57ExactEquation510BoundedUniformCarrierBoundaryFamily
        N ell) : Prop where
  cluster_event_iff : ∀
    {source target : Definition57BoundedOneLayerMolecule N ell}
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (cluster : Definition57ExactCluster source.1.molecule)
    (z0 : Definition51FullConfiguration d N),
    Definition53TruncatedMoleculeEvent truncated
        ((family target).clusters.molecule
          (definition57ExactEquation510UniformClusterEquiv
            relabeling cluster)) z0 ↔
      Definition53TruncatedMoleculeEvent truncated
        ((family source).clusters.molecule cluster)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0)
  pair_event_iff : ∀
    {source target : Definition57BoundedOneLayerMolecule N ell}
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (pair : Definition57ExactJoinedClusterEdgePair source.1)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactJoinedPairInteractionEvent truncated target.1
        (family target) z0
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair) ↔
      Definition57ExactJoinedPairInteractionEvent truncated source.1
        (family source)
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0) pair
  order_event_iff : ∀
    {source target : Definition57BoundedOneLayerMolecule N ell}
    (relabeling : Definition57BoundedOrderPreservingNonrootRelabeling
      source target)
    (z0 : Definition51FullConfiguration d N),
    Definition57ExactCertifiedOverlapOrderEvent truncated target.1
        (family target).ambient z0 ↔
      Definition57ExactCertifiedOverlapOrderEvent truncated source.1
        (family source).ambient
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling (family source).ambient (family target).ambient)
          z0)

end

end Boltzmann.HardSphere
