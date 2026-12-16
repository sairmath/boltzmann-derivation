module

public import Boltzmann.HardSphere.ExactDefinition320FTruncationErrorRootFiberFinite
public import Boltzmann.Molecule.Definition320TruncationClusterRecollisionCap

/-!
# Full truncation-carrier coverage for Proposition 3.25

Definition 3.20(4), equation (3.7), bounds the complete top layer, including
its empty root lines. Each actual cluster has at most that many occurring
lines. The existing induced-bond comparison bounds its recollision number
by the original whole-layer recollision number, with empty clusters covered
as well. Consequently the additional per-cluster caps in the older finite
enumeration are consequences of the full corrected predicate.

The bounded and full corrected truncation predicates therefore coincide,
without changing any molecule, root label, or parameter. This removes that
carrier restriction only; it does not construct the physical class integrals
or prove the truncation-error inequality (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.HardSphere

/-- A cluster uses a subset of the complete occurring-line carrier,
including when the cluster is an isolated empty root line. -/
theorem exactLayerClusterParticleNumber_le_occurringLines
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterParticleNumber layer cluster ≤
      (data.layers.linesOccurringAt layer).card := by
  classical
  calc
    data.exactLayerClusterParticleNumber layer cluster ≤
        Fintype.card (data.ExactLayerLine layer) := Finset.card_le_univ _
    _ = (data.layers.linesOccurringAt layer).card := Fintype.card_coe _

/-- Both per-cluster caps follow from the original whole-layer clause;
no identification of the complete layer with one cluster is needed. -/
theorem definition320TruncationTopClause_clusterCaps
    {parameters : Definition320Parameters} {data : MoleculeData}
    {wellFormed : data.WellFormed}
    (top : Definition320TruncationTopClause parameters data wellFormed) :
    Definition320TruncationTopClusterCaps parameters data wellFormed := by
  intro cluster
  exact ⟨(data.exactLayerClusterParticleNumber_le_occurringLines _ cluster).trans
      top.2.2.1,
    data.definition320TruncationTopClause_clusterRecollisionNumber_le
      wellFormed parameters top cluster⟩

/-- Every full corrected truncation representative satisfies the caps
used by the existing finite-code enumeration, on the same original data. -/
theorem ExactIsFTruncationErrorRepresentative.toBounded
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (full : ExactIsFTruncationErrorRepresentative parameters M) :
    ExactIsFTruncationErrorRepresentativeBounded parameters M := by
  refine ⟨full, ?_⟩
  rcases full with ⟨_, _, _, _, _, _, _, _, top⟩
  exact definition320TruncationTopClause_clusterCaps top

/-- The old bounded predicate covers precisely the full corrected
truncation family, not a proper subfamily. -/
theorem exactIsFTruncationErrorRepresentativeBounded_iff
    {parameters : Definition320Parameters} {M : LabeledMolecule} :
    ExactIsFTruncationErrorRepresentativeBounded parameters M ↔
      ExactIsFTruncationErrorRepresentative parameters M :=
  ⟨And.left, ExactIsFTruncationErrorRepresentative.toBounded⟩

/-- Equality of predicates retains the actual representatives and the
Definition-3.3 equivalence relation when used to transport root fibers. -/
theorem exactIsFTruncationErrorRepresentativeBounded_eq
    (parameters : Definition320Parameters) :
    ExactIsFTruncationErrorRepresentativeBounded parameters =
      ExactIsFTruncationErrorRepresentative parameters := by
  funext M
  exact propext exactIsFTruncationErrorRepresentativeBounded_iff

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule

/-- At every literal root carrier, the previously enumerated truncation
fiber is the full corrected fiber used by equation (3.20). -/
theorem exactDefinition320FTruncationErrorRootFiber_eq_full
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) :
    ExactDefinition320FTruncationErrorRootFiber parameters H =
      Definition320RootFiber
        (MoleculeData.ExactIsFTruncationErrorRepresentative parameters) H :=
  congrArg (fun predicate => Definition320RootFiber predicate H)
    (MoleculeData.exactIsFTruncationErrorRepresentativeBounded_eq parameters)

end Boltzmann.Molecule
