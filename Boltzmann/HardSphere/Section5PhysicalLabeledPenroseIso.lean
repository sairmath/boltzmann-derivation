module

public import Boltzmann.HardSphere.PhysicalRestrictionCarrierIso
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherence
public import Boltzmann.Combinatorics.RootedPenroseCarrierChosenRegime

/-!
# Physical Penrose carriers on proper labeled C-bases

The existing ordered-carrier naturality theorem also applies when the
physical label set is a proper subset. Construct its primitive carrier
isomorphism directly from a complete physical molecule isomorphism. The
four order coordinates and external root labels remain the literal ones.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable {source target : LabeledMolecule}

private def physicalLabeledOverlapMap (iso : PhysicalLabeledMoleculeIso source target)
    (overlap : Definition510LabeledPossibleOverlap source) : Definition510LabeledPossibleOverlap target := by
  let raw := iso.dataIso.incidenceIso
  refine ⟨⟨(raw.edgeEquiv overlap.1.1.1, raw.edgeEquiv overlap.1.1.2), ?_⟩, ?_⟩
  · change target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv overlap.1.1.1)) <
      target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv overlap.1.1.2))
    rw [raw.lineOfEdge_map, raw.lineOfEdge_map, iso.label_map, iso.label_map]
    exact overlap.1.2
  · intro equal
    apply overlap.2
    apply raw.moleculeComponentEquiv.injective
    exact equal

/-- All possible pairs, with their actual ordered raw edges, are renamed
by the full physical isomorphism. Sparse original labels are unchanged. -/
def physicalLabeledOverlapEquiv (iso : PhysicalLabeledMoleculeIso source target) :
    Definition510LabeledPossibleOverlap source ≃ Definition510LabeledPossibleOverlap target where
  toFun := physicalLabeledOverlapMap iso
  invFun := physicalLabeledOverlapMap iso.symm
  left_inv overlap := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (iso.dataIso.incidenceIso.edgeEquiv.symm_apply_apply overlap.1.1.1)
      (iso.dataIso.incidenceIso.edgeEquiv.symm_apply_apply overlap.1.1.2)
  right_inv overlap := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (iso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply overlap.1.1.1)
      (iso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply overlap.1.1.2)

/-- Exact preservation of the two labels and two serial edge positions. -/
theorem physicalLabeledOverlapEquiv_orderKey (iso : PhysicalLabeledMoleculeIso source target)
    (overlap : Definition510LabeledPossibleOverlap source) :
    definition510LabeledPossibleOverlapOrderKey target (physicalLabeledOverlapEquiv iso overlap) =
      definition510LabeledPossibleOverlapOrderKey source overlap := by
  let raw := iso.dataIso.incidenceIso
  change toLex
    (target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv overlap.1.1.1)),
      toLex (target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv overlap.1.1.2)),
        toLex (target.wellFormed.linePathWellFormed.edgePosition (raw.edgeEquiv overlap.1.1.1),
          target.wellFormed.linePathWellFormed.edgePosition (raw.edgeEquiv overlap.1.1.2)))) = _
  rw [raw.lineOfEdge_map, raw.lineOfEdge_map, iso.label_map, iso.label_map,
    raw.edgePosition_map source.wellFormed.linePathWellFormed target.wellFormed.linePathWellFormed,
    raw.edgePosition_map source.wellFormed.linePathWellFormed target.wellFormed.linePathWellFormed]
  rfl

/-- The actual physical possible-pair order is preserved. -/
def physicalLabeledOverlapOrderIso (iso : PhysicalLabeledMoleculeIso source target) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    Definition510LabeledPossibleOverlap source ≃o Definition510LabeledPossibleOverlap target := by
  letI := definition510LabeledPossibleOverlapLinearOrder source
  letI := definition510LabeledPossibleOverlapLinearOrder target
  refine ⟨physicalLabeledOverlapEquiv iso, ?_⟩
  intro first second
  change definition510LabeledPossibleOverlapOrderKey target (physicalLabeledOverlapEquiv iso first) ≤
    definition510LabeledPossibleOverlapOrderKey target (physicalLabeledOverlapEquiv iso second) ↔
    definition510LabeledPossibleOverlapOrderKey source first ≤ definition510LabeledPossibleOverlapOrderKey source second
  rw [physicalLabeledOverlapEquiv_orderKey, physicalLabeledOverlapEquiv_orderKey]

/-- External roots retain their original physical labels. -/
def physicalExternalRootEquiv (iso : PhysicalLabeledMoleculeIso source target) (s : ℕ) :
    Definition510ExternalRootLine source s ≃ Definition510ExternalRootLine target s :=
  iso.dataIso.incidenceIso.lineEquiv.subtypeEquiv fun line => by
    rw [iso.label_map]

@[reducible] private def physicalIsoComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def physicalIsoOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def physicalIsoRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
attribute [local instance] physicalIsoComponentFintype physicalIsoOverlapFintype physicalIsoRootFintype

/-- The full ordered rooted Penrose carrier isomorphism on independently
defined physical data. Only physical molecule isomorphism is required. -/
def physicalLabeledPenroseCarrierIso (iso : PhysicalLabeledMoleculeIso source target) (s : ℕ) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder source s
    letI := definition510ExternalRootLineLinearOrder target s
    RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData source s)
      (definition510LabeledRootedTruncatedPenroseData target s) := by
  letI := definition510LabeledPossibleOverlapLinearOrder source
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder source s
  letI := definition510ExternalRootLineLinearOrder target s
  refine {
    vertexEquiv := iso.dataIso.incidenceIso.moleculeComponentEquiv
    edgeOrderIso := physicalLabeledOverlapOrderIso iso
    rootOrderIso := ⟨physicalExternalRootEquiv iso s, ?_⟩
    endpoints_map := ?_
    rootCluster_map := ?_ }
  · intro first second
    change target.labels (iso.dataIso.incidenceIso.lineEquiv first.1) ≤
      target.labels (iso.dataIso.incidenceIso.lineEquiv second.1) ↔ source.labels first.1 ≤ source.labels second.1
    rw [iso.label_map, iso.label_map]
  · intro overlap
    rfl
  · intro root
    exact (iso.dataIso.incidenceIso.moleculeComponentEquiv_componentOfLine
      source.wellFormed.lineEndWellFormed root.1).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
