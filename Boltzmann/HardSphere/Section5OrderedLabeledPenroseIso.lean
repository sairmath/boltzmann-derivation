module

public import Boltzmann.HardSphere.Section5PhysicalLabeledPenroseIso

/-!
# Ordered labeled Penrose carriers for the actual (5.61) component maps

The retained allocation map and the single-root map preserve the complete
line-label order, but need not preserve the numeric labels or the external
root threshold. Their primitive line-order and root-membership laws suffice
to transport the original four-coordinate overlap order and root priority.
The edge map retains both original raw edges without reversing their order.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable {source target : LabeledMolecule}

private def orderedOverlapMap (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second)
    (overlap : Definition510LabeledPossibleOverlap source) :
    Definition510LabeledPossibleOverlap target := by
  let raw := iso.incidenceIso
  refine ⟨⟨(raw.edgeEquiv overlap.1.1.1, raw.edgeEquiv overlap.1.1.2), ?_⟩, ?_⟩
  · change target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv overlap.1.1.1)) <
      target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv overlap.1.1.2))
    rw [raw.lineOfEdge_map, raw.lineOfEdge_map]
    exact (order _ _).mpr overlap.1.2
  · intro equal
    apply overlap.2
    apply raw.moleculeComponentEquiv.injective
    exact equal

private theorem inverseLabelOrder (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second)
    (first second : target.data.incidence.Line) :
    source.labels (iso.symm.incidenceIso.lineEquiv first) <
        source.labels (iso.symm.incidenceIso.lineEquiv second) ↔
      target.labels first < target.labels second := by
  have original := (order (iso.incidenceIso.lineEquiv.symm first)
    (iso.incidenceIso.lineEquiv.symm second)).symm
  simpa only [MoleculeDataIso.symm, RawIncidenceIso.symm, Equiv.apply_symm_apply] using original

private def orderedOverlapEquiv (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second) :
    Definition510LabeledPossibleOverlap source ≃ Definition510LabeledPossibleOverlap target where
  toFun := orderedOverlapMap iso order
  invFun := orderedOverlapMap iso.symm (inverseLabelOrder iso order)
  left_inv overlap := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (iso.incidenceIso.edgeEquiv.symm_apply_apply overlap.1.1.1)
      (iso.incidenceIso.edgeEquiv.symm_apply_apply overlap.1.1.2)
  right_inv overlap := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (iso.incidenceIso.edgeEquiv.apply_symm_apply overlap.1.1.1)
      (iso.incidenceIso.edgeEquiv.apply_symm_apply overlap.1.1.2)

private theorem orderedOverlapKey_lt_iff (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second)
    (first second : Definition510LabeledPossibleOverlap source) :
    definition510LabeledPossibleOverlapOrderKey target (orderedOverlapEquiv iso order first) <
        definition510LabeledPossibleOverlapOrderKey target (orderedOverlapEquiv iso order second) ↔
      definition510LabeledPossibleOverlapOrderKey source first <
        definition510LabeledPossibleOverlapOrderKey source second := by
  let raw := iso.incidenceIso
  change
    toLex
        (target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv first.1.1.1)),
          toLex (target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv first.1.1.2)),
            toLex (target.wellFormed.linePathWellFormed.edgePosition (raw.edgeEquiv first.1.1.1),
              target.wellFormed.linePathWellFormed.edgePosition (raw.edgeEquiv first.1.1.2)))) <
      toLex
        (target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv second.1.1.1)),
          toLex (target.labels (target.data.incidence.lineOfEdge (raw.edgeEquiv second.1.1.2)),
            toLex (target.wellFormed.linePathWellFormed.edgePosition (raw.edgeEquiv second.1.1.1),
              target.wellFormed.linePathWellFormed.edgePosition (raw.edgeEquiv second.1.1.2)))) ↔
    toLex
        (source.labels (source.data.incidence.lineOfEdge first.1.1.1),
          toLex (source.labels (source.data.incidence.lineOfEdge first.1.1.2),
            toLex (source.wellFormed.linePathWellFormed.edgePosition first.1.1.1,
              source.wellFormed.linePathWellFormed.edgePosition first.1.1.2))) <
      toLex
        (source.labels (source.data.incidence.lineOfEdge second.1.1.1),
          toLex (source.labels (source.data.incidence.lineOfEdge second.1.1.2),
            toLex (source.wellFormed.linePathWellFormed.edgePosition second.1.1.1,
              source.wellFormed.linePathWellFormed.edgePosition second.1.1.2)))
  simp only [raw.lineOfEdge_map,
    raw.edgePosition_map source.wellFormed.linePathWellFormed target.wellFormed.linePathWellFormed,
    Prod.Lex.toLex_lt_toLex, target.labels.injective.eq_iff,
    raw.lineEquiv.injective.eq_iff, source.labels.injective.eq_iff]
  simp only [raw, order]

private def orderedOverlapOrderIso (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    Definition510LabeledPossibleOverlap source ≃o Definition510LabeledPossibleOverlap target := by
  letI := definition510LabeledPossibleOverlapLinearOrder source
  letI := definition510LabeledPossibleOverlapLinearOrder target
  refine ⟨orderedOverlapEquiv iso order, ?_⟩
  intro first second
  change definition510LabeledPossibleOverlapOrderKey target (orderedOverlapEquiv iso order first) ≤
      definition510LabeledPossibleOverlapOrderKey target (orderedOverlapEquiv iso order second) ↔
    definition510LabeledPossibleOverlapOrderKey source first ≤
      definition510LabeledPossibleOverlapOrderKey source second
  simpa only [not_lt] using not_congr (orderedOverlapKey_lt_iff iso order second first)

@[reducible] private def orderedIsoComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def orderedIsoOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def orderedIsoRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
attribute [local instance] orderedIsoComponentFintype orderedIsoOverlapFintype orderedIsoRootFintype

/-- The actual component maps in (5.61) may move root labels and change the
external root threshold. Their complete line order and exact external-root
membership transport the original ordered Penrose carrier. -/
def orderedLabeledPenroseCarrierIso (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second)
    (s t : ℕ)
    (roots : ∀ line : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv line) ∈ Finset.Icc 1 t ↔
        source.labels line ∈ Finset.Icc 1 s) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder source s
    letI := definition510ExternalRootLineLinearOrder target t
    RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData source s)
      (definition510LabeledRootedTruncatedPenroseData target t) := by
  letI := definition510LabeledPossibleOverlapLinearOrder source
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder source s
  letI := definition510ExternalRootLineLinearOrder target t
  let rootEquiv : Definition510ExternalRootLine source s ≃ Definition510ExternalRootLine target t :=
    iso.incidenceIso.lineEquiv.subtypeEquiv (fun line => (roots line).symm)
  refine {
    vertexEquiv := iso.incidenceIso.moleculeComponentEquiv
    edgeOrderIso := orderedOverlapOrderIso iso order
    rootOrderIso := ⟨rootEquiv, ?_⟩
    endpoints_map := ?_
    rootCluster_map := ?_ }
  · intro first second
    change target.labels (iso.incidenceIso.lineEquiv first.1) ≤
        target.labels (iso.incidenceIso.lineEquiv second.1) ↔
      source.labels first.1 ≤ source.labels second.1
    simpa only [not_lt] using not_congr (order second.1 first.1)
  · intro overlap
    rfl
  · intro root
    exact (iso.incidenceIso.moleculeComponentEquiv_componentOfLine
      source.wellFormed.lineEndWellFormed root.1).symm

/-- The carrier sends both ordered raw edges through the original incidence
isomorphism; this is the pair reader used by the actual selection forest. -/
theorem orderedLabeledPenroseCarrierIso_edgePair
    (iso : MoleculeDataIso source.data target.data)
    (order : ∀ first second : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv first) <
          target.labels (iso.incidenceIso.lineEquiv second) ↔
        source.labels first < source.labels second)
    (s t : ℕ)
    (roots : ∀ line : source.data.incidence.Line,
      target.labels (iso.incidenceIso.lineEquiv line) ∈ Finset.Icc 1 t ↔
        source.labels line ∈ Finset.Icc 1 s)
    (overlap : Definition510LabeledPossibleOverlap source) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder source s
    letI := definition510ExternalRootLineLinearOrder target t
    ((orderedLabeledPenroseCarrierIso iso order s t roots).edgeOrderIso overlap).1.1 =
      (iso.incidenceIso.edgeEquiv overlap.1.1.1, iso.incidenceIso.edgeEquiv overlap.1.1.2) := rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
