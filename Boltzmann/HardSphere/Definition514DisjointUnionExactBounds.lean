module

public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Binary exact component bounds for the inverse of equation (5.61)

Source: locked `2408.07818v3`, Proposition 5.16, printed pp. 49–54,
especially the actual component decomposition and inverse assembly in
(5.58)–(5.61), pp. 52–53.  This proves only complete-component root coverage
and the strict component cluster cap.  Per-cluster bounds, foresthood,
finite-list assembly and analytic factorization are separate obligations.

The cluster cap is transported through the actual canonical restrictions
recovering each summand, and through their complete deleted-cluster fibers.
In particular empty ends and C-free components are not discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

/-- Every complete component of the actual binary union contains a root
whenever this holds in both original summands. -/
theorem definition514LabeledDisjointUnion_everyExactComponentContainsRoot
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (hleft : ∀ component : Definition57ExactComponent left,
      Definition57ExactComponentContainsRoot left component)
    (hright : ∀ component : Definition57ExactComponent right,
      Definition57ExactComponentContainsRoot right component) :
    ∀ component : Definition57ExactComponent
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint),
      Definition57ExactComponentContainsRoot
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint)
        component := by
  intro component
  obtain ⟨source, rfl⟩ := (RawIncidence.disjointUnionComponentEquiv
    left.data.incidence right.data.incidence).surjective component
  cases source with
  | inl component =>
      obtain ⟨line, root, owner⟩ := hleft component
      refine ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line,
        ?_, ?_⟩
      · change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
          ).IsRootLine (RawIncidence.inlLine
            left.data.incidence right.data.incidence line)
        unfold LayerData.IsRootLine
        rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
        exact root
      · change (RawIncidence.disjointUnion left.data.incidence
          right.data.incidence).moleculeComponentOfLine
            (RawIncidence.disjointUnionLineEndWellFormed
              left.data.incidence right.data.incidence
              left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed)
            (RawIncidence.inlLine left.data.incidence right.data.incidence line) = _
        rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
          left.data.incidence right.data.incidence
          left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed]
        exact congrArg (fun current => RawIncidence.disjointUnionComponentEquiv
          left.data.incidence right.data.incidence (.inl current)) owner
  | inr component =>
      obtain ⟨line, root, owner⟩ := hright component
      refine ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line,
        ?_, ?_⟩
      · change (MoleculeData.disjointUnionLayers left.data right.data boundsEq
          ).IsRootLine (RawIncidence.inrLine
            left.data.incidence right.data.incidence line)
        unfold LayerData.IsRootLine
        rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
        exact (FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _).mpr root
      · change (RawIncidence.disjointUnion left.data.incidence
          right.data.incidence).moleculeComponentOfLine
            (RawIncidence.disjointUnionLineEndWellFormed
              left.data.incidence right.data.incidence
              left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed)
            (RawIncidence.inrLine left.data.incidence right.data.incidence line) = _
        rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
          left.data.incidence right.data.incidence
          left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed]
        exact congrArg (fun current => RawIncidence.disjointUnionComponentEquiv
          left.data.incidence right.data.incidence (.inr current)) owner

private theorem selected_component_cap_of_recovery
    (source recovered : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (recovery : PhysicalLabeledMoleculeIso recovered
      (canonicalComponentRestrictionLabeledMolecule source components))
    (cap : ℕ)
    (hcap : ∀ component : Definition57ExactComponent recovered,
      definition57ExactComponentClusterNumber recovered component < cap)
    (component : Definition57ExactComponent source)
    (selected : component ∈ components) :
    definition57ExactComponentClusterNumber source component < cap := by
  let restriction := canonicalComponentRestrictionLabeledMolecule source components
  let realization := canonicalComponentRestrictionRealization
    source.wellFormed components
  let corresponding := realization.moleculeComponentEquivSelectedSource.symm
    ⟨component, selected⟩
  have bound := (recovery.allExactComponentClusterNumber_lt_iff cap).mpr hcap
    corresponding
  have exactCount : definition57ExactComponentClusterNumber restriction corresponding =
      definition57ExactComponentClusterNumber source component := by
    rw [definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber,
      definition57ExactComponentClusterNumber_eq_card_deletedClusterFiber,
      realization.card_deletedClusterInComponent_eq]
    have owner := congrArg Subtype.val
      (realization.moleculeComponentEquivSelectedSource.apply_symm_apply
        ⟨component, selected⟩)
    change (realization.moleculeComponentEquivSelectedSource corresponding).1 =
      component at owner
    rw [owner]
  exact exactCount ▸ bound

/-- The strict per-component cap is preserved by the actual binary union.
The number counted is each component's entire exact deleted-cluster fiber,
not the sum of cluster counts over either molecule. -/
theorem definition514LabeledDisjointUnion_exactComponentClusterNumber_lt
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (cap : ℕ)
    (hleft : ∀ component : Definition57ExactComponent left,
      definition57ExactComponentClusterNumber left component < cap)
    (hright : ∀ component : Definition57ExactComponent right,
      definition57ExactComponentClusterNumber right component < cap) :
    ∀ component : Definition57ExactComponent
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint),
      definition57ExactComponentClusterNumber
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint)
        component < cap := by
  let union := LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
  let leftComponents := MoleculeData.disjointUnionDataLeftComponents
    left.data right.data boundsEq
  let rightComponents := MoleculeData.disjointUnionDataRightComponents
    left.data right.data boundsEq
  let leftRecovery : PhysicalLabeledMoleculeIso left
      (canonicalComponentRestrictionLabeledMolecule union leftComponents) := {
    dataIso := MoleculeData.disjointUnionLeftCanonicalRestrictionDataIso
      left.data right.data boundsEq left.wellFormed right.wellFormed
    label_map := by
      intro line
      change (canonicalComponentRestrictionLabeledMolecule union leftComponents).labels
        ((MoleculeData.disjointUnionLeftRestrictionIncidenceIso
          left.data right.data boundsEq left.wellFormed right.wellFormed
          ).lineEquiv line) = left.labels line
      rw [MoleculeData.disjointUnionLeftRestrictionIncidenceIso_lineEquiv,
        componentRestrictionLabeledMolecule_labels_naming]
      exact LabeledMolecule.disjointUnion_label_inl
        left right boundsEq labelDisjoint line }
  let rightRecovery : PhysicalLabeledMoleculeIso right
      (canonicalComponentRestrictionLabeledMolecule union rightComponents) := {
    dataIso := MoleculeData.disjointUnionRightCanonicalRestrictionDataIso
      left.data right.data boundsEq left.wellFormed right.wellFormed
    label_map := by
      intro line
      change (canonicalComponentRestrictionLabeledMolecule union rightComponents).labels
        ((MoleculeData.disjointUnionRightRestrictionIncidenceIso
          left.data right.data boundsEq left.wellFormed right.wellFormed
          ).lineEquiv line) = right.labels line
      rw [MoleculeData.disjointUnionRightRestrictionIncidenceIso_lineEquiv,
        componentRestrictionLabeledMolecule_labels_naming]
      exact LabeledMolecule.disjointUnion_label_inr
        left right boundsEq labelDisjoint line }
  intro component
  obtain ⟨source, rfl⟩ := (RawIncidence.disjointUnionComponentEquiv
    left.data.incidence right.data.incidence).surjective component
  cases source with
  | inl component =>
      exact selected_component_cap_of_recovery union left leftComponents
        leftRecovery cap hleft _
        (RawIncidence.disjointUnionComponentInl_mem_leftComponents
          left.data.incidence right.data.incidence component)
  | inr component =>
      exact selected_component_cap_of_recovery union right rightComponents
        rightRecovery cap hright _
        (RawIncidence.disjointUnionComponentInr_mem_rightComponents
          left.data.incidence right.data.incidence component)

end

end Boltzmann.HardSphere
