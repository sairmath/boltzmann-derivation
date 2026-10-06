module

public import Boltzmann.Molecule.ODeletionSiteComponentRestriction
public import Boltzmann.Molecule.ODeletionOutsideComponentRestrictionIso

/-!
# Actual carriers for a deletion inside a selected component union

The local site is the supplied original site transported through the actual
canonical source restriction. Every local map is obtained by decoding that
restriction, applying the given surgery map, and encoding the canonical
target restriction to the exact selected target union. In particular the
surviving-edge equivalence below restricts the GIVEN surviving-edge
equivalence; it is not a cardinality bijection or a separately chosen surgery.

This module constructs carriers and literal readers only. The complete
local O-deletion certificate is assembled separately from these maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion.InsideRestriction

open Classical ComponentRestrictionConstruction

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)

/-- The literal canonical restriction of the original source. -/
abbrev Source := componentRestrictionData source deletion.sourceWellFormed components

/-- The literal canonical restriction to the entire selected target union. -/
abbrev Target := componentRestrictionData target deletion.targetWellFormed
  (deletion.selectedTargetComponents components)

/-- Actual source restriction realization. -/
def sourceRestriction : ComponentRestrictionRealization source
    (Source deletion components) components :=
  canonicalComponentRestrictionRealization deletion.sourceWellFormed components

/-- Actual target restriction realization. -/
def targetRestriction : ComponentRestrictionRealization target
    (Target deletion components) (deletion.selectedTargetComponents components) :=
  canonicalComponentRestrictionRealization deletion.targetWellFormed
    (deletion.selectedTargetComponents components)

/-- Actual local edge map; injectivity is not asserted for inside surgery. -/
def edgeMap (edge : (Source deletion components).incidence.Edge) :
    (Target deletion components).incidence.Edge :=
  (targetRestriction deletion components).edgeEquiv
    (deletion.selectedEdgeMap components
      ((sourceRestriction deletion components).edgeEquiv.symm edge))

/-- Decoding the local edge map recovers the given ambient edge map. -/
@[simp] theorem edgeMap_source (edge : (Source deletion components).incidence.Edge) :
    ((targetRestriction deletion components).edgeEquiv.symm
      (edgeMap deletion components edge)).1 =
      deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm edge).1 := by
  simp only [edgeMap, Equiv.symm_apply_apply]; rfl

/-- The actual local edge map is onto the complete selected target carrier. -/
theorem edgeMap_surjective : Function.Surjective (edgeMap deletion components) :=
  (targetRestriction deletion components).edgeEquiv.surjective.comp
    ((deletion.selectedEdgeMap_surjective components).comp
      (sourceRestriction deletion components).edgeEquiv.symm.surjective)

variable (hselected : source.AtomInMoleculeComponents components deletion.site.atom)

/-- The same ordered original O-site in the actual source restriction. -/
def site : ODeletionSite (Source deletion components).incidence :=
  deletion.site.mapOfComponentRestriction (sourceRestriction deletion components)
    ((source.mem_atomsInMoleculeComponents_iff components deletion.site.atom).mpr hselected)

/-- Literal source reader for the selected site atom. -/
@[simp] theorem site_atom_source :
    ((sourceRestriction deletion components).atomEquiv.symm
      (site deletion components hselected).atom).1 = deletion.site.atom :=
  deletion.site.mapOfComponentRestriction_atom_source
    (sourceRestriction deletion components) _

/-- Literal source reader for the first lower edge. -/
@[simp] theorem site_first_lower_source :
    ((sourceRestriction deletion components).edgeEquiv.symm
      (site deletion components hselected).first.lower).1 = deletion.site.first.lower :=
  deletion.site.mapOfComponentRestriction_first_lower_source
    (sourceRestriction deletion components) _

/-- Literal source reader for the first upper edge. -/
@[simp] theorem site_first_upper_source :
    ((sourceRestriction deletion components).edgeEquiv.symm
      (site deletion components hselected).first.upper).1 = deletion.site.first.upper :=
  deletion.site.mapOfComponentRestriction_first_upper_source
    (sourceRestriction deletion components) _

/-- Literal source reader for the second lower edge. -/
@[simp] theorem site_second_lower_source :
    ((sourceRestriction deletion components).edgeEquiv.symm
      (site deletion components hselected).second.lower).1 = deletion.site.second.lower :=
  deletion.site.mapOfComponentRestriction_second_lower_source
    (sourceRestriction deletion components) _

/-- Literal source reader for the second upper edge. -/
@[simp] theorem site_second_upper_source :
    ((sourceRestriction deletion components).edgeEquiv.symm
      (site deletion components hselected).second.upper).1 = deletion.site.second.upper :=
  deletion.site.mapOfComponentRestriction_second_upper_source
    (sourceRestriction deletion components) _

/-- Decoding an atom identifies the local site exactly. -/
theorem sourceAtom_eq_site_iff (atom : (Source deletion components).incidence.Atom) :
    ((sourceRestriction deletion components).atomEquiv.symm atom).1 = deletion.site.atom ↔
      atom = (site deletion components hselected).atom := by
  constructor
  · intro heq
    apply (sourceRestriction deletion components).atomEquiv.symm.injective
    apply Subtype.ext
    exact heq.trans (site_atom_source deletion components hselected).symm
  · rintro rfl
    exact site_atom_source deletion components hselected

/-- Port-atom incidence has the literal original source reader. -/
theorem portAtom_source (port : (Source deletion components).incidence.Port) :
    ((sourceRestriction deletion components).atomEquiv.symm
      ((Source deletion components).incidence.portAtom port)).1 =
      source.incidence.portAtom
        ((sourceRestriction deletion components).portEquiv.symm port).1 := by
  obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).portEquiv.surjective port
  simp only [(sourceRestriction deletion components).portAtom_map,
    Equiv.symm_apply_apply]; rfl

/-- The port-retention test is exactly the original test after decoding. -/
theorem sourcePortAtom_eq_site_iff (port : (Source deletion components).incidence.Port) :
    source.incidence.portAtom
        ((sourceRestriction deletion components).portEquiv.symm port).1 = deletion.site.atom ↔
      (Source deletion components).incidence.portAtom port =
        (site deletion components hselected).atom := by
  rw [← portAtom_source deletion components]
  exact sourceAtom_eq_site_iff deletion components hselected _

/-- Local removed-edge membership is exactly original removed-edge
membership under the genuine inverse restriction reader. -/
theorem sourceEdge_mem_removed_iff (edge : (Source deletion components).incidence.Edge) :
    ((sourceRestriction deletion components).edgeEquiv.symm edge).1 ∈
        deletion.site.removedEdges ↔
      edge ∈ (site deletion components hselected).removedEdges := by
  have hset : (site deletion components hselected).removedEdges.image
      (fun localEdge => ((sourceRestriction deletion components).edgeEquiv.symm localEdge).1) =
        deletion.site.removedEdges :=
    deletion.site.mapOfComponentRestriction_removedEdges_source
      (sourceRestriction deletion components) _
  rw [← hset]
  constructor
  · intro hmem
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hmem
    have hsame : other = edge :=
      (sourceRestriction deletion components).edgeEquiv.symm.injective (Subtype.ext heq)
    exact hsame ▸ hother
  · intro hmem
    exact Finset.mem_image.mpr ⟨edge, hmem, rfl⟩

private def swapSubtypeOrder {α : Type*} (p q : α → Prop) :
    {value : {value : α // p value} // q value.1} ≃
      {value : {value : α // q value} // p value.1} where
  toFun value := ⟨⟨value.1.1, value.2⟩, value.1.2⟩
  invFun value := ⟨⟨value.1.1, value.2⟩, value.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decode the retained local atoms into selected actual retained atoms. -/
def sourceRetainedAtomEquiv :
    RetainedODeletionAtom (site deletion components hselected) ≃
      {atom : RetainedODeletionAtom deletion.site //
        atom.1 ∈ source.atomsInMoleculeComponents components} :=
  (Equiv.subtypeEquiv (sourceRestriction deletion components).atomEquiv.symm
    (fun atom => (not_congr
      (sourceAtom_eq_site_iff deletion components hselected atom)).symm)).trans
    (swapSubtypeOrder (fun atom => atom ∈ source.atomsInMoleculeComponents components)
      (fun atom => atom ≠ deletion.site.atom))

/-- Decode retained local ports, including original remote ports on
removed bonds, into selected actual retained ports. -/
def sourceRetainedPortEquiv :
    RetainedODeletionPort (site deletion components hselected) ≃
      {port : RetainedODeletionPort deletion.site //
        port.1 ∈ source.portsInMoleculeComponents components} :=
  (Equiv.subtypeEquiv (sourceRestriction deletion components).portEquiv.symm
    (fun port => (not_congr
      (sourcePortAtom_eq_site_iff deletion components hselected port)).symm)).trans
    (swapSubtypeOrder (fun port => port ∈ source.portsInMoleculeComponents components)
      (fun port => source.incidence.portAtom port ≠ deletion.site.atom))

/-- Decode genuinely surviving local edges into selected original
surviving edges, using exact four-edge membership rather than counts. -/
def sourceRetainedEdgeEquiv :
    RetainedODeletionEdge (site deletion components hselected) ≃
      {edge : RetainedODeletionEdge deletion.site //
        edge.1 ∈ source.edgesInMoleculeComponents components} :=
  (Equiv.subtypeEquiv (sourceRestriction deletion components).edgeEquiv.symm
    (fun edge => (not_congr
      (sourceEdge_mem_removed_iff deletion components hselected edge)).symm)).trans
    (swapSubtypeOrder (fun edge => edge ∈ source.edgesInMoleculeComponents components)
      (fun edge => edge ∉ deletion.site.removedEdges))

/-- Actual local retained-atom equivalence. -/
def atomEquiv : RetainedODeletionAtom (site deletion components hselected) ≃
    (Target deletion components).incidence.Atom :=
  (sourceRetainedAtomEquiv deletion components hselected).trans
    ((deletion.selectedRetainedAtomEquiv components).trans
      (targetRestriction deletion components).atomEquiv)

/-- Actual local retained-port equivalence. -/
def portEquiv : RetainedODeletionPort (site deletion components hselected) ≃
    (Target deletion components).incidence.Port :=
  (sourceRetainedPortEquiv deletion components hselected).trans
    ((deletion.selectedRetainedPortEquiv components).trans
      (targetRestriction deletion components).portEquiv)

/-- The first supplied replacement edge, in the actual selected target. -/
def firstReplacement : (Target deletion components).incidence.Edge :=
  (targetRestriction deletion components).edgeEquiv ⟨deletion.firstReplacement, by
    rw [target.mem_edgesInMoleculeComponents_iff, ← deletion.edgeMap_first_lower]
    exact (deletion.edgeIn_selectedTargetComponents_iff components deletion.site.first.lower).mpr
      ((deletion.removedEdge_selected_iff_site_selected components deletion.site.first.lower
        deletion.site.first_lower_mem).mpr hselected)⟩

/-- The second supplied replacement edge, in the actual selected target. -/
def secondReplacement : (Target deletion components).incidence.Edge :=
  (targetRestriction deletion components).edgeEquiv ⟨deletion.secondReplacement, by
    rw [target.mem_edgesInMoleculeComponents_iff, ← deletion.edgeMap_second_lower]
    exact (deletion.edgeIn_selectedTargetComponents_iff components deletion.site.second.lower).mpr
      ((deletion.removedEdge_selected_iff_site_selected components deletion.site.second.lower
        deletion.site.second_lower_mem).mpr hselected)⟩

/-- Exact first-replacement reader. -/
@[simp] theorem firstReplacement_source :
    ((targetRestriction deletion components).edgeEquiv.symm
      (firstReplacement deletion components hselected)).1 = deletion.firstReplacement := by
  simp only [firstReplacement, Equiv.symm_apply_apply]

/-- Exact second-replacement reader. -/
@[simp] theorem secondReplacement_source :
    ((targetRestriction deletion components).edgeEquiv.symm
      (secondReplacement deletion components hselected)).1 = deletion.secondReplacement := by
  simp only [secondReplacement, Equiv.symm_apply_apply]

/-- Decoding identifies exactly the first replacement. -/
theorem targetEdge_eq_firstReplacement_iff
    (edge : (Target deletion components).incidence.Edge) :
    ((targetRestriction deletion components).edgeEquiv.symm edge).1 =
        deletion.firstReplacement ↔ edge = firstReplacement deletion components hselected := by
  constructor
  · intro heq
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    exact heq.trans (firstReplacement_source deletion components hselected).symm
  · rintro rfl
    exact firstReplacement_source deletion components hselected

/-- Decoding identifies exactly the second replacement. -/
theorem targetEdge_eq_secondReplacement_iff
    (edge : (Target deletion components).incidence.Edge) :
    ((targetRestriction deletion components).edgeEquiv.symm edge).1 =
        deletion.secondReplacement ↔ edge = secondReplacement deletion components hselected := by
  constructor
  · intro heq
    apply (targetRestriction deletion components).edgeEquiv.symm.injective
    apply Subtype.ext
    exact heq.trans (secondReplacement_source deletion components hselected).symm
  · rintro rfl
    exact secondReplacement_source deletion components hselected

/-- Restriction of the GIVEN ambient surviving-edge equivalence. -/
def selectedSurvivingEdgeEquiv :
    {edge : RetainedODeletionEdge deletion.site //
      edge.1 ∈ source.edgesInMoleculeComponents components} ≃
      {edge : OldTargetEdge target.incidence deletion.firstReplacement deletion.secondReplacement //
        edge.1 ∈ target.edgesInMoleculeComponents (deletion.selectedTargetComponents components)} :=
  Equiv.subtypeEquiv deletion.survivingEdgeEquiv (fun edge => by
    rw [source.mem_edgesInMoleculeComponents_iff,
      target.mem_edgesInMoleculeComponents_iff, deletion.survivingEdgeEquiv_coe]
    exact (deletion.edgeIn_selectedTargetComponents_iff components edge.1).symm)

/-- Encode exactly the old selected target edges, excluding the same two
actual replacement identities. -/
def targetOldEdgeEquiv :
    {edge : OldTargetEdge target.incidence deletion.firstReplacement deletion.secondReplacement //
      edge.1 ∈ target.edgesInMoleculeComponents (deletion.selectedTargetComponents components)} ≃
      OldTargetEdge (Target deletion components).incidence
        (firstReplacement deletion components hselected)
        (secondReplacement deletion components hselected) :=
  (swapSubtypeOrder
    (fun edge => edge ≠ deletion.firstReplacement ∧ edge ≠ deletion.secondReplacement)
    (fun edge => edge ∈ target.edgesInMoleculeComponents
      (deletion.selectedTargetComponents components))).trans
    (Equiv.subtypeEquiv (targetRestriction deletion components).edgeEquiv (fun edge => by
      simpa only [Equiv.symm_apply_apply] using
        (and_congr
          (not_congr (targetEdge_eq_firstReplacement_iff deletion components hselected
            ((targetRestriction deletion components).edgeEquiv edge)))
          (not_congr (targetEdge_eq_secondReplacement_iff deletion components hselected
            ((targetRestriction deletion components).edgeEquiv edge))))))

/-- The local surviving-edge equivalence is the supplied ambient one,
restricted and conjugated through the two actual naming maps. -/
def survivingEdgeEquiv :
    RetainedODeletionEdge (site deletion components hselected) ≃
      OldTargetEdge (Target deletion components).incidence
        (firstReplacement deletion components hselected)
        (secondReplacement deletion components hselected) :=
  (sourceRetainedEdgeEquiv deletion components hselected).trans
    ((selectedSurvivingEdgeEquiv deletion components).trans
      (targetOldEdgeEquiv deletion components hselected))

/-- The surviving-edge reader is the SAME actual local edge map. -/
theorem survivingEdgeEquiv_coe
    (edge : RetainedODeletionEdge (site deletion components hselected)) :
    (survivingEdgeEquiv deletion components hselected edge).1 =
      edgeMap deletion components edge.1 := by
  apply congrArg (targetRestriction deletion components).edgeEquiv
  apply Subtype.ext
  exact deletion.survivingEdgeEquiv_coe
    (sourceRetainedEdgeEquiv deletion components hselected edge).1

/-- The actual local line equivalence. -/
def lineEquiv : (Source deletion components).incidence.Line ≃
    (Target deletion components).incidence.Line :=
  (sourceRestriction deletion components).lineEquiv.symm.trans
    ((deletion.selectedLineEquiv components).trans
      (targetRestriction deletion components).lineEquiv)

/-- The actual local bottom-end equivalence. -/
def bottomEndEquiv : (Source deletion components).incidence.BottomEnd ≃
    (Target deletion components).incidence.BottomEnd :=
  (sourceRestriction deletion components).bottomEndEquiv.symm.trans
    ((deletion.selectedBottomEndEquiv components).trans
      (targetRestriction deletion components).bottomEndEquiv)

/-- The actual local top-end equivalence. -/
def topEndEquiv : (Source deletion components).incidence.TopEnd ≃
    (Target deletion components).incidence.TopEnd :=
  (sourceRestriction deletion components).topEndEquiv.symm.trans
    ((deletion.selectedTopEndEquiv components).trans
      (targetRestriction deletion components).topEndEquiv)

/-- The actual local internal-link equivalence, retaining both ends. -/
def linkEquiv : (Source deletion components).incidence.Link ≃
    (Target deletion components).incidence.Link :=
  (sourceRestriction deletion components).linkEquiv.symm.trans
    ((deletion.selectedLinkEquiv components).trans
      (targetRestriction deletion components).linkEquiv)

end

end Boltzmann.Molecule.ODeletion.InsideRestriction
