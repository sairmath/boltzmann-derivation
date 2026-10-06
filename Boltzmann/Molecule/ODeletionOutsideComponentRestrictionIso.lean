module

public import Boltzmann.Molecule.ODeletionSelectedAtomPortLineCarriers
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# An outside O-deletion preserves the entire selected restriction

For one actual O-deletion, the target selected union is the image of the
original selected edge carrier. Bottom and top ends, and initial links with
BOTH endpoints in that union, transport through the actual surgery maps.
These membership laws do not require that the deletion site be outside.

When the site is outside, all selected atom, edge and port identities
survive. The five genuine selected carrier equivalences then construct a
full molecule-data isomorphism between the two canonical restrictions.
Every raw incidence field, atom and line layer, exact finish-layer code,
and complete unordered initial-link endpoint pair is preserved.

The restrictions are to complete unions, not assemblies of singleton
components. No carrier bijection is inferred from cardinality. No inside
deletion, complete-deletion square, normal-form or flow identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical ComponentRestrictionConstruction

noncomputable section

namespace ODeletion

variable {source target : MoleculeData} (deletion : ODeletion source target)
    (components : Finset source.incidence.MoleculeComponent)

/-- Bottom-end selection is preserved and reflected by the actual surgery. -/
theorem bottomEndIn_selectedTargetComponents_iff
    (endEdge : source.incidence.BottomEnd) :
    target.EdgeInMoleculeComponents (deletion.selectedTargetComponents components)
        (deletion.bottomEndEquiv endEdge).1 ↔
      source.EdgeInMoleculeComponents components endEdge.1 := by
  rw [deletion.bottomEndEquiv_edge]
  exact deletion.edgeIn_selectedTargetComponents_iff components endEdge.1

/-- Top-end selection is preserved and reflected by the actual surgery. -/
theorem topEndIn_selectedTargetComponents_iff
    (endEdge : source.incidence.TopEnd) :
    target.EdgeInMoleculeComponents (deletion.selectedTargetComponents components)
        (deletion.topEndEquiv endEdge).1 ↔
      source.EdgeInMoleculeComponents components endEdge.1 := by
  rw [deletion.topEndEquiv_edge]
  exact deletion.edgeIn_selectedTargetComponents_iff components endEdge.1

/-- Exact internal-link selection requires and preserves BOTH endpoints. -/
theorem initialLinkIn_selectedTargetComponents_iff (link : source.incidence.Link) :
    deletion.linkEquiv link ∈ target.initialLinksInternalToMoleculeComponents
        (deletion.selectedTargetComponents components) ↔
      link ∈ source.initialLinksInternalToMoleculeComponents components := by
  have incident_iff (endEdge : source.incidence.BottomEnd) :
      deletion.bottomEndEquiv endEdge ∈ target.links.linkEnds (deletion.linkEquiv link) ↔
        endEdge ∈ source.links.linkEnds link := by
    rw [deletion.linkEnds_map, Sym2.mem_map]
    constructor
    · rintro ⟨other, hother, heq⟩
      exact (deletion.bottomEndEquiv.injective heq) ▸ hother
    · intro hend
      exact ⟨endEdge, hend, rfl⟩
  rw [target.mem_initialLinksInternalToMoleculeComponents_iff,
    source.mem_initialLinksInternalToMoleculeComponents_iff]
  constructor
  · intro hinternal sourceEnd hincident
    apply (deletion.bottomEndIn_selectedTargetComponents_iff components sourceEnd).mp
    exact hinternal (deletion.bottomEndEquiv sourceEnd)
      ((incident_iff sourceEnd).mpr hincident)
  · intro hinternal targetEnd hincident
    let sourceEnd := deletion.bottomEndEquiv.symm targetEnd
    have htargetEnd : deletion.bottomEndEquiv sourceEnd = targetEnd :=
      deletion.bottomEndEquiv.apply_symm_apply targetEnd
    rw [← htargetEnd] at hincident ⊢
    apply (deletion.bottomEndIn_selectedTargetComponents_iff components sourceEnd).mpr
    exact hinternal sourceEnd ((incident_iff sourceEnd).mp hincident)

/-- The actual surgery equivalence on selected ambient bottom ends. -/
def selectedBottomEndEquiv :
    ComponentRestrictionBottomEnd source components ≃
      ComponentRestrictionBottomEnd target (deletion.selectedTargetComponents components) :=
  Equiv.subtypeEquiv deletion.bottomEndEquiv (fun endEdge =>
    (deletion.bottomEndIn_selectedTargetComponents_iff components endEdge).symm)

/-- The actual surgery equivalence on selected ambient top ends. -/
def selectedTopEndEquiv :
    ComponentRestrictionTopEnd source components ≃
      ComponentRestrictionTopEnd target (deletion.selectedTargetComponents components) :=
  Equiv.subtypeEquiv deletion.topEndEquiv (fun endEdge =>
    (deletion.topEndIn_selectedTargetComponents_iff components endEdge).symm)

/-- The actual surgery equivalence on exact internal initial-link carriers. -/
def selectedLinkEquiv :
    ComponentRestrictionLink source components ≃
      ComponentRestrictionLink target (deletion.selectedTargetComponents components) :=
  Equiv.subtypeEquiv deletion.linkEquiv (fun link =>
    (deletion.initialLinkIn_selectedTargetComponents_iff components link).symm)

/-- The full selected unordered endpoint pair commutes with the actual
selected link and bottom-end equivalences. -/
theorem selectedLinkEquiv_linkEnds (link : ComponentRestrictionLink source components) :
    (deletion.selectedLinkEquiv components link).linkEnds =
      Sym2.map (deletion.selectedBottomEndEquiv components) link.linkEnds := by
  apply Sym2.map.injective Subtype.val_injective
  rw [ComponentRestrictionLink.linkEnds_map_val]
  change target.links.linkEnds (deletion.linkEquiv link.1) = _
  rw [deletion.linkEnds_map]
  calc
    Sym2.map deletion.bottomEndEquiv (source.links.linkEnds link.1) =
        Sym2.map deletion.bottomEndEquiv (Sym2.map Subtype.val link.linkEnds) := by
      exact congrArg (Sym2.map deletion.bottomEndEquiv)
        (ComponentRestrictionLink.linkEnds_map_val link).symm
    _ = Sym2.map Subtype.val
        (Sym2.map (deletion.selectedBottomEndEquiv components) link.linkEnds) := by
      induction link.linkEnds using Sym2.inductionOn with
      | _ first second => rfl

private abbrev sourceRestriction :=
  canonicalComponentRestrictionRealization deletion.sourceWellFormed components

private abbrev targetRestriction :=
  canonicalComponentRestrictionRealization deletion.targetWellFormed
    (deletion.selectedTargetComponents components)

variable (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)

/-- All five actual restricted carriers form an exact raw-incidence
isomorphism when the supplied deletion site is outside the selected union. -/
def componentRestrictionIncidenceIsoOfSiteNotSelected :
    RawIncidenceIso
      (componentRestrictionData source deletion.sourceWellFormed components).incidence
      (componentRestrictionData target deletion.targetWellFormed
        (deletion.selectedTargetComponents components)).incidence where
  atomEquiv := (sourceRestriction deletion components).atomEquiv.symm.trans
    ((deletion.selectedAtomEquivOfSiteNotSelected components houtside).trans
      (targetRestriction deletion components).atomEquiv)
  edgeEquiv := (sourceRestriction deletion components).edgeEquiv.symm.trans
    ((deletion.selectedEdgeEquivOfSiteNotSelected components houtside).trans
      (targetRestriction deletion components).edgeEquiv)
  portEquiv := (sourceRestriction deletion components).portEquiv.symm.trans
    ((deletion.selectedPortEquivOfSiteNotSelected components houtside).trans
      (targetRestriction deletion components).portEquiv)
  lineEquiv := (sourceRestriction deletion components).lineEquiv.symm.trans
    ((deletion.selectedLineEquiv components).trans
      (targetRestriction deletion components).lineEquiv)
  linkEquiv := (sourceRestriction deletion components).linkEquiv.symm.trans
    ((deletion.selectedLinkEquiv components).trans
      (targetRestriction deletion components).linkEquiv)
  atomKind_map atom := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).atomEquiv.surjective atom
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).atomKind_map,
      (sourceRestriction deletion components).atomKind_map]
    exact deletion.atomKind_map
      ⟨retained.1, deletion.selectedAtom_ne_site_of_site_not_selected
        components houtside retained⟩
  edgeForm_map edge := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).edgeEquiv.surjective edge
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).edgeForm_map,
      (sourceRestriction deletion components).edgeForm_map]
    exact deletion.selectedEdgeEquivOfSiteNotSelected_edgeForm components houtside retained
  portEdge_map port := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).portEquiv.surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).portEdge_map,
      (sourceRestriction deletion components).portEdge_map, Equiv.symm_apply_apply]
    apply congrArg (targetRestriction deletion components).edgeEquiv
    apply Subtype.ext
    exact deletion.portEdge_map
      ⟨retained.1, deletion.selectedPort_not_at_site_of_site_not_selected
        components houtside retained⟩
  portAtom_map port := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).portEquiv.surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).portAtom_map,
      (sourceRestriction deletion components).portAtom_map, Equiv.symm_apply_apply]
    apply congrArg (targetRestriction deletion components).atomEquiv
    apply Subtype.ext
    exact deletion.portAtom_map
      ⟨retained.1, deletion.selectedPort_not_at_site_of_site_not_selected
        components houtside retained⟩
  portSide_map port := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).portEquiv.surjective port
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).portSide_map,
      (sourceRestriction deletion components).portSide_map]
    exact deletion.portSide_map
      ⟨retained.1, deletion.selectedPort_not_at_site_of_site_not_selected
        components houtside retained⟩
  lineOfEdge_map edge := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).edgeEquiv.surjective edge
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).lineOfEdge_map,
      (sourceRestriction deletion components).lineOfEdge_map, Equiv.symm_apply_apply]
    apply congrArg (targetRestriction deletion components).lineEquiv
    apply Subtype.ext
    exact deletion.lineOfEdge_map retained.1

/-- The bottom-end map induced by the raw isomorphism is the actual
surgery bottom-end map on selected ends, through the two naming maps. -/
theorem componentRestrictionIncidenceIsoOfSiteNotSelected_bottomEnd
    (endEdge : ComponentRestrictionBottomEnd source components) :
    (deletion.componentRestrictionIncidenceIsoOfSiteNotSelected components houtside
      ).bottomEndEquiv ((sourceRestriction deletion components).bottomEndEquiv endEdge) =
      (targetRestriction deletion components).bottomEndEquiv
        (deletion.selectedBottomEndEquiv components endEdge) := by
  apply Subtype.ext
  rw [RawIncidenceIso.coe_bottomEndEquiv,
    (sourceRestriction deletion components).bottomEndEquiv_edge,
    (targetRestriction deletion components).bottomEndEquiv_edge]
  simp only [componentRestrictionIncidenceIsoOfSiteNotSelected,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  apply congrArg (targetRestriction deletion components).edgeEquiv
  apply Subtype.ext
  exact (deletion.bottomEndEquiv_edge endEdge.1).symm

/-- The top-end map induced by the raw isomorphism is likewise the actual
selected surgery top-end map, including free, fixed, and empty end status. -/
theorem componentRestrictionIncidenceIsoOfSiteNotSelected_topEnd
    (endEdge : ComponentRestrictionTopEnd source components) :
    (deletion.componentRestrictionIncidenceIsoOfSiteNotSelected components houtside
      ).topEndEquiv ((sourceRestriction deletion components).topEndEquiv endEdge) =
      (targetRestriction deletion components).topEndEquiv
        (deletion.selectedTopEndEquiv components endEdge) := by
  apply Subtype.ext
  rw [RawIncidenceIso.coe_topEndEquiv,
    (sourceRestriction deletion components).topEndEquiv_edge,
    (targetRestriction deletion components).topEndEquiv_edge]
  simp only [componentRestrictionIncidenceIsoOfSiteNotSelected,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  apply congrArg (targetRestriction deletion components).edgeEquiv
  apply Subtype.ext
  exact (deletion.topEndEquiv_edge endEdge.1).symm

/-- A deletion outside the selected original component union preserves the
ENTIRE canonical restriction as full molecule data. In particular every
initial link internal to the union, including cross-component links, is
preserved with its exact unordered endpoint pair. -/
def componentRestrictionDataIsoOfSiteNotSelected :
    MoleculeDataIso
      (componentRestrictionData source deletion.sourceWellFormed components)
      (componentRestrictionData target deletion.targetWellFormed
        (deletion.selectedTargetComponents components)) where
  incidenceIso := deletion.componentRestrictionIncidenceIsoOfSiteNotSelected components houtside
  bounds_eq := (sourceRestriction deletion components).bounds_eq.symm.trans
    (deletion.bounds_eq.trans (targetRestriction deletion components).bounds_eq)
  atomLayer_map atom := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).atomEquiv.surjective atom
    simp only [componentRestrictionIncidenceIsoOfSiteNotSelected,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).atomLayer_map,
      (sourceRestriction deletion components).atomLayer_map]
    simp only [AtomLayer.val_cast]
    rw [deletion.selectedAtomEquivOfSiteNotSelected_apply_coe]
    simpa only [AtomLayer.val_cast] using congrArg Subtype.val
      (deletion.atomLayer_map
        ⟨retained.1, deletion.selectedAtom_ne_site_of_site_not_selected
          components houtside retained⟩)
  startLayer_map line := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).lineEquiv.surjective line
    simp only [componentRestrictionIncidenceIsoOfSiteNotSelected,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).startLayer_map,
      (sourceRestriction deletion components).startLayer_map]
    simp only [AtomLayer.val_cast]
    rw [deletion.selectedLineEquiv_coe]
    simpa only [AtomLayer.val_cast] using
      congrArg Subtype.val (deletion.startLayer_map retained.1)
  finishLayer_map line := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).lineEquiv.surjective line
    simp only [componentRestrictionIncidenceIsoOfSiteNotSelected,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [(targetRestriction deletion components).finishLayer_map,
      (sourceRestriction deletion components).finishLayer_map]
    simp only [FinishLayer.exactCode_cast]
    rw [deletion.selectedLineEquiv_coe]
    simpa only [FinishLayer.exactCode_cast] using
      congrArg FinishLayer.exactCode (deletion.finishLayer_map retained.1)
  linkEnds_map link := by
    obtain ⟨retained, rfl⟩ := (sourceRestriction deletion components).linkEquiv.surjective link
    have hlink :
        (deletion.componentRestrictionIncidenceIsoOfSiteNotSelected components houtside
          ).linkEquiv ((sourceRestriction deletion components).linkEquiv retained) =
        (targetRestriction deletion components).linkEquiv
          (deletion.selectedLinkEquiv components retained) := by
      simp only [componentRestrictionIncidenceIsoOfSiteNotSelected,
        Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hlink, (targetRestriction deletion components).linkEnds_map,
      deletion.selectedLinkEquiv_linkEnds, (sourceRestriction deletion components).linkEnds_map,
      Sym2.map_map, Sym2.map_map]
    apply Sym2.map_congr
    intro endEdge _
    exact (deletion.componentRestrictionIncidenceIsoOfSiteNotSelected_bottomEnd
      components houtside endEdge).symm

/-- Decoding an isomorphic target edge gives exactly the supplied surgery
edge map of the decoded original edge. -/
theorem componentRestrictionDataIsoOfSiteNotSelected_edge_source
    (edge : (componentRestrictionData source deletion.sourceWellFormed components
      ).incidence.Edge) :
    ((targetRestriction deletion components).edgeEquiv.symm
      ((deletion.componentRestrictionDataIsoOfSiteNotSelected components houtside
        ).incidenceIso.edgeEquiv edge)).1 =
      deletion.edgeMap ((sourceRestriction deletion components).edgeEquiv.symm edge).1 := by
  simp only [componentRestrictionDataIsoOfSiteNotSelected,
    componentRestrictionIncidenceIsoOfSiteNotSelected,
    Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

/-- Decoding an isomorphic target particle line gives exactly the supplied
surgery line equivalence of the decoded original line. -/
theorem componentRestrictionDataIsoOfSiteNotSelected_line_source
    (line : (componentRestrictionData source deletion.sourceWellFormed components
      ).incidence.Line) :
    ((targetRestriction deletion components).lineEquiv.symm
      ((deletion.componentRestrictionDataIsoOfSiteNotSelected components houtside
        ).incidenceIso.lineEquiv line)).1 =
      deletion.lineEquiv ((sourceRestriction deletion components).lineEquiv.symm line).1 := by
  simp only [componentRestrictionDataIsoOfSiteNotSelected,
    componentRestrictionIncidenceIsoOfSiteNotSelected,
    Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

end ODeletion

end

end Boltzmann.Molecule
