module

public import Boltzmann.Molecule.OCreationDeletedClusters
public import Boltzmann.Molecule.ComponentRestriction

/-!
# Exact selected edge carriers under one O-deletion

A complete molecule component can split when an O-atom is deleted. The
target components belonging to an original selected union are therefore
defined by the literal image of its selected edges under the supplied
deletion map, not by a purported equivalence of complete components.

Target complete connectivity reflects through the actual deletion edge map.
This proves exact selected-edge membership and surjectivity of the resulting
map between the two retained edge carriers. All four removed edges have the
same selection status as the deleted atom. In particular, if that atom is
outside the original selection, the actual restricted edge map is an
equivalence and preserves every selected edge form.

The results require only an actual O-deletion and an arbitrary finite set
of original complete components. They do not assert a restricted molecule
data isomorphism, an inside-site local deletion, a deletion-chain square,
or any prescribed-flow identity. Initial-link and other carrier transport
are not replaced by cardinality arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace ODeletion

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- A target incidence step lifts to complete source connectivity. The
lifted edges may differ from the chosen preimages, but equal edge-map
images already imply source deleted-cluster connectivity. -/
private theorem sameMoleculeComponent_of_moleculeEdgeAdjacent_map
    {first second : source.incidence.Edge}
    (hadjacent : target.incidence.MoleculeEdgeAdjacent
      (deletion.edgeMap first) (deletion.edgeMap second)) :
    source.incidence.SameMoleculeComponent first second := by
  rcases hadjacent with
    ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
  obtain ⟨firstLift, hfirstLift, hfirstMap⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target atom firstSide
      (deletion.edgeMap first) hfirst
  obtain ⟨secondLift, hsecondLift, hsecondMap⟩ :=
    deletion.exists_edgeAtAtomOnSide_of_target atom secondSide
      (deletion.edgeMap second) hsecond
  have hlifted : source.incidence.SameMoleculeComponent firstLift secondLift :=
    Relation.EqvGen.rel _ _
      ⟨(deletion.atomEquiv.symm atom).1, firstSide, secondSide,
        hfirstLift, hsecondLift⟩
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _
      (deletion.sameDeletedCluster_of_edgeMap_eq hfirstMap).sameMoleculeComponent)
    (Relation.EqvGen.trans _ _ _ hlifted
      (deletion.sameDeletedCluster_of_edgeMap_eq hsecondMap).sameMoleculeComponent)

/-- Complete connectivity in the target reflects to source connectivity
between any actual edge-map preimages. No converse is claimed: deleting
an O-atom can split a complete component. -/
theorem sameMoleculeComponent_of_target
    {targetFirst targetSecond : target.incidence.Edge}
    (hsame : target.incidence.SameMoleculeComponent targetFirst targetSecond) :
    ∀ (first second : source.incidence.Edge),
      deletion.edgeMap first = targetFirst →
      deletion.edgeMap second = targetSecond →
      source.incidence.SameMoleculeComponent first second := by
  induction hsame with
  | rel targetFirst targetSecond hadjacent =>
      intro first second hfirst hsecond
      apply deletion.sameMoleculeComponent_of_moleculeEdgeAdjacent_map
      simpa only [hfirst, hsecond] using hadjacent
  | refl targetEdge =>
      intro first second hfirst hsecond
      exact (deletion.sameDeletedCluster_of_edgeMap_eq
        (hfirst.trans hsecond.symm)).sameMoleculeComponent
  | symm targetFirst targetSecond _ ih =>
      intro first second hfirst hsecond
      exact Relation.EqvGen.symm _ _
        (ih second first hsecond hfirst)
  | trans targetFirst targetSecond targetThird _ _ ihFirst ihSecond =>
      intro first third hfirst hthird
      obtain ⟨second, hsecond⟩ := deletion.edgeMap_surjective targetSecond
      exact Relation.EqvGen.trans _ _ _
        (ihFirst first second hfirst hsecond)
        (ihSecond second third hsecond hthird)

/-- Specialization of target-connectivity reflection to two supplied source
edges and their literal deletion images. -/
theorem sameMoleculeComponent_of_edgeMap
    {first second : source.incidence.Edge}
    (hsame : target.incidence.SameMoleculeComponent
      (deletion.edgeMap first) (deletion.edgeMap second)) :
    source.incidence.SameMoleculeComponent first second :=
  deletion.sameMoleculeComponent_of_target hsame first second rfl rfl

variable (components : Finset source.incidence.MoleculeComponent)

/-- All target complete components met by the actual deletion images of
the selected original edges. A single source component may contribute
several target components, and the empty selection remains empty. -/
def selectedTargetComponents : Finset target.incidence.MoleculeComponent :=
  (source.edgesInMoleculeComponents components).image
    (fun edge => target.incidence.moleculeComponentOfEdge (deletion.edgeMap edge))

/-- The actual deletion edge map preserves and reflects membership in the
selected original union and its exact target component image. -/
theorem edgeIn_selectedTargetComponents_iff (edge : source.incidence.Edge) :
    target.EdgeInMoleculeComponents (deletion.selectedTargetComponents components)
        (deletion.edgeMap edge) ↔
      source.EdgeInMoleculeComponents components edge := by
  change target.incidence.moleculeComponentOfEdge (deletion.edgeMap edge) ∈
      (source.edgesInMoleculeComponents components).image
        (fun other => target.incidence.moleculeComponentOfEdge
          (deletion.edgeMap other)) ↔
    source.EdgeInMoleculeComponents components edge
  constructor
  · intro htarget
    obtain ⟨other, hother, howner⟩ := Finset.mem_image.mp htarget
    have hsourceOwner : source.incidence.moleculeComponentOfEdge other =
        source.incidence.moleculeComponentOfEdge edge :=
      (source.incidence.moleculeComponentOfEdge_eq_iff other edge).mpr
        (deletion.sameMoleculeComponent_of_edgeMap
          ((target.incidence.moleculeComponentOfEdge_eq_iff
            (deletion.edgeMap other) (deletion.edgeMap edge)).mp howner))
    have hselected :=
      (source.mem_edgesInMoleculeComponents_iff components other).mp hother
    change source.incidence.moleculeComponentOfEdge other ∈ components at hselected
    change source.incidence.moleculeComponentOfEdge edge ∈ components
    exact hsourceOwner ▸ hselected
  · intro hsource
    exact Finset.mem_image.mpr
      ⟨edge, (source.mem_edgesInMoleculeComponents_iff components edge).mpr hsource, rfl⟩

/-- The actual deletion map restricted to the two exact selected edge
carriers. This need not be injective when the deleted atom is selected. -/
def selectedEdgeMap (edge : ComponentRestrictionEdge source components) :
    ComponentRestrictionEdge target (deletion.selectedTargetComponents components) :=
  ⟨deletion.edgeMap edge.1,
    (target.mem_edgesInMoleculeComponents_iff
      (deletion.selectedTargetComponents components) (deletion.edgeMap edge.1)).mpr
        ((deletion.edgeIn_selectedTargetComponents_iff components edge.1).mpr
          ((source.mem_edgesInMoleculeComponents_iff components edge.1).mp edge.2))⟩

/-- The restricted map has the literal original edge map as its reader. -/
@[simp]
theorem selectedEdgeMap_coe (edge : ComponentRestrictionEdge source components) :
    (deletion.selectedEdgeMap components edge).1 = deletion.edgeMap edge.1 :=
  rfl

/-- Every edge in the selected target union has an actual selected source
preimage. The preimage is supplied by the original certified deletion. -/
theorem selectedEdgeMap_surjective :
    Function.Surjective (deletion.selectedEdgeMap components) := by
  intro targetEdge
  obtain ⟨sourceEdge, hmap⟩ := deletion.edgeMap_surjective targetEdge.1
  have htarget : target.EdgeInMoleculeComponents
      (deletion.selectedTargetComponents components) (deletion.edgeMap sourceEdge) := by
    rw [hmap]
    exact (target.mem_edgesInMoleculeComponents_iff
      (deletion.selectedTargetComponents components) targetEdge.1).mp targetEdge.2
  let selectedSource : ComponentRestrictionEdge source components :=
    ⟨sourceEdge,
      (source.mem_edgesInMoleculeComponents_iff components sourceEdge).mpr
        ((deletion.edgeIn_selectedTargetComponents_iff components sourceEdge).mp htarget)⟩
  refine ⟨selectedSource, ?_⟩
  apply Subtype.ext
  change deletion.edgeMap sourceEdge = targetEdge.1
  exact hmap

/-- Each of the FOUR actual removed edges is selected exactly when the
deleted atom is selected. Complete-component selection retains either
all four incident identities or none of them. -/
theorem removedEdge_selected_iff_site_selected
    (edge : source.incidence.Edge) (hremoved : edge ∈ deletion.site.removedEdges) :
    source.EdgeInMoleculeComponents components edge ↔
      source.AtomInMoleculeComponents components deletion.site.atom := by
  obtain ⟨side, hincidence⟩ : ∃ side : Side,
      source.incidence.EdgeAtAtomOnSide deletion.site.atom side edge := by
    rcases (deletion.site.mem_removedEdges_iff edge).mp hremoved with
      rfl | rfl | rfl | rfl
    · exact ⟨.bottom, deletion.site.first.serial.1⟩
    · exact ⟨.top, deletion.site.first.serial.2.1⟩
    · exact ⟨.bottom, deletion.site.second.serial.1⟩
    · exact ⟨.top, deletion.site.second.serial.2.1⟩
  constructor
  · intro hselected
    exact ⟨edge, side, hselected, hincidence⟩
  · rintro ⟨other, otherSide, hselected, hotherIncidence⟩
    have hsame : source.incidence.SameMoleculeComponent other edge :=
      Relation.EqvGen.rel _ _
        ⟨deletion.site.atom, otherSide, side, hotherIncidence, hincidence⟩
    have howner :=
      (source.incidence.moleculeComponentOfEdge_eq_iff other edge).mpr hsame
    change source.incidence.moleculeComponentOfEdge other ∈ components at hselected
    change source.incidence.moleculeComponentOfEdge edge ∈ components
    exact howner ▸ hselected

/-- An outside-site deletion removes no selected source edge. -/
theorem selectedEdge_not_removed_of_site_not_selected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (edge : ComponentRestrictionEdge source components) :
    edge.1 ∉ deletion.site.removedEdges := by
  intro hremoved
  apply houtside
  exact (deletion.removedEdge_selected_iff_site_selected components edge.1 hremoved).mp
    ((source.mem_edgesInMoleculeComponents_iff components edge.1).mp edge.2)

/-- No two selected edges are identified by a deletion outside the original
selected union. This uses the certified edge-map fibers, not cardinalities. -/
theorem selectedEdgeMap_injective_of_site_not_selected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom) :
    Function.Injective (deletion.selectedEdgeMap components) := by
  intro first second heq
  apply Subtype.ext
  apply deletion.edgeMap_eq_of_retained_left
    (deletion.selectedEdge_not_removed_of_site_not_selected components houtside first)
  exact congrArg Subtype.val heq

/-- Exact retained edge equivalence for an outside-site deletion, with the
same actual edge map as its forward function. -/
def selectedEdgeEquivOfSiteNotSelected
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom) :
    ComponentRestrictionEdge source components ≃
      ComponentRestrictionEdge target (deletion.selectedTargetComponents components) :=
  Equiv.ofBijective (deletion.selectedEdgeMap components)
    ⟨deletion.selectedEdgeMap_injective_of_site_not_selected components houtside,
      deletion.selectedEdgeMap_surjective components⟩

/-- Forward literal reader of the outside-site equivalence. -/
@[simp]
theorem selectedEdgeEquivOfSiteNotSelected_apply_coe
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (edge : ComponentRestrictionEdge source components) :
    (deletion.selectedEdgeEquivOfSiteNotSelected components houtside edge).1 =
      deletion.edgeMap edge.1 :=
  rfl

/-- The inverse reader is a genuine preimage of the target edge under the
supplied surgery map. -/
theorem selectedEdgeEquivOfSiteNotSelected_symm_edgeMap
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (edge : ComponentRestrictionEdge target
      (deletion.selectedTargetComponents components)) :
    deletion.edgeMap
        ((deletion.selectedEdgeEquivOfSiteNotSelected components houtside).symm edge).1 =
      edge.1 := by
  exact congrArg Subtype.val
    ((deletion.selectedEdgeEquivOfSiteNotSelected components houtside).apply_symm_apply edge)

/-- Every selected edge form is unchanged by an outside-site deletion,
including fixed, free, and empty ends. -/
theorem selectedEdgeEquivOfSiteNotSelected_edgeForm
    (houtside : ¬ source.AtomInMoleculeComponents components deletion.site.atom)
    (edge : ComponentRestrictionEdge source components) :
    target.incidence.edgeForm
        (deletion.selectedEdgeEquivOfSiteNotSelected components houtside edge).1 =
      source.incidence.edgeForm edge.1 :=
  deletion.survivingEdgeForm_map
    ⟨edge.1,
      deletion.selectedEdge_not_removed_of_site_not_selected components houtside edge⟩

end ODeletion

end

end Boltzmann.Molecule
