module

public import Boltzmann.Molecule.InitialGainWeight
public import Boltzmann.Molecule.ComponentRestriction

/-!
# Original initial gains on exact complete-component restrictions

The retained set is the image of selected original bottom ends, including
empty ends. It is not the set of vertices which become isolated after
restriction. Exact bottom, line, layer and link transport certify the same
initial-gain decoration on the native component source used in Section 9.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Classical
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance 900] Fintype.ofFinite

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}

/-- The actual retained original marks, before applying the restriction's
bottom-end equivalence. -/
def retainedGainEnds (gain : InitialGainSet source) :
    Finset (ComponentRestrictionBottomEnd source components) :=
  Finset.univ.filter fun bottom => bottom.1 ∈ gain.ends

@[simp] theorem mem_retainedGainEnds (gain : InitialGainSet source)
    (bottom : ComponentRestrictionBottomEnd source components) :
    bottom ∈ retainedGainEnds gain ↔ bottom.1 ∈ gain.ends := by
  simp [retainedGainEnds]

/-- Layer transport is read through the original edge and its owner line.
There is no newly chosen bottom identity. -/
theorem initialGain_bottom_startLayer
    (restriction : ComponentRestrictionRealization source target components)
    (bottom : ComponentRestrictionBottomEnd source components) :
    (target.layers.startLayerOfBottomEnd (restriction.bottomEndEquiv bottom)).1 =
      (source.layers.startLayerOfBottomEnd bottom.1).1 := by
  unfold LayerData.startLayerOfBottomEnd
  rw [restriction.bottomEndEquiv_edge, restriction.lineOfEdge_map,
    restriction.startLayer_map]
  simp only [AtomLayer.val_cast, ComponentRestrictionEdge.line]

/-- A retained selected singleton remains unlinked in the exact target.
This does not mark any additional singleton created by a restriction. -/
theorem initialGain_unlinked
    (restriction : ComponentRestrictionRealization source target components)
    (gain : InitialGainSet source)
    (bottom : ComponentRestrictionBottomEnd source components)
    (member : bottom.1 ∈ gain.ends) (link : target.incidence.Link) :
    ¬ target.links.EndIncident link (restriction.bottomEndEquiv bottom) := by
  intro incident
  obtain ⟨originalLink, rfl⟩ := restriction.linkEquiv.surjective link
  change restriction.bottomEndEquiv bottom ∈
    target.links.linkEnds (restriction.linkEquiv originalLink) at incident
  rw [restriction.linkEnds_map] at incident
  obtain ⟨originalBottom, atLink, same⟩ := Sym2.mem_map.mp incident
  have equalBottom : originalBottom = bottom :=
    restriction.bottomEndEquiv.injective same
  subst originalBottom
  have sourceIncident : bottom.1 ∈ source.links.linkEnds originalLink.1 := by
    rw [← ComponentRestrictionLink.linkEnds_map_val originalLink]
    exact Sym2.mem_map.mpr ⟨bottom, atLink, rfl⟩
  exact gain.unlinked bottom.1 member originalLink.1 sourceIncident

/-- The real component source carries exactly the restriction of the
original selected gain set. No forest-isolate predicate is recomputed. -/
def restrictInitialGain
    (restriction : ComponentRestrictionRealization source target components)
    (gain : InitialGainSet source) : InitialGainSet target where
  ends := (retainedGainEnds gain).map restriction.bottomEndEquiv.toEmbedding
  lowestLayer nonempty := by
    obtain ⟨bottom, member⟩ := nonempty
    obtain ⟨original, retained, _⟩ := Finset.mem_map.mp member
    have sourceLowest := gain.lowestLayer
      ⟨original.1, (mem_retainedGainEnds gain original).mp retained⟩
    rw [← restriction.bounds_eq]
    exact sourceLowest
  startsAtOne bottom member := by
    obtain ⟨original, retained, rfl⟩ := Finset.mem_map.mp member
    exact (restriction.initialGain_bottom_startLayer original).trans
      (gain.startsAtOne original.1 ((mem_retainedGainEnds gain original).mp retained))
  unlinked bottom member link := by
    obtain ⟨original, retained, rfl⟩ := Finset.mem_map.mp member
    exact restriction.initialGain_unlinked gain original
      ((mem_retainedGainEnds gain original).mp retained) link

/-- Exact membership of the paying original identity on the physical
restricted bottom carrier. -/
@[simp] theorem mem_restrictInitialGain
    (restriction : ComponentRestrictionRealization source target components)
    (gain : InitialGainSet source)
    (bottom : ComponentRestrictionBottomEnd source components) :
    restriction.bottomEndEquiv bottom ∈ (restriction.restrictInitialGain gain).ends ↔
      bottom.1 ∈ gain.ends := by
  simp [restrictInitialGain]

@[simp] theorem restrictInitialGain_card
    (restriction : ComponentRestrictionRealization source target components)
    (gain : InitialGainSet source) :
    (restriction.restrictInitialGain gain).ends.card =
      (retainedGainEnds (components := components) gain).card := by
  exact Finset.card_map _

/-- The target scalar counts each retained original mark exactly once. -/
theorem restrictInitialGain_factor
    (restriction : ComponentRestrictionRealization source target components)
    (gain : InitialGainSet source) (d : ℕ) (epsilon : ℝ) :
    (restriction.restrictInitialGain gain).factor d epsilon =
      initialLinkFarFactor d epsilon ^
        (retainedGainEnds (components := components) gain).card := by
  simp only [InitialGainSet.factor, restrictInitialGain_card]

/-- The scalar exponent is the count of ORIGINAL selected identities in
these components, on the source bottom carrier. -/
theorem restrictInitialGain_card_eq_filter
    (restriction : ComponentRestrictionRealization source target components)
    (gain : InitialGainSet source) :
    (restriction.restrictInitialGain gain).ends.card =
      (gain.ends.filter fun bottom =>
        source.incidence.moleculeComponentOfEdge bottom.val ∈ components).card := by
  rw [restrictInitialGain_card]
  apply Finset.card_bij (fun bottom _ => bottom.val)
  · intro bottom member
    exact Finset.mem_filter.mpr ⟨(mem_retainedGainEnds gain bottom).mp member, bottom.property⟩
  · intro first _ second _ same
    exact Subtype.ext same
  · intro bottom member
    obtain ⟨marked, inside⟩ := Finset.mem_filter.mp member
    exact ⟨⟨bottom, inside⟩, (mem_retainedGainEnds gain ⟨bottom, inside⟩).mpr marked, rfl⟩

end
end Boltzmann.Molecule.ComponentRestrictionRealization
