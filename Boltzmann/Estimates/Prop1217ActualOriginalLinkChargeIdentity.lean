module

public import Boltzmann.Molecule.Section10.InitialLinkBottomReaders
public import Boltzmann.Molecule.Cutting.Prop123Count
public import Boltzmann.Estimates.Prop1218ActualPrefixLinkReader
public import Boltzmann.Estimates.Prop1217ActualFreeEffectivePairs
public import Boltzmann.Estimates.Prop1217ActualOutputOriginalLink

/-!
# Literal original links as the actual retained-charge identity carrier

The original canonical pairs themselves form a replacement candidate when
the source has its actual regular at-most-two qualification. Its supported
carrier contains linked lines only; isolated selected gains remain separate.
The actual deletion prefix preserves the qualification by its genuine Link
and bottom-end equivalences. Both reached original endpoints construct an
internal whole-cut Link and then a link of its actual free restriction.
This supplies the link membership needed by the same-half charge consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutInheritedEnds

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem canonical_original_bottom_pair
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (link : M.data.incidence.Link) :
    Sym2.map (initialLinkReplacementBottomEmbedding M lowest)
        (equation571CanonicalInitialLinkPair M link) = M.data.links.linkEnds link := by
  apply Sym2.map.injective M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change Sym2.map M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm
      (Sym2.map (initialLinkReplacementBottomEmbedding M lowest)
        (equation571CanonicalInitialLinkPair M link)) =
    M.data.links.linkLines M.wellFormed.lineEndWellFormed link
  rw [Sym2.map_map]
  change Sym2.map (fun vertex => M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm
      (M.wellFormed.lineEndWellFormed.lineEquivBottomEnd
        (equation571InitialSupportBottomLineEmbedding M lowest vertex).val))
      (equation571CanonicalInitialLinkPair M link) = _
  simp only [Equiv.symm_apply_apply]
  exact (equation571CanonicalInitialLinkPair_map_line M lowest link).symm

private theorem canonical_original_incident_card
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) :
    (initialLinkNeighbors (equation571CanonicalInitialLinkPairs M) vertex).card =
      (M.data.linksAt (initialLinkReplacementBottomEmbedding M lowest vertex)).card := by
  let embedding := initialLinkReplacementBottomEmbedding M lowest
  have incident (link : M.data.incidence.Link) :
      embedding vertex ∈ M.data.links.linkEnds link ↔
        vertex ∈ equation571CanonicalInitialLinkPair M link := by
    rw [← canonical_original_bottom_pair M lowest link]
    constructor
    · intro belongs
      obtain ⟨other, member, same⟩ := Sym2.mem_map.mp belongs
      exact embedding.injective same ▸ member
    · intro belongs
      exact Sym2.mem_map.mpr ⟨vertex, belongs, rfl⟩
  have rawImage : (M.data.linksAt (embedding vertex)).image
      (equation571CanonicalInitialLinkPair M) =
      (equation571CanonicalInitialLinkPairs M).filter (fun pair => vertex ∈ pair) := by
    ext pair
    constructor
    · intro belongs
      obtain ⟨link, member, rfl⟩ := Finset.mem_image.mp belongs
      refine Finset.mem_filter.mpr ⟨?_, (incident link).mp (Finset.mem_filter.mp member).2⟩
      exact Finset.mem_image.mpr ⟨link, M.data.incidence.mem_linkFinset link, rfl⟩
    · intro belongs
      obtain ⟨member, atVertex⟩ := Finset.mem_filter.mp belongs
      obtain ⟨link, _member, rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_image.mpr ⟨link,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (incident link).mpr atVertex⟩, rfl⟩
  have neighborImage :
      (initialLinkNeighbors (equation571CanonicalInitialLinkPairs M) vertex).image
          (Sym2.mk vertex) =
        (equation571CanonicalInitialLinkPairs M).filter (fun pair => vertex ∈ pair) := by
    ext pair
    constructor
    · intro belongs
      obtain ⟨other, member, rfl⟩ := Finset.mem_image.mp belongs
      exact Finset.mem_filter.mpr
        ⟨(mem_initialLinkNeighbors _ _ _).mp member, Sym2.mem_mk_left _ _⟩
    · intro belongs
      obtain ⟨member, atVertex⟩ := Finset.mem_filter.mp belongs
      obtain ⟨other, rfl⟩ := Sym2.mem_iff_exists.mp atVertex
      exact Finset.mem_image.mpr ⟨other, (mem_initialLinkNeighbors _ _ _).mpr member, rfl⟩
  have rawCard := congrArg Finset.card rawImage
  rw [Finset.card_image_of_injective _ (equation571CanonicalInitialLinkPair_injective M),
    ← neighborImage, Finset.card_image_of_injective _
      (show Function.Injective (Sym2.mk vertex) from (Sym2.mkEmbedding vertex).injective)] at rawCard
  exact rawCard.symm

/-- The actual regular original links themselves are an identity candidate.
Full support supplies the lower degree bound, including empty support. -/
def q1217OriginalLinkIdentityReplacement
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (loopless : M.data.LinksLoopless)
    (regular : M.data.AtMostTwoLinksPerEnd) :
    InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)) where
  pairs := equation571CanonicalInitialLinkPairs M
  loopFree pair belongs := by
    obtain ⟨link, _member, rfl⟩ := Finset.mem_image.mp belongs
    intro diagonal
    apply loopless link
    rw [← canonical_original_bottom_pair M lowest link]
    exact (Sym2.isDiag_map (initialLinkReplacementBottomEmbedding M lowest).injective).mpr diagonal
  degree vertex := by
    obtain ⟨pair, belongs, incident⟩ := equation571CanonicalInitialLinkPairs_fullSupport M vertex
    obtain ⟨other, rfl⟩ := Sym2.mem_iff_exists.mp incident
    have positive : 0 < (initialLinkNeighbors (equation571CanonicalInitialLinkPairs M) vertex).card :=
      Finset.card_pos.mpr ⟨other, (mem_initialLinkNeighbors _ _ _).mpr belongs⟩
    have upper : (initialLinkNeighbors (equation571CanonicalInitialLinkPairs M) vertex).card ≤ 2 := by
      rw [canonical_original_incident_card M lowest vertex]
      exact regular _
    omega

/-- This particular candidate has every literal original bottom pair and
no replacement pair, unsupported endpoint, or isolated-gain pair. -/
theorem q1217_actual_original_link_identity_bottom_pairs
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (loopless : M.data.LinksLoopless)
    (regular : M.data.AtMostTwoLinksPerEnd) :
    initialLinkReplacementBottomPairs M lowest
      (q1217OriginalLinkIdentityReplacement M lowest loopless regular) = M.data.links.linkPairFinset := by
  change (equation571CanonicalInitialLinkPairs M).image
    (Sym2.map (initialLinkReplacementBottomEmbedding M lowest)) = _
  unfold equation571CanonicalInitialLinkPairs InitialLinkData.linkPairFinset
  rw [Finset.image_image]
  congr 1
  funext link
  exact canonical_original_bottom_pair M lowest link

/-- Transport original loop exclusion and the actual regular degree bound
through the same completed prefix's Link identities and endpoint law. -/
theorem q1217_actual_prefix_original_link_qualification
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (loopless : source.LinksLoopless) (regular : source.AtMostTwoLinksPerEnd) :
    target.LinksLoopless ∧ target.AtMostTwoLinksPerEnd := by
  let ends := q1218_actual_prefix_bottomEndEquiv trace
  let links := q1218_actual_prefix_linkEquiv trace
  have cardSame (bottom : source.incidence.BottomEnd) :
      (source.linksAt bottom).card = (target.linksAt (ends bottom)).card := by
    apply Finset.card_bijective links links.bijective
    intro link
    simp only [MoleculeData.linksAt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [q1218_actual_prefix_linkEnds]
    constructor
    · intro belongs
      exact Sym2.mem_map.mpr ⟨bottom, belongs, rfl⟩
    · intro belongs
      obtain ⟨original, incident, same⟩ := Sym2.mem_map.mp belongs
      exact ends.injective same ▸ incident
  constructor
  · intro link diagonal
    obtain ⟨original, rfl⟩ := links.surjective link
    change (target.links.linkEnds (q1218_actual_prefix_linkEquiv trace original)).IsDiag at diagonal
    rw [q1218_actual_prefix_linkEnds] at diagonal
    exact loopless original ((Sym2.isDiag_map ends.injective).mp diagonal)
  · intro bottom
    calc
      (target.linksAt bottom).card = (source.linksAt (ends.symm bottom)).card := by
        simpa only [Equiv.apply_symm_apply] using (cardSame (ends.symm bottom)).symm
      _ ≤ 2 := regular _

private theorem reached_original_link_retained
    (data : MoleculeData) (wf : data.WellFormed) (A : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ A →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (pair : Sym2 data.incidence.BottomEnd)
    (both : ∀ ending ∈ pair,
      data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val))
    (link : data.incidence.Link) (endpoints : data.links.linkEnds link = pair) :
    ∃ native : (generalCutOutputData data wf A true).incidence.Link,
      q1217_actual_output_original_link data wf A true native = link ∧
      (generalCutOutputData data wf A true).links.linkEnds native =
        Sym2.map (q1217ActualReachedBottomEmbedding data wf A closed)
          (pair.pmap Subtype.mk both) := by
  let whole := generalCutData data wf A
  let components := generalCutOutputComponents data wf A true
  let restriction := generalCutOutputRealization data wf A true
  let embedding := generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A
  have internal : link ∈ whole.initialLinksInternalToMoleculeComponents components := by
    apply (whole.mem_initialLinksInternalToMoleculeComponents_iff components link).mpr
    intro ending incident
    change ending ∈ Sym2.map embedding (data.links.linkEnds link) at incident
    obtain ⟨original, member, rfl⟩ := Sym2.mem_map.mp incident
    change whole.incidence.moleculeComponentOfEdge (embedding original).val ∈ components
    exact (generalCutOutput_component_mem_iff data wf A true _).mpr
      (decide_eq_true (q1217_actual_reached_bottom_free data wf A closed original
        (both original (endpoints ▸ member))))
  let retained : ComponentRestrictionLink whole components := ⟨link, internal⟩
  let native := restriction.linkEquiv retained
  have original : q1217_actual_output_original_link data wf A true native = link := by
    change (restriction.linkEquiv.symm (restriction.linkEquiv retained)).val = link
    rw [Equiv.symm_apply_apply]
  refine ⟨native, original, ?_⟩
  have decoderInjective : Function.Injective
      (fun ending : (generalCutOutputData data wf A true).incidence.BottomEnd =>
        (restriction.bottomEndEquiv.symm ending).val) :=
    Subtype.val_injective.comp restriction.bottomEndEquiv.symm.injective
  apply Sym2.map.injective decoderInjective
  rw [q1217_actual_output_original_link_pair, original, endpoints]
  symm
  rw [Sym2.map_map]
  have decoder :
      (fun ending : {ending : data.incidence.BottomEnd //
          data.incidence.LineIntersectsAtomSet A (data.incidence.lineOfEdge ending.val)} =>
        (restriction.bottomEndEquiv.symm
          (q1217ActualReachedBottomEmbedding data wf A closed ending)).val) =
      fun ending => embedding ending.val := by
    funext ending
    exact congrArg Subtype.val (restriction.bottomEndEquiv.symm_apply_apply _)
  change Sym2.map (fun ending => (restriction.bottomEndEquiv.symm
      (q1217ActualReachedBottomEmbedding data wf A closed ending)).val)
      (pair.pmap Subtype.mk both) = Sym2.map embedding pair
  rw [decoder]
  calc
    _ = Sym2.map embedding (Sym2.map Subtype.val (pair.pmap Subtype.mk both)) := by
      rw [Sym2.map_map]
      rfl
    _ = _ := by rw [Sym2.pmap_subtype_map_subtypeVal]

/-- Every reached OWN identity of this original-link candidate is a link
of the SAME actual free output. The proof constructs its retained raw Link
through the complete-component restriction, in the reverse direction. -/
theorem q1217_actual_original_link_identity_free_pair
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (loopless : M.data.LinksLoopless)
    (regular : M.data.AtMostTwoLinksPerEnd) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (edge : q1217ActualFreeEffectiveEdge M lowest A
      (q1217OriginalLinkIdentityReplacement M lowest loopless regular)) :
    q1217ActualFreeEffectiveEndpoints M lowest A closed
        (q1217OriginalLinkIdentityReplacement M lowest loopless regular) edge ∈
      (generalCutOutputData M.data M.wellFormed A true).links.linkPairFinset := by
  let candidate := q1217OriginalLinkIdentityReplacement M lowest loopless regular
  let pair := initialLinkReplacementBottomEndpoints M lowest candidate edge.val
  have paired : pair ∈ initialLinkReplacementBottomPairs M lowest candidate :=
    Finset.mem_image.mpr ⟨edge.val.val, edge.val.property, rfl⟩
  rw [q1217_actual_original_link_identity_bottom_pairs] at paired
  obtain ⟨link, endpoints⟩ := (InitialLinkData.mem_linkPairFinset _ _).mp paired
  obtain ⟨native, _original, nativeEnds⟩ := reached_original_link_retained M.data M.wellFormed
    A closed pair edge.property link endpoints
  exact (InitialLinkData.mem_linkPairFinset _ _).mpr ⟨native, nativeEnds⟩

end

end Boltzmann.HardSphere
