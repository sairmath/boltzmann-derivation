module

public import Boltzmann.Estimates.Section92NormalizedRegularQualification
public import Boltzmann.Molecule.InitialGainErrorRepresentative
public import Boltzmann.Molecule.InitialGainTruncationRepresentative
public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Actual Proposition 10.1 candidates for both error classes

The original error molecule has no new endpoint-degree hypothesis. Every
member of the already produced forest-and-same-components replacement
family preserves its literal incidence, layers, labels, selected gains and
initial support. Only its actual link endpoints change. The exact error
and truncation-error clauses, including their distinct exceptional top
conditions, survive this replacement. The gain-or-one/two qualification
below is proved on these candidates, not assumed on the original source.

This is static qualification for a normalized-error I2 consumer, not the
production of its operation word, estimate (9.51), or an integral rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92NormalizedErrorQualification

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification

noncomputable section

private theorem linksAt_card_eq_replacement
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (candidate : Candidate M) (bottom : M.data.incidence.BottomEnd) :
    ((data M lowest forest candidate).linksAt bottom).card =
      ((initialLinkReplacementBottomPairs M lowest candidate.1).filter
        (fun pair => bottom ∈ pair)).card := by
  let target := data M lowest forest candidate
  let endpoints := fun link => target.links.linkEnds link
  have image : (target.linksAt bottom).image endpoints =
      (initialLinkReplacementBottomPairs M lowest candidate.1).filter
        (fun pair => bottom ∈ pair) := by
    ext pair
    constructor
    · intro member
      obtain ⟨link, belongs, rfl⟩ := Finset.mem_image.mp member
      refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp belongs).2⟩
      exact Finset.mem_image.mpr
        ⟨(linkEquiv M lowest forest candidate link).1,
          (linkEquiv M lowest forest candidate link).2, rfl⟩
    · intro member
      obtain ⟨belongs, incident⟩ := Finset.mem_filter.mp member
      obtain ⟨original, originalMember, rfl⟩ := Finset.mem_image.mp belongs
      let edge : InitialLinkReplacementEdge M candidate.1 := ⟨original, originalMember⟩
      let link := (linkEquiv M lowest forest candidate).symm edge
      have read : endpoints link = initialLinkReplacementBottomEndpoints M lowest candidate.1 edge := by
        dsimp only [endpoints, target, data, link]
        rw [Equiv.apply_symm_apply]
      refine Finset.mem_image.mpr ⟨link, ?_, read⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change bottom ∈ endpoints link
      rw [read]
      exact incident
  have card := congrArg Finset.card image
  rw [Finset.card_image_of_injective _
    (wellFormed M lowest forest candidate).initialLinkWellFormed.linkEnds_injective] at card
  exact card

/-- The exact corrected descent predicate is unchanged on every layer.
Only its initial-support alternative reads the new links, and that support
has already been proved equal to the original link-or-gain support. -/
theorem clauseDAt_iff_original
    (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule)
    (layer : AtomLayer original.molecule.data.layers.bounds) :
    (normalizedSource original lowest forest candidate).gain.Definition320ClauseDAt
        (normalizedSource original lowest forest candidate).molecule.wellFormed layer ↔
      original.gain.Definition320ClauseDAt original.molecule.wellFormed layer := by
  unfold InitialGainSet.Definition320ClauseDAt
  change (if layer = original.molecule.data.layers.bounds.bottom then
      (normalizedSource original lowest forest candidate).gain.Definition320ClauseDBottom
        (normalizedSource original lowest forest candidate).molecule.wellFormed
    else ∃ previous : AtomLayer original.molecule.data.layers.bounds,
      original.molecule.data.Definition320ClauseDAbove layer previous) ↔ _
  by_cases bottom : layer = original.molecule.data.layers.bounds.bottom
  · simp only [ite_eq_left bottom]
    unfold InitialGainSet.Definition320ClauseDBottom
    change (∀ line ∈ original.molecule.data.layers.linesCrossingAt
        original.molecule.data.layers.bounds.bottom,
      original.molecule.data.ConnectedToAnotherCrossingLine
          original.molecule.data.layers.bounds.bottom line ∨
        (∃ supported : original.molecule.data.incidence.Line,
          (normalizedSource original lowest forest candidate).gain.LineHasInitialSupport
              (normalizedSource original lowest forest candidate).molecule.wellFormed supported ∧
            original.molecule.data.incidence.LinesConnectedVia
              (original.molecule.data.layers.atomsAt original.molecule.data.layers.bounds.bottom)
              line supported) ∨
        (normalizedSource original lowest forest candidate).gain.LineHasInitialSupport
          (normalizedSource original lowest forest candidate).molecule.wellFormed line) ↔ _
    simp only [lineHasInitialSupport_iff_original]
  · simp only [ite_eq_right bottom]

/-- The actual Ferr predicate retains every strictly lower clause and the
original unique exceptional top component. -/
theorem exactIsFErrorRepresentative
    (original : InitialGainMolecule)
    (parameters : MoleculeData.Definition320Parameters)
    (member : original.ExactIsFErrorRepresentative parameters)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).ExactIsFErrorRepresentative parameters := by
  obtain ⟨_originalLowest, highest, lifespan, sizes, top, clusterBounds, forests, descent⟩ := member
  refine ⟨lowest, highest, lifespan, sizes, top, clusterBounds,
    ⟨forests.1, bottomInitialLinkGraphIsForest original.molecule lowest forest candidate⟩, ?_⟩
  intro layer lower
  exact (clauseDAt_iff_original original lowest forest candidate layer).mpr (descent layer lower)

/-- All retained Ferr top caps are on the same original incidence and
layers, in addition to the preceding exact error membership. -/
theorem exactIsFErrorRepresentativeBounded
    (original : InitialGainMolecule)
    (parameters : MoleculeData.Definition320Parameters)
    (member : original.ExactIsFErrorRepresentativeBounded parameters)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).ExactIsFErrorRepresentativeBounded
      parameters :=
  ⟨exactIsFErrorRepresentative original parameters member.1 lowest forest candidate, member.2⟩

/-- The actual Ftrc.err predicate keeps the original connected exceptional
top, its C atoms, complete line/recollision caps and their genuine excess. -/
theorem exactIsFTruncationErrorRepresentative
    (original : InitialGainMolecule)
    (parameters : MoleculeData.Definition320Parameters)
    (member : original.ExactIsFTruncationErrorRepresentative parameters)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    (normalizedSource original lowest forest candidate).ExactIsFTruncationErrorRepresentative
      parameters := by
  obtain ⟨_originalLowest, highest, lifespan, sizes, clusterBounds, layerForests,
    _originalForest, descent, top⟩ := member
  refine ⟨lowest, highest, lifespan, sizes, clusterBounds, layerForests,
    bottomInitialLinkGraphIsForest original.molecule lowest forest candidate, ?_, top⟩
  intro layer lower
  exact (clauseDAt_iff_original original lowest forest candidate layer).mpr (descent layer lower)

/-- The existing endpoint qualification type is purely geometric. Its
name does not identify an error candidate with the regular family. Both
fields are produced on the actual replacement link identities. -/
theorem candidate_linkQualification
    (original : InitialGainMolecule)
    (lowest : original.molecule.data.layers.bounds.ellLo = 1)
    (forest : original.molecule.data.BottomInitialLinkGraphIsForest original.molecule.wellFormed)
    (candidate : Candidate original.molecule) :
    Boltzmann.HardSphere.Proposition97Qualified.RegularLinkQualification
      (normalizedSource original lowest forest candidate) := by
  refine ⟨qualified_atMostTwoLinksPerEnd original lowest forest candidate, ?_⟩
  intro bottom supported
  have oldSupport :=
    (lineHasInitialSupport_iff_original original lowest forest candidate _).mp supported
  have labels : original.molecule.labels
      (original.molecule.data.incidence.lineOfEdge bottom.1) ∈
      original.gain.supportLabelSet original.molecule := by
    rcases oldSupport with linked | marked
    · exact Finset.mem_union_left _
        ((mem_initialLinkLabelSet original.molecule _).mpr ⟨_, linked, rfl⟩)
    · apply Finset.mem_union_right
      apply (InitialGainNormalization.mem_gain_labels_iff original.molecule original.gain bottom).mpr
      change original.molecule.wellFormed.lineEndWellFormed.bottomEndOf
        (original.molecule.data.incidence.lineOfEdge bottom.1) ∈ original.gain.ends at marked
      simpa only [
        original.molecule.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge] using marked
  have eight := InitialGainNormalization.clause_eight original.molecule original.gain lowest
    candidate.1 bottom labels
  change bottom ∈ original.gain.ends ∨
    ((data original.molecule lowest forest candidate).linksAt bottom).card = 1 ∨
    ((data original.molecule lowest forest candidate).linksAt bottom).card = 2
  rw [linksAt_card_eq_replacement]
  exact eight

end

end Boltzmann.Estimates.Section92NormalizedErrorQualification
