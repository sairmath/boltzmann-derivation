module

public import Boltzmann.Estimates.Prop1217ActualUnreachedInitialLines

/-!
# Pay the literal linked-partner debt on the same actual prefix

The bad endpoints are exactly the bottom ends of initially linked lines
missing the selected cut band. An EMPTY bottom end owns no atoms, so it
is already in this unreached inventory. The bottom-end/line bijection
preserves its cardinality, including empty-line components.

Original Clause B roots every original physical component. The actual
prefix transports those roots, while the original layer cluster forests
give the exact total component growth. Summing over all physical layers
charges each actual O deletion once. No top Clause D, complete ExactIsF
membership, endpoint budget, tally, or physical splitting data is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private def partnerDebtLayerEquiv {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

private theorem partnerDebtRootedCount (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer :=
    fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_clauseB M layer (clauseB layer))
  have onto : Function.Surjective collapse := by
    intro component
    obtain ⟨line, crossing, owner⟩ := roots component
    let mapped := trace.exactLayerLineEquiv layer line
    have targetCrossing : N.data.layers.LineCrossesAt mapped.val target := by
      rw [ODeletionPrefix.exactLayerLineEquiv_val]
      exact (q1213_actual_prefix_line_crosses trace layer line.val).mpr crossing
    let current := N.data.exactLayerComponentOfLine target mapped
    have rooted : current ∈ q1213RootedPhysicalComponents N.data target :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mapped, targetCrossing, rfl⟩
    refine ⟨⟨current, rooted⟩, ?_⟩
    exact (q1213_actual_component_collapse_owner trace layer line).trans owner
  have bound := Nat.card_le_card_of_surjective collapse onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

private theorem partnerDebtUnrootedCount (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := partnerDebtRootedCount M N clauseB trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

private theorem partnerDebtTotalUnrooted (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data layer).card) ≤ trace.stepCount := by
  classical
  have summed := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)))
    (fun layer _ => partnerDebtUnrootedCount M N clauseB trace layer)
  have bad : (∑ layer : AtomLayer M.data.layers.bounds,
      (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card) =
      ∑ layer : AtomLayer N.data.layers.bounds, (q1213UnrootedPhysicalComponents N.data layer).card :=
    Fintype.sum_equiv (partnerDebtLayerEquiv trace) _ _ (fun _ => rfl)
  have all : (∑ layer : AtomLayer M.data.layers.bounds,
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer))) =
      ∑ layer : AtomLayer N.data.layers.bounds, Nat.card (N.data.ExactLayerComponent layer) :=
    Fintype.sum_equiv (partnerDebtLayerEquiv trace) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, bad, all] at summed
  have growth := q1213_actual_prefix_total_complete_component_count M N trace forests
  omega

private theorem partnerDebtBottomImage (M : LabeledMolecule) (A : Finset M.data.incidence.Atom) :
    (Finset.univ.filter (fun ending : M.data.incidence.BottomEnd =>
      (∃ link : M.data.incidence.Link, ending ∈ M.data.links.linkEnds link) ∧
        (M.data.incidence.edgeForm ending.val = .emptyEnd ∨
          ¬ M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)))) =
      ((linesWithInitialLink M).filter (fun line =>
        ¬ M.data.incidence.LineIntersectsAtomSet A line)).image
          M.wellFormed.lineEndWellFormed.bottomEndOf := by
  classical
  ext ending
  constructor
  · intro included
    obtain ⟨_, ⟨link, incident⟩, invalid⟩ := Finset.mem_filter.mp included
    have supported : M.data.LineHasInitialLink M.wellFormed
        (M.data.incidence.lineOfEdge ending.val) :=
      ⟨link, (M.data.links.lineIncident_iff_exists_end M.wellFormed.lineEndWellFormed
        link _).mpr ⟨ending, incident, rfl⟩⟩
    have unreached : ¬ M.data.incidence.LineIntersectsAtomSet A
        (M.data.incidence.lineOfEdge ending.val) := by
      rcases invalid with isEmpty | unreached
      · rintro ⟨atom, _, onLine⟩
        have belongs := (M.data.incidence.mem_atomsOnLine _ atom).mpr onLine
        have bottomEmpty : M.data.incidence.edgeForm
            (M.wellFormed.lineEndWellFormed.bottomEndOf
              (M.data.incidence.lineOfEdge ending.val)).val = .emptyEnd := by
          rwa [M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
        rw [M.data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd
          M.wellFormed.linePathWellFormed _ bottomEmpty] at belongs
        exact Finset.notMem_empty atom belongs
      · exact unreached
    apply Finset.mem_image.mpr
    exact ⟨M.data.incidence.lineOfEdge ending.val,
      Finset.mem_filter.mpr ⟨(mem_linesWithInitialLink M _).mpr supported, unreached⟩,
      M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge ending⟩
  · intro included
    obtain ⟨line, member, rfl⟩ := Finset.mem_image.mp included
    obtain ⟨supported, unreached⟩ := Finset.mem_filter.mp member
    obtain ⟨link, incident⟩ := (mem_linesWithInitialLink M _).mp supported
    obtain ⟨ending, atLink, owner⟩ :=
      (M.data.links.lineIncident_iff_exists_end M.wellFormed.lineEndWellFormed link line).mp incident
    have same := M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge ending
    rw [owner] at same
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨link, ?_⟩, Or.inr ?_⟩
    · rw [same]
      exact atLink
    · simpa only [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using unreached

/-- Original layer roots and forests pay exactly the literal raw-link
incident EMPTY-or-unreached partner inventory on the same actual prefix.
The cardinal identity excludes any isolated gain decoration. -/
theorem q1217_actual_half_linked_partner_debt
    (M N : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    {gamma : ℕ} (cap : ∀ atom, R.index atom ≤ gamma + 1)
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R gamma K) :
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let bad := Finset.univ.filter (fun ending : N.data.incidence.BottomEnd =>
      (∃ link : N.data.incidence.Link, ending ∈ N.data.links.linkEnds link) ∧
        (N.data.incidence.edgeForm ending.val = .emptyEnd ∨
          ¬ N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge ending.val)))
    bad.card = (q1217HalfUnreachedInitial sel).card ∧
      bad.card ≤ q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) +
        trace.stepCount := by
  classical
  intro A bad
  have exactBad : bad = (q1217HalfUnreachedInitial sel).image
      N.wellFormed.lineEndWellFormed.bottomEndOf := partnerDebtBottomImage N A
  have bottomInjective : Function.Injective N.wellFormed.lineEndWellFormed.bottomEndOf :=
    N.wellFormed.lineEndWellFormed.lineEquivBottomEnd.injective
  have cardinal : bad.card = (q1217HalfUnreachedInitial sel).card := by
    rw [exactBad, Finset.card_image_of_injective _ bottomInjective]
  have currentLowest : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact lowest
  have subset := q1217_half_unreached_initial_subset N currentLowest R sel
  have counted := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have unionBound := Finset.card_biUnion_le (s := (Finset.univ : Finset (AtomLayer N.data.layers.bounds)))
    (t := fun layer => N.data.incidence.tr129ClauseSevenExceptions R gamma layer)
  have each := Finset.sum_le_sum (s := (Finset.univ : Finset (AtomLayer N.data.layers.bounds)))
    (fun layer _ => q1213_actual_line_exceptions_le_unrooted N.data R gamma empty cap layer)
  have total := partnerDebtTotalUnrooted M N clauseB forests trace
  refine ⟨cardinal, cardinal.le.trans ?_⟩
  exact counted.trans (Nat.add_le_add_left (unionBound.trans (each.trans total)) _)

end Boltzmann.HardSphere
