module

public import Boltzmann.Estimates.Prop1217ActualHalfSupportCharges
public import Boltzmann.Estimates.Prop1217ActualUnreachedInitialLines

/-!
# Count actual supported charges whose partner reaches the cut band

Choose the same effective pairs on actual initial-linked retained lines.
The geometric first-endpoint injection and the source-derived unreached
line inventory bound discarded partners by twice (next avoidance + actual
O steps). Every remaining partner is a nonempty original bottom end.
This is a reached-pair count, not yet a count of distinct good cut pieces;
the original initial-link exception bound and native effective-link/good
step compatibility remain to be supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10

private theorem effective_endpoint_supported (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {first second : M.data.incidence.BottomEnd}
    (pair : Sym2.mk first second ∈ initialLinkReplacementBottomPairs M lowest candidate) :
    M.data.LineHasInitialLink M.wellFormed (M.data.incidence.lineOfEdge second.val) := by
  have label := (initialLinkReplacementBottomPairs_support_iff M lowest candidate second).mp
    ⟨Sym2.mk first second, pair, Sym2.mem_mk_right _ _⟩
  obtain ⟨line, supported, equal⟩ := (mem_initialLinkLabelSet M _).mp label
  exact M.labels.injective equal ▸ supported

/-- Actual source data construct pair charges with nonempty reached
partners and a finite discarded-charge bound, without a supplied charging
map, endpoint injection, partner count, or claim of universal support. -/
theorem q1217_actual_half_reached_partner_charges
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N))) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let chosen := q1217HalfLinkedRetained sel
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    ∃ first second : {p // p ∈ chosen} → N.data.incidence.BottomEnd,
      Function.Injective first ∧
      (∀ p, N.data.incidence.edgeForm (first p).val ≠ .emptyEnd ∧ second p ≠ first p ∧
        Sym2.mk (first p) (second p) ∈ initialLinkReplacementBottomPairs N lowest candidate ∧
        (N.data.incidence.lineOfEdge (first p).val = p.val ∨
          N.data.incidence.LinesConnectedVia Y p.val (N.data.incidence.lineOfEdge (first p).val))) ∧
      (∀ p, N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val) →
        N.data.incidence.edgeForm (second p).val ≠ .emptyEnd) ∧
      chosen.card ≤
        (Finset.univ.filter fun p => N.data.incidence.LineIntersectsAtomSet A
          (N.data.incidence.lineOfEdge (second p).val)).card +
        2 * (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount) := by
  intro lowest chosen Y A
  obtain ⟨first, second, injective, actual, allBad⟩ :=
    q1217_half_effective_retained_charges lowest empty ordered sel candidate
  let reaches := fun p : {p // p ∈ chosen} =>
    N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val)
  let bad := (q1217HalfUnreachedInitial sel).image N.wellFormed.lineEndWellFormed.bottomEndOf
  have missed : (Finset.univ.filter fun p => ¬ reaches p) ⊆
      (Finset.univ.filter fun p => second p ∈ bad) := by
    intro p lost
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨N.data.incidence.lineOfEdge (second p).val, ?_,
      N.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge (second p)⟩
    apply Finset.mem_filter.mpr
    exact ⟨(mem_linesWithInitialLink N _).mpr
      (effective_endpoint_supported N lowest candidate (actual p).2.2.1), (Finset.mem_filter.mp lost).2⟩
  have lineCount := q1217_actual_half_unreached_initial_count M N member trace R empty cap sel
  have badCount : bad.card ≤
      q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount :=
    Finset.card_image_le.trans lineCount
  have lostCount := ((Finset.card_le_card missed).trans (allBad bad)).trans
    (Nat.mul_le_mul_left 2 badCount)
  have partition : (Finset.univ.filter reaches).card + (Finset.univ.filter fun p => ¬ reaches p).card =
      chosen.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset {p // p ∈ chosen})) (p := reaches)
  refine ⟨first, second, injective, actual, ?_, ?_⟩
  · intro p meets isEmpty
    obtain ⟨atom, _, onLine⟩ := meets
    have belongs := (N.data.incidence.mem_atomsOnLine _ atom).mpr onLine
    have bottomEmpty : N.data.incidence.edgeForm
        (N.wellFormed.lineEndWellFormed.bottomEndOf (N.data.incidence.lineOfEdge (second p).val)).val = .emptyEnd := by
      rwa [N.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
    rw [N.data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd N.wellFormed.linePathWellFormed _ bottomEmpty] at belongs
    exact Finset.notMem_empty atom belongs
  · change chosen.card ≤ (Finset.univ.filter reaches).card + _
    omega

end Boltzmann.HardSphere
