module

public import Boltzmann.Estimates.Prop1217EffectivePartnerCharges
public import Boltzmann.Estimates.Prop1217OriginalHalfInitialSupport
public import Boltzmann.Molecule.Cutting.Prop1213ActualThinLineConvex

/-!
# Actual injective endpoint charges for retained initial-link alternatives

Distinct retained selected lines cannot be connected through the original
strict-lower region. Line convexity of that region therefore prevents two
retained lines from sharing a support line, even when neither selected
line itself carries an initial link. Choose effective endpoint pairs from
the actual initial-link-within alternatives and derive the exceptional
partner bound from this injectivity and the replacement's OWN pair degree.
The size of the initial-link exception set still needs Proposition 12.9.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10

variable {M : LabeledMolecule} {R : M.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

private theorem retained_selected (sel : q1213OriginalHalfUpper M R gamma K)
    {p : M.data.incidence.Line} (retained : p ∈ q1217HalfNoneRetained sel) : p ∈ sel.lineSet := by
  unfold q1217HalfNoneRetained at retained
  split_ifs at retained
  · exact retained
  · exact (Finset.mem_sdiff.mp retained).1

/-- Retaining a selected line removes every connection to a different
retained line in the unchanged original strict-lower region. -/
theorem q1217_half_retained_connected_eq (lowest : M.data.layers.bounds.ellLo = 1)
    (sel : q1213OriginalHalfUpper M R gamma K) {p q : M.data.incidence.Line}
    (pRetained : p ∈ q1217HalfNoneRetained sel) (qRetained : q ∈ q1217HalfNoneRetained sel)
    (joined : M.data.incidence.LinesConnectedVia (R.atomsThinIio sel.zetaU) p q) : p = q := by
  by_cases first : sel.layerOne.val = 1
  · have boundary : sel.boundary = none := by
      apply q1213_boundary_index_injective _ lowest
      have adjacent := sel.adjacent
      change q1213BoundaryIndex sel.boundary = 0
      omega
    have selected := retained_selected sel pRetained
    change p ∈ q1213BoundaryLineSet M R sel.boundary sel.layerOne sel.thinIndex at selected
    rw [boundary] at selected
    exact False.elim (q1217_original_first_selected_no_lower M R lowest sel.layerOne first
      sel.thinIndex p selected joined.first_intersects)
  · by_contra different
    rw [q1217HalfNoneRetained, ite_eq_right first] at pRetained
    obtain ⟨selected, excluded⟩ := Finset.mem_sdiff.mp pRetained
    apply excluded
    apply Finset.mem_filter.mpr
    refine ⟨selected, Or.inr ⟨q,
      (q1213_boundary_lineSet_subset M R sel.boundary sel.layerOne sel.thinIndex).1
        (retained_selected sel qRetained), Ne.symm different, ?_⟩⟩
    have region : q1213HalfLowerRegion R (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU =
        R.atomsThinIio sel.zetaU := by
      apply Finset.filter_true_of_mem
      intro atom _
      exact layerSelectionLowestThin_le _ _
    rwa [region]

/-- A common actual support line determines at most one retained line.
The connection may go through Y; only convexity of the containing actual
middle region is used, never a presumed convexity of Y itself. -/
theorem q1217_half_retained_support_unique (lowest : M.data.layers.bounds.ellLo = 1)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.data.incidence.Atom,
      M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : q1213OriginalHalfUpper M R gamma K) {p q support : M.data.incidence.Line}
    (pRetained : p ∈ q1217HalfNoneRetained sel) (qRetained : q ∈ q1217HalfNoneRetained sel)
    (pSupport : support = p ∨ M.data.incidence.LinesConnectedVia (R.atomsThinIio sel.zetaU) p support)
    (qSupport : support = q ∨ M.data.incidence.LinesConnectedVia (R.atomsThinIio sel.zetaU) q support) :
    p = q := by
  rcases pSupport with pSame | pJoined
  · rcases qSupport with qSame | qJoined
    · exact pSame.symm.trans qSame
    · rw [pSame] at qJoined
      exact q1217_half_retained_connected_eq lowest sel pRetained qRetained
        (M.data.incidence.linesConnectedVia_symm _ qJoined)
  · rcases qSupport with qSame | qJoined
    · rw [qSame] at pJoined
      exact q1217_half_retained_connected_eq lowest sel pRetained qRetained pJoined
    · have convex := M.data.incidence.q1213_actual_middle_line_convex R
        M.wellFormed.linePathWellFormed empty ordered none sel.zetaU
      exact q1217_half_retained_connected_eq lowest sel pRetained qRetained
        (M.data.incidence.r105Remark105ii M.wellFormed.linePathWellFormed convex pJoined qJoined)

/-- The retained lines having the actual Definition 3.19 initial-link
alternative; no assertion that every retained line belongs to this set. -/
noncomputable def q1217HalfLinkedRetained (sel : q1213OriginalHalfUpper M R gamma K) :
    Finset M.data.incidence.Line :=
  (q1217HalfNoneRetained sel).filter fun p =>
    M.data.FormsInitialLinkWithin M.wellFormed (R.atomsThinIio sel.zetaU) p

/-- Construct endpoint charges from actual supported retained lines.
Their injectivity follows from the original geometry, and every actual
exceptional partner set captures at most twice its number of lines. -/
theorem q1217_half_effective_retained_charges (lowest : M.data.layers.bounds.ellLo = 1)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.data.incidence.Atom,
      M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (sel : q1213OriginalHalfUpper M R gamma K)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    let chosen := q1217HalfLinkedRetained sel
    let Y := proposition1213Y R M.wellFormed.bondOrientation (q1213BoundaryLines M sel.boundary)
      sel.lineSet none sel.zetaU
    ∃ first second : {p // p ∈ chosen} → M.data.incidence.BottomEnd,
      Function.Injective first ∧
      (∀ p, M.data.incidence.edgeForm (first p).val ≠ .emptyEnd ∧ second p ≠ first p ∧
        Sym2.mk (first p) (second p) ∈ initialLinkReplacementBottomPairs M lowest candidate ∧
        (M.data.incidence.lineOfEdge (first p).val = p.val ∨
          M.data.incidence.LinesConnectedVia Y p.val (M.data.incidence.lineOfEdge (first p).val))) ∧
      ∀ bad : Finset M.data.incidence.BottomEnd,
        (Finset.univ.filter fun p => second p ∈ bad).card ≤ 2 * bad.card := by
  intro chosen Y
  have actual (p : {p // p ∈ chosen}) :
      ∃ first second : M.data.incidence.BottomEnd,
        M.data.incidence.edgeForm first.val ≠ .emptyEnd ∧ second ≠ first ∧
        Sym2.mk first second ∈ initialLinkReplacementBottomPairs M lowest candidate ∧
        (M.data.incidence.lineOfEdge first.val = p.val ∨
          M.data.incidence.LinesConnectedVia Y p.val (M.data.incidence.lineOfEdge first.val)) := by
    obtain ⟨retained, initial⟩ := Finset.mem_filter.mp p.property
    exact q1217_half_none_effective_link_within_Y lowest sel candidate p.val retained initial
  choose first second nonempty different paired located using actual
  have inside : Y ⊆ R.atomsThinIio sel.zetaU :=
    proposition1213Y_subset R M.wellFormed.bondOrientation
      (q1213BoundaryLines M sel.boundary) sel.lineSet none sel.zetaU
  have support (p : {p // p ∈ chosen}) :
      M.data.incidence.lineOfEdge (first p).val = p.val ∨
        M.data.incidence.LinesConnectedVia (R.atomsThinIio sel.zetaU)
          p.val (M.data.incidence.lineOfEdge (first p).val) := by
    rcases located p with same | joined
    · exact Or.inl same
    · obtain ⟨a, b, aY, bY, aLine, bLine, connected⟩ := joined
      exact Or.inr ⟨a, b, inside aY, inside bY, aLine, bLine,
        M.data.incidence.forestUnion_sameBondComponentWithin_mono inside connected⟩
  have injective : Function.Injective first := by
    intro p q same
    apply Subtype.ext
    have qSupport := support q
    rw [← same] at qSupport
    exact q1217_half_retained_support_unique lowest empty ordered sel
      (Finset.mem_filter.mp p.property).1 (Finset.mem_filter.mp q.property).1 (support p) qSupport
  refine ⟨first, second, injective, fun p => ⟨nonempty p, different p, paired p, located p⟩, ?_⟩
  intro bad
  apply q1217_effective_exception_charges M lowest candidate _ first injective.injOn bad
  intro p selected
  exact ⟨second p, (Finset.mem_filter.mp selected).2, paired p⟩

end Boltzmann.HardSphere
