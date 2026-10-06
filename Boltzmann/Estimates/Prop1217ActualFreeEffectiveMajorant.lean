module

public import Boltzmann.Estimates.Prop1217ActualFreeEffectiveFactor

/-!
# The original initial-link factor is bounded by actual reached OWN factors

Keep the original positive epsilon at most one and each original equality
boundary convention. Every replacement factor lies in (0,1], so removing
unreached OWN identities increases its product. Exact physical endpoint
transport identifies the retained factors with the existing native free
splitting-data reader. Proposition10.1 constructs the replacement and
therefore the resulting native subproduct majorant; no majorant or final
gain is assumed. The incidence, coordinates and D.initialLink stay original.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open scoped BigOperators

/-- The actual reached OWN product, retaining each original OWN identity
once and the SAME prescribed boundary convention for its factor. -/
noncomputable def q1217ActualFreeEffectiveProduct (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) → InitialLinkBoundaryConvention) : ℝ :=
  ∏ edge : q1217ActualFreeEffectiveEdge M lowest A candidate,
    initialLinkRelaxedFactor (boundary edge.val.val) d D.eps
      (initialLinkPairDistance
        (fun ending => (p1218_actual_output_splittingData M.data M.wellFormed A true D).x ending.val)
        (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge))

/-- Dropping unreached OWN factors has the correct upper-bound direction.
The original full replacement product is at most the actual native reached
subproduct, under precisely the original epsilon range. -/
theorem q1217_actual_free_effective_subproduct (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) → InitialLinkBoundaryConvention) :
    initialLinkReplacementFactor M lowest labels boundary D.eps
      (definition73NormalizedBottomEndConfiguration M.wellFormed.lineEndWellFormed labels
        (fun edge => (D.x edge, D.v edge))) candidate ≤
      q1217ActualFreeEffectiveProduct M lowest A closed candidate D boundary := by
  let reached : Finset (InitialLinkReplacementEdge M candidate) := Finset.univ.filter fun edge =>
    ∀ ending ∈ initialLinkReplacementBottomEndpoints M lowest candidate edge,
      M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)
  let factor := fun edge : InitialLinkReplacementEdge M candidate =>
    initialLinkRelaxedFactor (boundary edge.val) d D.eps
      (particleLinePairDistance labels.toLineLabeling
        (definition73NormalizedBottomEndConfiguration M.wellFormed.lineEndWellFormed labels
          (fun ending => (D.x ending, D.v ending)))
        (Sym2.map (fun ending => M.data.incidence.lineOfEdge ending.val)
          (initialLinkReplacementBottomEndpoints M lowest candidate edge)))
  change (∏ edge, factor edge) ≤ _
  calc
    _ ≤ ∏ edge ∈ reached, factor edge :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _)
        (fun edge _ => (initialLinkRelaxedFactor_pos (boundary edge.val) D.eps_pos).le)
        (fun edge _ _ => initialLinkRelaxedFactor_le_one (boundary edge.val) D.eps_pos.le small)
    _ = ∏ edge : q1217ActualFreeEffectiveEdge M lowest A candidate, factor edge.val :=
      Finset.prod_subtype reached (fun _ => by
        simp only [reached, Finset.mem_filter, Finset.mem_univ, true_and]) factor
    _ = _ := by
      unfold q1217ActualFreeEffectiveProduct
      apply Fintype.prod_congr
      intro edge
      exact (q1217_actual_free_effective_single_factor M lowest A closed candidate D labels
        (boundary edge.val.val) edge).symm

/-- The original forest and original physical configuration construct
the OWN replacement and its actual native reached-factor majorant. -/
theorem q1217_exists_actual_free_effective_majorant (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    {d : ℕ} (D : M.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (supportSmall : InitialLinkSupportSmall d D.eps (initialLinkLabelSet M).card) :
    ∃ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
      candidate.graph.IsForest ∧
      (∀ first second, candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).SameComponent first second) ∧
      initialLinkFactor M.wellFormed labels oldBoundary D.eps
        (definition73NormalizedBottomEndConfiguration M.wellFormed.lineEndWellFormed labels
          (fun edge => (D.x edge, D.v edge))) ≤
        q1217ActualFreeEffectiveProduct M lowest A closed candidate D newBoundary := by
  obtain ⟨candidate, acyclic, components, majorant⟩ := exists_initialLinkReplacementFactor_majorant
    M lowest forest labels oldBoundary newBoundary D.eps_pos small supportSmall
      (definition73NormalizedBottomEndConfiguration M.wellFormed.lineEndWellFormed labels
        (fun edge => (D.x edge, D.v edge)))
  exact ⟨candidate, acyclic, components, majorant.trans
    (q1217_actual_free_effective_subproduct M lowest A closed candidate D small labels newBoundary)⟩

/-- The SAME original finite replacement family gives a pointwise sum
majorant on actual native reached products. No configuration-dependent
choice of an integrand or enlargement of the candidate family is used. -/
theorem q1217_actual_free_effective_sum_majorant (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    {d : ℕ} (D : M.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) → InitialLinkBoundaryConvention)
    (supportSmall : InitialLinkSupportSmall d D.eps (initialLinkLabelSet M).card) :
    initialLinkFactor M.wellFormed labels oldBoundary D.eps
      (definition73NormalizedBottomEndConfiguration M.wellFormed.lineEndWellFormed labels
        (fun edge => (D.x edge, D.v edge))) ≤
      ∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
        q1217ActualFreeEffectiveProduct M lowest A closed candidate D newBoundary := by
  have nonnegative (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
      0 ≤ q1217ActualFreeEffectiveProduct M lowest A closed candidate D newBoundary :=
    Finset.prod_nonneg (fun edge _ => (initialLinkRelaxedFactor_pos (newBoundary edge.val.val) D.eps_pos).le)
  obtain ⟨candidate, _forest, _components, majorant⟩ := q1217_exists_actual_free_effective_majorant
    M lowest forest A closed D small labels oldBoundary newBoundary supportSmall
  exact majorant.trans (Finset.single_le_sum (fun candidate _ => nonnegative candidate) (Finset.mem_univ candidate))

end Boltzmann.HardSphere
