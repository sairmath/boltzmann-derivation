module

public import Boltzmann.Molecule.Section14ActualLeadingClassSplit
public import Boltzmann.Estimates.Section14PaperLeadingExpression

/-!
# The canonical regular integral sum on the actual leading T classes

Use the proved original-class bijection to select the existing canonical
retained integral coordinates on each of the two parts. The descendant
part uses the original tree coordinates and literal Q_M at tau; the other
part uses the existing highest-outsider coordinates. These are actual
integrals, not caller-supplied values. Reindexing the whole leading class
sum then removes the precise fixed-root non-descendant family and leaves
the finite descendant expression already estimated in Section 14.

The separate identification of prescribed physical IN with these retained
integrals is not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
open scoped BigOperators
noncomputable section

/-- The actual canonical retained integral of an original leading class.
The original-class split selects already constructed coordinates, preserving
all original end decorations and the signed Q_M integrand. -/
def section14ActualLeadingRegularTerm
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    {n : ℕ} (below : n + 1 < parameters.clusterCap)
    (C : Section14ActualLeadingClass parameters n) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  ((section14ActualLeadingClassEquiv parameters firstLayer below).symm C).elim
    (fun tree => section14TreeClassSignedPositiveInput tree epsilon tau tau.val input root)
    (fun tree => section14RegularTreeClassIntegral
      (section14ProperNonDescendantClassForget tree) epsilon tau input root)

/-- On each descendant class the original leading term is exactly its
previously constructed signed retained integral. -/
theorem section14ActualLeadingRegularTerm_descendant
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    {n : ℕ} (below : n + 1 < parameters.clusterCap) (C : Section14DescendantTreeClass n)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) :
    section14ActualLeadingRegularTerm parameters firstLayer below
        (section14DescendantClassToActualLeading parameters firstLayer below C) epsilon tau input root =
      section14TreeClassSignedPositiveInput C epsilon tau tau.val input root := by
  change ((section14ActualLeadingClassEquiv parameters firstLayer below).symm
    ((section14ActualLeadingClassEquiv parameters firstLayer below) (Sum.inl C))).elim _ _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- On each non-descendant class the original leading term is exactly the
actual highest-outsider integral whose pair identity is already proved. -/
theorem section14ActualLeadingRegularTerm_nonDescendant
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    {n : ℕ} (below : n + 1 < parameters.clusterCap)
    (C : Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) :
    section14ActualLeadingRegularTerm parameters firstLayer below
        (section14NonDescendantClassToActualLeading parameters C) epsilon tau input root =
      section14RegularTreeClassIntegral (section14ProperNonDescendantClassForget C) epsilon tau input root := by
  change ((section14ActualLeadingClassEquiv parameters firstLayer below).symm
    ((section14ActualLeadingClassEquiv parameters firstLayer below) (Sum.inr C))).elim _ _ = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Sum over the actual leading subset of the original T quotient. -/
def section14ActualLeadingRegularSum
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    (n : ℕ) (below : n + 1 < parameters.clusterCap) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  letI := section14ActualLeadingClass_finite parameters n
  letI := Fintype.ofFinite (Section14ActualLeadingClass parameters n)
  ∑ C : Section14ActualLeadingClass parameters n,
    section14ActualLeadingRegularTerm parameters firstLayer below C epsilon tau input root

/-- The entire original leading regular class sum at this order reduces to
the original descendant coefficient. Actual class bijectivity and fixed-root
non-descendant cancellation supply the two steps, with no sum identity premise. -/
theorem section14ActualLeadingRegularSum_eq_descendant
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    (n : ℕ) (below : n + 1 < parameters.clusterCap) {d : ℕ}
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (input : PhasePoint d → ℝ) (measurable : Measurable input) (root : PhasePoint d) :
    section14ActualLeadingRegularSum parameters firstLayer n below epsilon tau input root =
      section14PositiveTreeClassIntegralCoefficient n epsilon tau tau.val input root := by
  letI := section14ActualLeadingClass_finite parameters n
  letI := section14DescendantTreeClass_finite n
  letI := section14ProperNonDescendantTreeClass_finite parameters n
  letI := Fintype.ofFinite (Section14ActualLeadingClass parameters n)
  letI := Fintype.ofFinite (Section14DescendantTreeClass n)
  letI := Fintype.ofFinite (Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n)
  let equivalence := section14ActualLeadingClassEquiv parameters firstLayer below
  change (∑ C : Section14ActualLeadingClass parameters n,
    section14ActualLeadingRegularTerm parameters firstLayer below C epsilon tau input root) = _
  rw [← equivalence.sum_comp]
  have terms (C : Section14DescendantTreeClass n ⊕
      Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n) :
      section14ActualLeadingRegularTerm parameters firstLayer below (equivalence C) epsilon tau input root =
        C.elim (fun tree => section14TreeClassSignedPositiveInput tree epsilon tau tau.val input root)
          (fun tree => section14RegularTreeClassIntegral
            (section14ProperNonDescendantClassForget tree) epsilon tau input root) := by
    unfold section14ActualLeadingRegularTerm
    rw [Equiv.symm_apply_apply]
  simp_rw [terms]
  rw [Fintype.sum_sum_type]
  change section14PositiveTreeClassIntegralCoefficient n epsilon tau tau.val input root +
    section14ProperNonDescendantSum parameters n epsilon tau input root = _
  rw [section14ProperNonDescendantSum_eq_zero parameters n hd positive tau input measurable root, add_zero]

/-- Adding the original free term and every retained positive order gives
exactly the existing finite approximation. Its estimates now apply to the
whole actual leading regular family, rather than only its descendant part. -/
theorem section14ActualLeadingRegularSum_finite_eq_approximation
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    (offset : ℕ) (below : ∀ i : Fin offset, (i.val + 1) + 1 < parameters.clusterCap)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (input : PhasePoint d → ℝ) (measurable : Measurable input) (root : PhasePoint d) :
    input root + ∑ i : Fin offset,
        section14ActualLeadingRegularSum parameters firstLayer (i.val + 1) (below i) epsilon tau input root =
      section14FinitePositiveTreeApproximation offset epsilon tau tau.val input root := by
  unfold section14FinitePositiveTreeApproximation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact section14ActualLeadingRegularSum_eq_descendant parameters firstLayer (i.val + 1)
    (below i) hd positive tau input measurable root

end
end Boltzmann.Molecule
