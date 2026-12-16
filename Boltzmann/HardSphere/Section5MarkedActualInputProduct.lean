module

public import Boltzmann.HardSphere.Section5MarkedActualNativeLift

/-!
# Actual original marked input gives the existing component output product

Use the already proved equation-(5.42) input factorization and separated
linear-lift theorem. The actual physical operators have now been identified
with those same native lifts; the complete original retained operator thus
gives the residual/single product on one physical output conull set. This
is the actual (5.59) input identity for the original E_H recurrence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev whole := markedActualRootedOneLayer split small
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)



private abbrev lift (part : Part split small Hprev) :=
  definition514LiftedComponentOperator (retained split small) Hprev d Identity.equivFin part Identity.equivFin
    (markedActualNativeLocalOperator split small Hprev roots hd positive tau part)

private theorem fold_lift (parts : List (Part split small Hprev))
    (density : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (output : Definition51FullConfiguration d N) :
    parts.foldr (fun part current => markedActualLocalOperator split small Hprev roots hd positive tau part current)
        (fun initial => density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial)) output =
      definition57ComposeOperators (parts.map (lift split small Hprev roots hd positive tau)) density
        (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output) := by
  induction parts generalizing output with
  | nil => rfl
  | cons part parts ih =>
      change markedActualLocalOperator split small Hprev roots hd positive tau part
        (parts.foldr (fun part current => markedActualLocalOperator split small Hprev roots hd positive tau part current)
          (fun initial => density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial))) output = _
      have inner := funext ih
      rw [inner]
      exact markedActualLocalOperator_eq_nativeLift split small Hprev roots hd positive tau part
        (definition57ComposeOperators (parts.map (lift split small Hprev roots hd positive tau)) density) output

variable (previous : Hprev ⊆ (retained split small).1.labels.labelSet)

/-- The literal original retained molecule equipped with this induction marking. -/
def markedActualInputMolecule : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 s) where
  molecule := retained split small
  previousLabels := Hprev
  previousLabels_subset := previous

private theorem allProduct (factor : ∀ part : Part split small Hprev,
      Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount → ℝ)
    (parts : List (Part split small Hprev)) (distinct : parts.Nodup) (complete : parts.toFinset = Finset.univ)
    (input : Configuration d (retained split small).1.data.incidence.lineCount) :
    definition514LiftedComponentMultiplierProduct (retained split small) Hprev d Identity.equivFin
        (fun _ => Identity.equivFin) factor parts input =
      ∏ part : Part split small Hprev, factor part
        (definition514ComponentConfigurationAt (retained split small) Hprev d Identity.equivFin part Identity.equivFin input) := by
  unfold definition514LiftedComponentMultiplierProduct
  rw [← List.prod_toFinset _ distinct, complete]

private theorem input_product (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    definition514MarkedEquation542Input d (markedActualInputMolecule split small Hprev previous) fA
        (cumulant.coherent.value Hprev) =
      definition514LiftedComponentMultiplierProduct (retained split small) Hprev d Identity.equivFin
        (fun _ => Identity.equivFin)
        (definition514CanonicalMarkedComponentEquation542Input d (markedActualInputMolecule split small Hprev previous) fA cumulant)
        (Finset.univ.toList : List (Part split small Hprev)) := by
  have old := definition514CanonicalMarkedEquation542Input_eq_componentProduct d
    (markedActualInputMolecule split small Hprev previous) fA cumulant
  refine old.trans ?_
  funext input
  have complete : (definition514PaperComponentOrder (retained split small) Hprev).toFinset = Finset.univ := by
    ext part
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact (definition514PaperComponentOrder_spec (retained split small) Hprev).2.2.1 part
  exact (allProduct split small Hprev _ _ (definition514PaperComponentOrder_spec (retained split small) Hprev).1
    complete input).trans
      (allProduct split small Hprev _ _ (Finset.nodup_toList _) (Finset.toList_toFinset _) input).symm

/-- The original signed retained operator on the actual marked input equals
its full native component output product. One physical output conull set
precedes all factor functions and normalized coherent previous cumulants. -/
theorem ae_sourceRetained_markedInput_eq_componentProduct :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d),
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
          (fun initial => sourceRetainedOrderedFactor hd positive tau split initial *
            definition514MarkedEquation542Input d (markedActualInputMolecule split small Hprev previous) fA
              (cumulant.coherent.value Hprev)
              (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial)) output =
          ∏ part : Part split small Hprev,
            markedActualNativeLocalOperator split small Hprev roots hd positive tau part
              (definition514CanonicalMarkedComponentEquation542Input d
                (markedActualInputMolecule split small Hprev previous) fA cumulant part)
              (canonicalPhysicalInput (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part) output) := by
  filter_upwards [ae_sourceRetainedOperator_eq_markedComposition split small Hprev roots hd positive tau]
    with output original
  intro fA cumulant
  rw [original, fold_lift, input_product split small Hprev previous fA cumulant]
  have separated := definition514ComposeNormalizedComponentLifts_separableInput (retained split small) Hprev Identity.equivFin d
    (fun _ => Identity.equivFin) (markedActualNativeLocalOperator split small Hprev roots hd positive tau)
    (definition514CanonicalMarkedComponentEquation542Input d (markedActualInputMolecule split small Hprev previous) fA cumulant)
    (Finset.univ.toList : List (Part split small Hprev)) (Finset.nodup_toList _)
    (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output)
  refine separated.trans ?_
  rw [allProduct split small Hprev _ _ (Finset.nodup_toList _) (Finset.toList_toFinset _)]
  apply Finset.prod_congr rfl
  intro part _
  rw [← markedActualLocalInput_eq_componentRead split small Hprev roots part output]
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
