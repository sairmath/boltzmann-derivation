module

public import Boltzmann.HardSphere.Section5ActualSubsetTransferIntegral
public import Boltzmann.HardSphere.Section5ActualComplementFiberOperator
public import Boltzmann.HardSphere.Section5ArbitrarySubsetNullImages

/-!
# Joint output integrability for actual disjoint partial flows

The pointwise coordinate product is a finite composition of its actual
subset updates. Existing finite raw fibers justify exact operator composition;
existing subset null images justify its null-image law. The new subset L1
law then gives joint L1 and the exact integral with only input L1 assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (subsets : Definition51DisjointParticleSubsets N k) (query : ℝ≥0)

private def productFold (indices : List (Fin k)) (initial : Definition51FullConfiguration d N) :=
  indices.foldr (fun index state =>
    actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query state) initial

private theorem update_outside (index : Fin k) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) (absent : label ∉ subsets.subset index) :
    actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query initial label = initial label :=
  definition512ExtendedConfigurationMap_apply_not_mem _ _ _ _ absent

private theorem different_absent {index owner : Fin k} (different : owner ≠ index)
    (label : Definition46ParticleLabel N) (member : label ∈ subsets.subset index) :
    label ∉ subsets.subset owner := fun other => different (subsets.index_unique other member)

private theorem fold_outside (indices : List (Fin k))
    (initial : Definition51FullConfiguration d N) (index : Fin k) (absent : index ∉ indices)
    (label : Definition46ParticleLabel N) (member : label ∈ subsets.subset index) :
    productFold hd positive Lambda Gamma subsets query indices initial label = initial label := by
  induction indices with
  | nil => rfl
  | cons owner indices ih =>
      have different : owner ≠ index := fun same => absent (by simp only [List.mem_cons, same, true_or])
      have absentTail : index ∉ indices := fun present => absent (List.mem_cons_of_mem owner present)
      change actualSubsetExtendedFlow (subsets.subset owner) hd positive Lambda Gamma query
        (productFold hd positive Lambda Gamma subsets query indices initial) label = _
      rw [update_outside hd positive Lambda Gamma subsets query owner _ label
        (different_absent subsets different label member)]
      exact ih absentTail

private theorem fold_on (indices : List (Fin k)) (distinct : indices.Nodup)
    (initial : Definition51FullConfiguration d N) (index : Fin k) (present : index ∈ indices)
    (label : Definition46ParticleLabel N) (member : label ∈ subsets.subset index) :
    productFold hd positive Lambda Gamma subsets query indices initial label =
      actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query initial label := by
  induction indices with
  | nil => simp only [List.not_mem_nil] at present
  | cons owner indices ih =>
      have noDup := List.nodup_cons.mp distinct
      change actualSubsetExtendedFlow (subsets.subset owner) hd positive Lambda Gamma query
        (productFold hd positive Lambda Gamma subsets query indices initial) label = _
      by_cases same : owner = index
      · subst owner
        have restricted : definition51RestrictConfiguration (subsets.subset index)
            (productFold hd positive Lambda Gamma subsets query indices initial) =
            definition51RestrictConfiguration (subsets.subset index) initial := by
          funext selected
          exact fold_outside hd positive Lambda Gamma subsets query indices initial index noDup.1 selected.1 selected.2
        unfold actualSubsetExtendedFlow
        rw [definition512ExtendedConfigurationMap_apply_mem _ _ _ _ member,
          definition512ExtendedConfigurationMap_apply_mem _ _ _ _ member, restricted]
      · rw [update_outside hd positive Lambda Gamma subsets query owner _ label
          (different_absent subsets same label member)]
        exact ih noDup.2 ((List.mem_cons.mp present).resolve_left (Ne.symm same))

private theorem fold_inactive (indices : List (Fin k))
    (initial : Definition51FullConfiguration d N) (label : Definition46ParticleLabel N)
    (absent : ∀ index, label ∉ subsets.subset index) :
    productFold hd positive Lambda Gamma subsets query indices initial label = initial label := by
  induction indices with
  | nil => rfl
  | cons index indices ih =>
      change actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query
        (productFold hd positive Lambda Gamma subsets query indices initial) label = _
      rw [update_outside hd positive Lambda Gamma subsets query index _ label (absent index), ih]

/-- The actual coordinatewise product is its literal finite composition,
including frozen particles outside the union and all exceptional fallbacks. -/
theorem actualComposedPartialFlow_eq_foldr :
    ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query =
      fun initial => (Finset.univ.toList : List (Fin k)).foldr
        (fun index state => actualSubsetExtendedFlow (subsets.subset index)
          hd positive Lambda Gamma query state) initial := by
  funext initial label
  change _ = productFold hd positive Lambda Gamma subsets query Finset.univ.toList initial label
  by_cases active : ∃ index, label ∈ subsets.subset index
  · obtain ⟨index, member⟩ := active
    rw [ambientComposedPartialFlowMap_apply_mem hd positive Lambda Gamma subsets query initial index label member]
    rw [fold_on hd positive Lambda Gamma subsets query _ (Finset.nodup_toList _) initial index
      (Finset.mem_toList.mpr (Finset.mem_univ _)) label member]
    exact (definition512ExtendedConfigurationMap_apply_mem (subsets.subset index)
      (fun selected => partialTrajectory hd positive Lambda Gamma (subsets.subset index) selected query)
      initial label member).symm
  · rw [ambientComposedPartialFlowMap, dite_eq_right active]
    exact (fold_inactive hd positive Lambda Gamma subsets query _ initial label
      (fun index member => active ⟨index, member⟩)).symm

private theorem fold_finite (indices : List (Fin k)) :
    ∀ output, {initial | productFold hd positive Lambda Gamma subsets query indices initial = output}.Finite := by
  induction indices with
  | nil => exact fun output => Set.finite_singleton output
  | cons index indices ih =>
      intro output
      have finite : {initial | actualSubsetExtendedFlow (subsets.subset index)
          hd positive Lambda Gamma query initial = output}.Finite :=
        @Set.toFinite _ _ (actualSubsetExtendedFlow_finite_fiber (subsets.subset index)
          hd positive Lambda Gamma query output)
      exact finite.preimage' (fun intermediate _ => ih intermediate)

private theorem fold_operator (indices : List (Fin k))
    (density : Definition51FullConfiguration d N → ℝ) :
    phaseFiberSumReal (productFold hd positive Lambda Gamma subsets query indices) density =
      indices.foldr (fun index current => phaseFiberSumReal
        (actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query) current) density := by
  induction indices with
  | nil => exact funext (phaseFiberSumReal_id density)
  | cons index indices ih =>
      funext output
      change phaseFiberSumReal
        (actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query ∘
          productFold hd positive Lambda Gamma subsets query indices) density output = _
      have finite (out : Definition51FullConfiguration d N) :
          {initial | actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query initial = out}.Finite := by
        exact @Set.toFinite _ _ (actualSubsetExtendedFlow_finite_fiber (subsets.subset index)
          hd positive Lambda Gamma query out)
      rw [phaseFiberSumReal_comp _ _ (fold_finite hd positive Lambda Gamma subsets query indices) finite, ih]
      rfl

/-- Every original raw fiber of the actual component product is finite. -/
theorem actualComposedPartialFlow_finite_fiber (output : Definition51FullConfiguration d N) :
    {initial | ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query initial = output}.Finite := by
  rw [actualComposedPartialFlow_eq_foldr]
  exact fold_finite hd positive Lambda Gamma subsets query _ output

/-- Actual subset null-image laws compose on the full original ambient space. -/
theorem actualComposedPartialFlow_null_image
    (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query '' bad) = 0 := by
  have each (indices : List (Fin k)) :
      volume (productFold hd positive Lambda Gamma subsets query indices '' bad) = 0 := by
    induction indices with
    | nil => simpa only [productFold, List.foldr_nil, Set.image_id'] using null
    | cons index indices ih =>
        have next := actualSubsetExtendedFlow_null_image_of_subset (subsets.subset index)
          hd positive Lambda Gamma query _ ih
        simpa only [Set.image_image, productFold, List.foldr_cons] using next
  rw [actualComposedPartialFlow_eq_foldr]
  exact each _

/-- The full original cluster-product output is L1 and preserves the signed
integral, with arbitrary coupled signed density and input L1 alone. -/
theorem integrable_integral_actualComposedPartialOperator (capPositive : 1 ≤ Lambda)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    Integrable (phaseFiberSumReal (ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query) density) volume ∧
      (∫ output, phaseFiberSumReal (ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query) density output) =
        ∫ initial, density initial := by
  have each (indices : List (Fin k)) :
      let term := indices.foldr (fun index current => phaseFiberSumReal
        (actualSubsetExtendedFlow (subsets.subset index) hd positive Lambda Gamma query) current) density
      Integrable term volume ∧ (∫ output, term output) = ∫ initial, density initial := by
    induction indices with
    | nil => exact ⟨inputL1, rfl⟩
    | cons index indices ih =>
        have next := integrable_integral_actualSubsetOperator (subsets.subset index)
          hd positive Lambda Gamma capPositive query _ ih.1
        exact ⟨next.1, next.2.trans ih.2⟩
  have flowEq : ambientComposedPartialFlowMap hd positive Lambda Gamma subsets query =
      productFold hd positive Lambda Gamma subsets query Finset.univ.toList :=
    actualComposedPartialFlow_eq_foldr hd positive Lambda Gamma subsets query
  rw [flowEq, fold_operator]
  exact each _

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
