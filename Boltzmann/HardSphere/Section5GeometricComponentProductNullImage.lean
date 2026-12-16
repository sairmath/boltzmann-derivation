module

public import Boltzmann.HardSphere.Section5GeometricComponentProduct
public import Boltzmann.HardSphere.Section5GeometricSourceNullImages

/-!
# Actual prescribed component products have null images

The pointwise physical product is the finite composition of its disjoint
injected geometric factors. The existing physical-word null-image theorem
applies to each factor, including its stationary exceptional extension.
Thus the product sends EVERY outer-null set to an outer-null set; no
measurability, support or later integrability assumption is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)
  {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)

private theorem update_null (M : Definition53OneLayerCMolecule N ell) (query : ℝ≥0)
    (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (componentGeometricUpdate hd positive tau M query '' bad) = 0 := by
  let chart := definition51FullConfigurationMeasurableEquiv d N
  have preserving := measurePreserving_definition51FullConfigurationEquiv d N
  have inputNull : volume (chart '' bad) = 0 := by
    rw [chart.image_eq_preimage_symm]
    exact (preserving.symm chart).quasiMeasurePreserving.preimage_null null
  have imageNull := Section15StructuralEngine.Section5GeometricSourceNullImages.volume_injectedFlow_image_of_null
    (componentCDeletion M) Identity.equivFin hd positive tau query (componentPhysicalEmbedding M)
    (chart '' bad) inputNull
  apply measure_mono_null ?_ (preserving.quasiMeasurePreserving.preimage_null imageNull)
  rintro output ⟨initial, inBad, rfl⟩
  refine ⟨chart initial, ⟨initial, inBad, rfl⟩, ?_⟩
  exact (chart.apply_symm_apply _).symm

private theorem update_depends (M : Definition53OneLayerCMolecule N ell) (query : ℝ≥0)
    (first second : Definition51FullConfiguration d N)
    (same : ∀ label ∈ M.particleSet, first label = second label)
    (label : Definition46ParticleLabel N) (member : label ∈ M.particleSet) :
    componentGeometricUpdate hd positive tau M query first label =
      componentGeometricUpdate hd positive tau M query second label := by
  obtain ⟨line, lineEq⟩ := M.lineLabelEquiv.surjective ⟨label, member⟩
  have physical := congrArg Subtype.val lineEq
  change M.particleLabel line = label at physical
  rw [← physical, componentGeometricUpdate_line, componentGeometricUpdate_line]
  have inputs : (fun particle => first (M.particleLabel (Identity.equivFin.symm particle))) =
      (fun particle => second (M.particleLabel (Identity.equivFin.symm particle))) :=
    funext (fun particle => same _ (M.particleLabel_mem _))
  unfold componentGeometricTrajectory
  rw [inputs]

private theorem different_absent {index owner : Fin k} (different : owner ≠ index)
    (label : Definition46ParticleLabel N) (member : label ∈ (family.componentAtFin index).particleSet) :
    label ∉ (family.componentAtFin owner).particleSet := by
  intro other
  exact different (family.particleSubsets.index_unique other member)

/-- The existing actual geometric subproduct on an ordered component list. -/
def foldProduct (query : ℝ≥0) (indices : List (Fin k))
    (initial : Definition51FullConfiguration d N) : Definition51FullConfiguration d N :=
  indices.foldr (fun index state => componentGeometricUpdate hd positive tau
    (family.componentAtFin index) query state) initial

theorem fold_outside (query : ℝ≥0) (indices : List (Fin k))
    (initial : Definition51FullConfiguration d N) (index : Fin k) (absent : index ∉ indices)
    (label : Definition46ParticleLabel N) (member : label ∈ (family.componentAtFin index).particleSet) :
    foldProduct hd positive tau family query indices initial label = initial label := by
  induction indices with
  | nil => rfl
  | cons owner indices ih =>
      have different : owner ≠ index := fun same => absent (by simp only [List.mem_cons, same, true_or])
      have absentTail : index ∉ indices := fun present => absent (List.mem_cons_of_mem owner present)
      change componentGeometricUpdate hd positive tau (family.componentAtFin owner) query
        (foldProduct hd positive tau family query indices initial) label = _
      rw [componentGeometricUpdate_outside hd positive tau _ _ _ _
        (different_absent family different label member)]
      exact ih absentTail

theorem fold_on (query : ℝ≥0) (indices : List (Fin k)) (distinct : indices.Nodup)
    (initial : Definition51FullConfiguration d N) (index : Fin k) (present : index ∈ indices)
    (label : Definition46ParticleLabel N) (member : label ∈ (family.componentAtFin index).particleSet) :
    foldProduct hd positive tau family query indices initial label =
      componentGeometricUpdate hd positive tau (family.componentAtFin index) query initial label := by
  induction indices with
  | nil => simp only [List.not_mem_nil] at present
  | cons owner indices ih =>
      have noDup := List.nodup_cons.mp distinct
      change componentGeometricUpdate hd positive tau (family.componentAtFin owner) query
        (foldProduct hd positive tau family query indices initial) label = _
      by_cases same : owner = index
      · subst owner
        exact update_depends hd positive tau _ query _ initial
          (fun selected inComponent => fold_outside hd positive tau family query indices initial
            index noDup.1 selected inComponent) label member
      · rw [componentGeometricUpdate_outside hd positive tau _ _ _ _
          (different_absent family same label member)]
        exact ih noDup.2 ((List.mem_cons.mp present).resolve_left (Ne.symm same))

private theorem product_eq_fold (query : ℝ≥0) :
    componentGeometricProductFlow hd positive tau family query =
      foldProduct hd positive tau family query (Finset.univ.toList) := by
  funext initial label
  have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
    rw [family.particleSubsets_cover]
    exact Finset.mem_univ _
  obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
  rw [componentGeometricProductFlow_on hd positive tau family query initial index label member]
  exact (fold_on hd positive tau family query _ (Finset.nodup_toList _) initial index
    (Finset.mem_toList.mpr (Finset.mem_univ index)) label member).symm

/-- The existing disjoint-update proof, exposed in literal fold form for
the finite-fiber and finite-sum operator consumers. -/
theorem componentGeometricProductFlow_eq_foldr (query : ℝ≥0) :
    componentGeometricProductFlow hd positive tau family query =
      fun initial => (Finset.univ.toList : List (Fin k)).foldr
        (fun index state => componentGeometricUpdate hd positive tau
          (family.componentAtFin index) query state) initial :=
  product_eq_fold hd positive tau family query

/-- The existing null-image law for every actual component subproduct. -/
theorem fold_null (query : ℝ≥0) (indices : List (Fin k))
    (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (foldProduct hd positive tau family query indices '' bad) = 0 := by
  induction indices with
  | nil => simpa only [foldProduct, List.foldr_nil, Set.image_id'] using null
  | cons index indices ih =>
      have next := update_null hd positive tau (family.componentAtFin index) query _ ih
      simpa only [Set.image_image, foldProduct, List.foldr_cons] using next

/-- The SAME original physical product of prescribed component flows maps
all outer-null input sets to outer-null output sets. Every exceptional
extension remains present; no support or measurability premise is needed. -/
theorem volume_componentGeometricProduct_image_eq_zero (query : ℝ≥0)
    (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (componentGeometricProductFlow hd positive tau family query '' bad) = 0 := by
  rw [product_eq_fold hd positive tau family query]
  exact fold_null hd positive tau family query _ bad null

end
end Boltzmann.HardSphere.Section5ActualAE
