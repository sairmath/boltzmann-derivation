module

public import Boltzmann.HardSphere.Section5OriginalSourceOperatorBridge
public import Boltzmann.HardSphere.RootedPenroseEquation528ComponentSupports
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalRestriction

/-!
# Actual original retained and discarded geometric products

Use the original rooted forest partition and the existing disjoint-update
reader. Both raw subproducts have proved finite fibers, so the complete
signed source operator separates into two genuine geometric fiber sums.
The entire original paper/AL weight remains at the original input; moving
its retained factors across the discarded operator is a subsequent step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)
  {IsComponent : Definition55ComponentRealizationPredicate N ell}
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k) IsComponent ambient)

/-- The existing actual component product splits over any literal component
partition, including exceptional inputs. No new component flow is chosen. -/
theorem componentGeometricProduct_partition (selected : Finset (Fin k)) (query : ℝ≥0) :
    componentGeometricProductFlow hd positive tau family query =
      foldProduct hd positive tau family query selected.toList ∘
        foldProduct hd positive tau family query (Finset.univ \ selected).toList := by
  let indices := selected.toList ++ (Finset.univ \ selected).toList
  have distinct : indices.Nodup := by
    apply List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _)
    apply List.disjoint_left.mpr
    intro index left right
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp right)).2 (Finset.mem_toList.mp left)
  have every (index : Fin k) : index ∈ indices := by
    change index ∈ selected.toList ++ (Finset.univ \ selected).toList
    simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Classical.em _
  have whole : componentGeometricProductFlow hd positive tau family query =
      foldProduct hd positive tau family query indices := by
    funext initial label
    have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
      rw [family.particleSubsets_cover]
      exact Finset.mem_univ _
    obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
    rw [componentGeometricProductFlow_on hd positive tau family query initial index label member]
    exact (fold_on hd positive tau family query indices distinct initial index (every index) label member).symm
  rw [whole]
  funext initial
  exact List.foldr_append

namespace Topological
variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The literal original component indices retained by the rooted forest.
This is the pre-existing paper partition with its one-based labels converted
to the existing implementation index; no geometric support is approximated. -/
def sourceRetainedComponentIndices
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    Finset (Fin (definition55AmbientComponentCount (definition510Equation525PhysicalUnderlyingBase source.1))) :=
  (definition510RetainedComponentLabelSet (definition510Equation525PhysicalUnderlyingBase source.1)
    s_le_N (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase source.1))
    source.2.1).map (definition46ParticleLabelEquivFin _).toEmbedding

/-- Actual prescribed flow of the original retained C clusters. -/
def sourceRetainedGeometricFlow
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (query : ℝ≥0) : Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  foldProduct hd positive tau
    (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase source.1))
    query (sourceRetainedComponentIndices source).toList

/-- Actual prescribed flow of the complementary original discarded C clusters. -/
def sourceDiscardedGeometricFlow
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (query : ℝ≥0) : Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  foldProduct hd positive tau
    (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase source.1))
    query (Finset.univ \ sourceRetainedComponentIndices source).toList

/-- Both actual subproducts have finite complete fibers at every output,
so arbitrary signed densities are summable on each of these fibers. -/
theorem sourceSplitGeometricFlow_finite_fibers
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (query : ℝ≥0) (output : Definition51FullConfiguration d N) :
    {initial | sourceRetainedGeometricFlow hd positive tau source query initial = output}.Finite ∧
      {initial | sourceDiscardedGeometricFlow hd positive tau source query initial = output}.Finite :=
  ⟨fold_finite_fiber hd positive tau _ query _ output,
    fold_finite_fiber hd positive tau _ query _ output⟩

/-- The complete actual source-class operator on retained/discarded
geometric fibers, on ONE output conull set before ALL real densities.
The full original signed weight is retained inside the exact inner fiber. -/
theorem ae_physicalSourceClassOperator_eq_splitGeometricRaw
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassOperator hd positive two tau
            (definition510Equation525PhysicalExtensionalSourceClass source) density output =
          phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau source tau.1)
            (phaseFiberSumReal (sourceDiscardedGeometricFlow hd positive tau source tau.1)
              (fun initial => physicalSourceWeight hd positive two tau.1 source initial * density initial)) output := by
  filter_upwards [ae_physicalSourceClassOperator_eq_originalGeometricRaw hd positive two tau source]
    with output read
  intro density
  have original := read density
  change physicalSourceClassOperator hd positive two tau
      (definition510Equation525PhysicalExtensionalSourceClass source) density output =
    phaseFiberSumReal
      (componentGeometricProductFlow hd positive tau
        (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase source.1)) tau.1)
      (fun initial => physicalSourceWeight hd positive two tau.1 source initial * density initial) output at original
  rw [componentGeometricProduct_partition hd positive tau _ (sourceRetainedComponentIndices source)] at original
  exact original.trans (phaseFiberSumReal_comp _ _
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau source tau.1 point).2)
    (fun point => (sourceSplitGeometricFlow_finite_fibers hd positive tau source tau.1 point).1) _ output)

end Topological
end
end Boltzmann.HardSphere.Section5ActualAE
