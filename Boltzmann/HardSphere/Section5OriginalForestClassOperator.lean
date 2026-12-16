module

public import Boltzmann.HardSphere.Section5OriginalForestClassSum

/-!
# Actual operator substitution of the complete forest class sum

The original component geometric product maps input null sets to null sets
and has finite raw fibers. Thus the actual complete input class identity
holds on EVERY original preimage at one output conull set, before all real
densities. Both sums are finite, so their interchange needs no extra premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (base : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The actual original component-product operator with the complete class
weight over the specified original forest. Every raw preimage is retained. -/
def originalForestCreatedClassOperator
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base.1)
      s_le_N parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  ∑' initial : {initial // componentGeometricProductFlow hd positive tau
      (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase base.1))
      tau.1 initial = output},
    originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial.1 * density initial.1

/-- ONE output conull set precedes ALL forests and densities in the actual
forest-operator expansion into complete original physical created classes.
The joint absolute series is summable by the proved finite raw fibers. -/
theorem ae_actualPenroseForestOperator_eq_createdClassSum :
    let original := definition510Equation525PhysicalUnderlyingBase base.1
    let product := componentGeometricProductFlow hd positive tau
      (definition55CanonicalIndexedComponentFamily original) tau.1
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (forest : Definition510SelectionForest original s_le_N parameters.Lambda)
        (density : Definition51FullConfiguration d N → ℝ),
        Summable (fun indexed :
          Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N ×
            {initial // product initial = output} =>
          |originalForestCreatedClassWeight hd positive two tau.1 base.1 forest indexed.1 indexed.2.1 *
            density indexed.2.1|) ∧
        actualPenroseForestOperator original hd positive parameters.Lambda parameters.Gamma
          tau s_le_N two forest density output =
          ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
            originalForestCreatedClassOperator base hd positive two tau forest cls density output := by
  dsimp only
  let original := definition510Equation525PhysicalUnderlyingBase base.1
  let family := definition55CanonicalIndexedComponentFamily original
  let product := componentGeometricProductFlow hd positive tau family tau.1
  let good (initial : Definition51FullConfiguration d N) :=
    ∀ forest : Definition510SelectionForest original s_le_N parameters.Lambda,
      (∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial) =
        actualPenroseForestWeight original hd positive parameters.Lambda parameters.Gamma
          tau s_le_N two forest initial
  have goodAE : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, good initial := by
    filter_upwards [ae_originalForestCreatedClassSum_eq_forestWeight (s_le_N := s_le_N) base hd positive two tau]
      with initial sums
    exact fun forest => (sums forest).2
  have null : volume {initial | ¬ good initial} = 0 := ae_iff.mp goodAE
  have imageNull : volume (product '' {initial | ¬ good initial}) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive tau family tau.1 _ null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  letI : Finite {initial // product initial = output} :=
    (finite_componentGeometricProduct_fiber hd positive tau family tau.1 output).to_subtype
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI := Fintype.ofFinite {initial // product initial = output}
  letI := Fintype.ofFinite (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
  intro forest density
  refine ⟨Summable.of_finite, ?_⟩
  calc
    _ = ∑' initial : {initial // product initial = output},
        (∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial.1) * density initial.1 := by
      apply tsum_congr
      intro initial
      have inputGood : good initial.1 := by
        by_contra bad
        exact outside ⟨initial.1, bad, initial.2⟩
      rw [inputGood forest]
    _ = _ := by
      unfold originalForestCreatedClassOperator
      change (∑' initial : {initial // product initial = output},
        (∑' cls, originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial.1) * density initial.1) =
        ∑' cls, ∑' initial : {initial // product initial = output},
          originalForestCreatedClassWeight hd positive two tau.1 base.1 forest cls initial.1 * density initial.1
      simp only [tsum_fintype, Finset.sum_mul]
      exact Finset.sum_comm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
