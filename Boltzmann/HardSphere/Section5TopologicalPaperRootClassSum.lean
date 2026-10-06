module

public import Boltzmann.HardSphere.Section5TopologicalCreatedClassSum
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525PaperRootCarrier

/-!
# Actual equation-(5.25) reindexing with the fixed paper root set

Restrict the EXISTING extensional source classes by the existing intrinsic
root predicate on their created classes. The raw readback is exactly the
paper base-root set [s], not a sum over root markings. On the created side
use the existing paper-root subtype. The proved common output identity,
original bijection and finite indexing now give the actual full-weight
source/created operator equality on this fixed paper carrier.
This is the source-to-created reindexing, not the preceding Penrose
evaluation, the later [Definition 3.3] root averaging, or equation (5.15).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The source-class restriction reads EXACTLY as the original raw base
having intrinsic root-label set [s]. No root marking is varied or averaged. -/
theorem physicalSourceClass_paperRoots_iff
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          (definition510Equation525PhysicalExtensionalSourceClass source)) ↔
      Definition510Equation525PhysicalSourceHasPaperRoots source :=
  (definition510Equation525PhysicalSource_hasPaperRoots_iff_target source).symm

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- Complete actual source sum with ONLY the one fixed paper root set [s].
The carrier and relation stay unchanged; its existing root predicate masks
the other classes. Finite indexing supplies pointwise convergence. -/
def physicalPaperRootSourceClassSum : Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57LinearOperatorSeries
    (fun sourceClass : Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N =>
      if Definition510Equation525PhysicalCreatedClassHasPaperRoots
          (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass)
      then physicalSourceClassOperator hd positive two tau sourceClass else 0)
    (by
      letI := definition510PhysicalExtensionalSourceClass_finite (N := N) (ell := ell)
        (s_le_N := s_le_N) two
      intro density output
      exact Summable.of_finite)

/-- Complete actual target sum over the EXISTING paper-root created-class
subtype, retaining the original target sign, paper factors and full AL. -/
def physicalPaperRootCreatedClassSum : Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57LinearOperatorSeries
    (fun target : Definition510Equation525PhysicalPaperRootCreatedClass N ell s parameters s_le_N =>
      physicalCreatedClassOperator hd positive two tau target.1)
    (by
      letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
      intro density output
      exact Summable.of_finite)

/-- The actual complete (5.25) source-to-created reindexing with intrinsic
root set [s], on ONE output conull set before ALL densities. Reconstruction,
full AL compatibility, convergence and the bijection are all already proved;
none is inserted as a premise. Both sides retain coefficient one per class. -/
theorem ae_physicalPaperRootSourceClassSum_eq_createdClassSum :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalPaperRootSourceClassSum (ell := ell) (s_le_N := s_le_N) hd positive two tau density output =
          physicalPaperRootCreatedClassSum (ell := ell) (s_le_N := s_le_N) hd positive two tau density output := by
  filter_upwards [ae_physicalClassOperators_source_created (N := N) (ell := ell)
    (s_le_N := s_le_N) hd positive two tau] with output compatible
  intro density
  change (∑' sourceClass,
      (if Definition510Equation525PhysicalCreatedClassHasPaperRoots
          (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass)
        then physicalSourceClassOperator hd positive two tau sourceClass else 0) density output) =
    ∑' target : Definition510Equation525PhysicalPaperRootCreatedClass N ell s parameters s_le_N,
      physicalCreatedClassOperator hd positive two tau target.1 density output
  calc
    _ = ∑' sourceClass,
        (if Definition510Equation525PhysicalCreatedClassHasPaperRoots
            (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass)
          then physicalCreatedClassOperator hd positive two tau
            (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass) density output else 0) := by
      apply tsum_congr
      intro sourceClass
      split_ifs with roots
      · exact compatible sourceClass density
      · rfl
    _ = ∑' target : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        (if Definition510Equation525PhysicalCreatedClassHasPaperRoots target
          then physicalCreatedClassOperator hd positive two tau target density output else 0) :=
      (definition510Equation525PhysicalExtensionalBijectionBoundary_proved
        (N := N) (ell := ell) (s_le_N := s_le_N)).equiv.tsum_eq
        (fun target => if Definition510Equation525PhysicalCreatedClassHasPaperRoots target
          then physicalCreatedClassOperator hd positive two tau target density output else 0)
    _ = _ := by
      let roots : Set (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :=
        {target | Definition510Equation525PhysicalCreatedClassHasPaperRoots target}
      let value : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N → ℝ :=
        fun target => physicalCreatedClassOperator hd positive two tau target density output
      have subtypeSum : (∑' target : roots, value target.1) = ∑' target, roots.indicator value target :=
        tsum_subtype roots value
      calc
        _ = ∑' target, roots.indicator value target := by
          apply tsum_congr
          intro target
          rfl
        _ = _ := subtypeSum.symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
