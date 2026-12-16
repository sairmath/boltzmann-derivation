module

public import Boltzmann.HardSphere.Section5TopologicalCreatedWeight
public import Boltzmann.HardSphere.Section5TopologicalSourceClassSum

/-!
# Actual complete equation-(5.25) source-to-created operator reindexing

The created representative uses its own original geometric operator, actual
canonical deletion/chart, and complete reconstructed body weight. Original
geometric reconstruction and actual output presentation invariance prove
compatibility with EVERY source. Finite original classes give a common
output conull set before all densities and all source classes. The proved
original bijection then reindexes the entire concrete operator sum.
The separate paper-root restriction and Penrose evaluation are not inferred
from this broad all-physical-label equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- Original mixed geometric linear operator of the actual created target,
with its own canonical chart/deletion and COMPLETE reconstructed weight. -/
def physicalCreatedGeometricLinearOperator
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  geometricWeightedPullbackLinearOperator
    (definition510PhysicalCreatedCanonicalCarrierBoundary target).clusters.globalDeletion
    Identity.equivFin hd positive tau (definition510PhysicalCreatedCanonicalInputEquiv target d).toEquiv
    (physicalCreatedWeight hd positive two tau.1 target)

/-- The actual source and its LITERAL created representative have equal
complete geometric linear operators at every output, by proved pointwise
weight compatibility. Neither operator equality nor naturality is assumed. -/
theorem physicalSourceGeometricLinearOperator_eq_created
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    physicalSourceGeometricLinearOperator hd positive two tau source =
      physicalCreatedGeometricLinearOperator hd positive two tau
        (definition510Equation525PhysicalForget source) := by
  have weights := funext (physicalSourceWeight_eq_createdWeight hd positive two tau.1 source)
  unfold physicalSourceGeometricLinearOperator physicalCreatedGeometricLinearOperator
  rw [weights]

/-- General created presentations agree on one OUTPUT conull set before
all densities. Their independently canonical target charts/deletions remain. -/
theorem ae_physicalCreatedGeometricLinearOperator_presentation_eq
    {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}
    (iso : PhysicalLabeledMoleculeIso first.1 second.1) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalCreatedGeometricLinearOperator hd positive two tau first density output =
          physicalCreatedGeometricLinearOperator hd positive two tau second density output := by
  let firstSource := definition510Equation525PhysicalChosenSourceOfCreated first
  let secondSource := definition510Equation525PhysicalChosenSourceOfCreated second
  have targetIso : PhysicalLabeledMoleculeIso (definition510Equation525PhysicalForget firstSource).1
      (definition510Equation525PhysicalForget secondSource).1 := by
    simpa only [firstSource, secondSource, definition510Equation525PhysicalForget_chosenSourceOfCreated] using iso
  obtain ⟨sourceIso⟩ := definition510Equation525PhysicalExtensionalRawUniquenessCriterion_of_reconstruction
    definition510Equation525PhysicalExtensionalReconstructionCriterion_proved firstSource secondSource ⟨targetIso⟩
  have comparison : ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceGeometricLinearOperator hd positive two tau firstSource density output =
          physicalSourceGeometricLinearOperator hd positive two tau secondSource density output :=
    ae_physicalSourceWeight_geometricOperator_presentation_eq hd positive two tau sourceIso
  simpa only [physicalSourceGeometricLinearOperator_eq_created, firstSource, secondSource,
    definition510Equation525PhysicalForget_chosenSourceOfCreated] using comparison

/-- Concrete operator on the EXISTING created-target quotient, using that
class's own representative, without imposing pointwise class invariance. -/
def physicalCreatedClassOperator
    (createdClass : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  physicalCreatedGeometricLinearOperator hd positive two tau createdClass.out

/-- Every original target reads the created class operator on one output
conull set before all densities, with the target's actual full weight. -/
theorem ae_physicalCreatedClassOperator_eq_geometric
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalCreatedClassOperator hd positive two tau
            (definition510Equation525PhysicalCreatedClass target) density output =
          physicalCreatedGeometricLinearOperator hd positive two tau target density output := by
  obtain ⟨iso⟩ := Quotient.mk_out
    (s := definition510Equation525PhysicalCreatedRepresentativeSetoid N ell s parameters s_le_N) target
  exact ae_physicalCreatedGeometricLinearOperator_presentation_eq hd positive two tau iso

/-- ONE output conull set before ALL source classes and densities supplies
the complete original source-to-created class operator compatibility. -/
theorem ae_physicalClassOperators_source_created :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N)
        (density : Definition51FullConfiguration d N → ℝ),
        physicalSourceClassOperator hd positive two tau sourceClass density output =
          physicalCreatedClassOperator hd positive two tau
            (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass) density output := by
  letI := definition510PhysicalExtensionalSourceClass_finite (N := N) (ell := ell)
    (s_le_N := s_le_N) two
  apply ae_all_iff.mpr
  intro sourceClass
  refine Quotient.inductionOn sourceClass ?_
  intro source
  filter_upwards [ae_physicalSourceClassOperator_eq_geometric hd positive two tau source,
    ae_physicalCreatedClassOperator_eq_geometric hd positive two tau
      (definition510Equation525PhysicalForget source)] with output sourceRead targetRead
  intro density
  exact (sourceRead density).trans
    ((congrArg (fun operator : Definition57LinearOperator (Definition51FullConfiguration d N) =>
      operator density output) (physicalSourceGeometricLinearOperator_eq_created hd positive two tau source)).trans
      (targetRead density).symm)

/-- The entire created-class operator sum, whose pointwise convergence
follows from proved finite created indexing without an analytic premise. -/
def physicalCreatedClassSum : Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57LinearOperatorSeries
    (physicalCreatedClassOperator (N := N) (ell := ell) (s_le_N := s_le_N) hd positive two tau)
    (by
      letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
      intro density output
      exact Summable.of_finite)

/-- Actual complete source-to-created operator reindexing on the existing
physical quotients, with no reconstruction, compatibility or summability
premise. This is the broad all-label step of (5.25), retaining the full AL. -/
theorem ae_physicalSourceClassSum_eq_createdClassSum :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        physicalSourceClassSum (ell := ell) (s_le_N := s_le_N) hd positive two tau density output =
          physicalCreatedClassSum (ell := ell) (s_le_N := s_le_N) hd positive two tau density output := by
  filter_upwards [ae_physicalClassOperators_source_created (N := N) (ell := ell)
    (s_le_N := s_le_N) hd positive two tau] with output compatible
  intro density
  change (∑' sourceClass, physicalSourceClassOperator hd positive two tau sourceClass density output) =
    ∑' createdClass, physicalCreatedClassOperator hd positive two tau createdClass density output
  calc
    _ = ∑' sourceClass, physicalCreatedClassOperator hd positive two tau
        (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass) density output :=
      tsum_congr (fun sourceClass => compatible sourceClass density)
    _ = _ := definition510Equation525PhysicalExtensionalBijectionBoundary_proved.equiv.tsum_eq
      (fun createdClass => physicalCreatedClassOperator hd positive two tau createdClass density output)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
