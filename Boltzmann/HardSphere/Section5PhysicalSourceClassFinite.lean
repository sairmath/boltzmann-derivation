module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection
public import Boltzmann.HardSphere.RootedPenroseCreationClassification
public import Boltzmann.HardSphere.RootedPenroseCreationRecollisionCounts
public import Boltzmann.HardSphere.Remark513Equation532Definition57GlobalCollisionBound
public import Boltzmann.HardSphere.Remark513Equation532FixedCountRawCountReduction

/-!
# Finiteness of the complete physical source quotient

Every genuine creation trace transports the original component caps to
the created clusters and gives their forest property. Existing global
collision bounds and the existing bounded raw-incidence code therefore
bound ALL created representatives at fixed physical particle number.
The already proved source-to-created injection then gives finiteness of
the original extensional source quotient. No enumeration, class-sum
convergence, root-support restriction or new equivalence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

private theorem created_particleCount
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    target.1.data.incidence.particleLineNumber = N := by
  rw [← target.1.labels.card_labelSet,
    definition510Equation525PhysicalCreatedTarget_labelSet_eq_full target]
  simp

private theorem created_clusterBounds
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Definition57ExactEveryClusterWithinBounds parameters target.1 := by
  obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
  intro cluster
  exact ⟨trace.targetExactClusterParticleNumber_le_of_baseComponentsBounded base.2 cluster,
    trace.targetExactClusterRecollisionNumber_le_of_baseComponentsBounded base.2 cluster⟩

private theorem created_forest (two : 2 ≤ parameters.Lambda)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    Definition57ExactClusterGraphIsForest target.1 := by
  obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
  exact trace.targetExactClusterGraphIsForest_of_selectionForest s_le_N parameters.Lambda two forest rfl

/-- The ENTIRE original created representative carrier is finite. The
original trace supplies cluster caps and foresthood; the previous generic
finite code is reused without a new graph encoding or enumeration premise. -/
theorem definition510PhysicalCreatedRepresentative_finite (two : 2 ≤ parameters.Lambda) :
    Finite (Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) := by
  let collisionBound := N * (parameters.Lambda + parameters.Gamma)
  let atomBound := collisionBound + N
  letI : Finite (BoundedSingleLayerNormalizedLabeledMolecule
      atomBound (4 * atomBound + N) (4 * atomBound) N (Nat.choose (N + 1) 2) ell N) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite _ _ _ _ _ _ _
  let encode : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N →
      BoundedSingleLayerNormalizedLabeledMolecule
        atomBound (4 * atomBound + N) (4 * atomBound) N (Nat.choose (N + 1) 2) ell N :=
    fun target => ⟨target.1,
      definition57Exact_fixedParticle_rawCountBounds_of_collisionAtoms_le target.1 N collisionBound
        (created_particleCount target) (created_forest two target)
        (definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma parameters target.1 N
          (created_particleCount target) (created_clusterBounds target)),
      definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target,
      created_particleCount target, by
        change target.1.labels.labelSet = Finset.Icc 1 target.1.data.incidence.particleLineNumber
        rw [created_particleCount target]
        exact definition510Equation525PhysicalCreatedTarget_labelSet_eq_full target⟩
  apply Finite.of_injective encode
  intro first second equal
  apply Subtype.ext
  exact congrArg (fun code : BoundedSingleLayerNormalizedLabeledMolecule
    atomBound (4 * atomBound + N) (4 * atomBound) N (Nat.choose (N + 1) 2) ell N => code.1) equal

/-- Complete physical created classes are finite, retaining both regular
and error traces and every allowed root marking in the original carrier. -/
theorem definition510PhysicalCreatedClass_finite (two : 2 ≤ parameters.Lambda) :
    Finite (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) := by
  letI := definition510PhysicalCreatedRepresentative_finite (N := N) (ell := ell)
    (s_le_N := s_le_N) two
  infer_instance

/-- Finiteness of the EXISTING extensional source classes follows from the
proved original source-to-created injection. No arbitrary presentation
choices or hidden creation-witness multiplicities enter the index. -/
theorem definition510PhysicalExtensionalSourceClass_finite (two : 2 ≤ parameters.Lambda) :
    Finite (Definition510Equation525PhysicalExtensionalSourceClass N ell s parameters s_le_N) := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  exact Finite.of_injective definition510Equation525PhysicalForgetExtensionalSourceClass
    definition510Equation525PhysicalForgetExtensionalSourceClass_injective

end
end Boltzmann.HardSphere
