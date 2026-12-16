module

public import Boltzmann.HardSphere.Section5CreationTraceRerooting
public import Boltzmann.HardSphere.Section5TopologicalFixedRootUniqueness
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525PaperRootCarrier
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceOperator

/-!
# Fixed rerooting on the existing physical created quotient

The genuine trace survives rerooting with the same original selected forest.
Thus the existing created carrier, rather than a new quotient, supports this
operation. The old physical reroot isomorphism proves presentation independence
and the old single-layer recovery proves the fixed-root inverse law.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- A genuine original source with one externally prescribed root set. -/
def physicalSourceReroot
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) :
    Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N := by
  refine ⟨rerootBoundedPhysicalC source.1 roots, source.2.1,
    ⟨definition57RerootLabeledMolecule source.2.2.1 roots, ?_⟩⟩
  obtain ⟨schedule, ⟨trace⟩⟩ := source.2.2.2
  exact ⟨schedule.reroot roots, ⟨trace.reroot roots⟩⟩

/-- The original created representative rerooted with its actual trace. -/
def physicalCreatedReroot
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) :
    Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N := by
  refine ⟨definition57RerootLabeledMolecule target.1 roots, ?_⟩
  obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
  exact ⟨rerootBoundedPhysicalC base roots, forest, schedule.reroot roots, ⟨trace.reroot roots⟩⟩

/-- Fixed rerooting on the EXISTING physical created-class quotient. -/
def physicalCreatedClassReroot
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) (roots : Finset ℕ) :
    Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N :=
  Quotient.liftOn cls
    (fun target => definition510Equation525PhysicalCreatedClass (physicalCreatedReroot target roots))
    (fun _ _ ⟨iso⟩ => Quotient.sound ⟨physicalIso_reroot iso roots⟩)

/-- The original source forgetful map commutes with actual fixed rerooting. -/
theorem physicalCreatedClassReroot_source
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) :
    physicalCreatedClassReroot
        (definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget source)) roots =
      definition510Equation525PhysicalCreatedClass (definition510Equation525PhysicalForget (physicalSourceReroot source roots)) :=
  rfl

/-- Rerooting by the existing paper root set stays in the existing
paper-root subtype, retaining every original physical label. -/
theorem physicalCreatedClassReroot_hasPaperRoots
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots (physicalCreatedClassReroot cls (Finset.Icc 1 s)) := by
  refine Quotient.inductionOn cls ?_
  intro target
  change (definition57RerootLabeledMolecule target.1 (Finset.Icc 1 s)).labels.rootLabelSet
    (definition57RerootLabeledMolecule target.1 (Finset.Icc 1 s)).data.layers = Finset.Icc 1 s
  apply definition57RerootLabeledMolecule_rootLabelSet_eq
  rw [definition510Equation525PhysicalCreatedTarget_labelSet_eq_full target]
  exact Finset.Icc_subset_Icc le_rfl s_le_N

/-- Rerooting by the root set already present in a created representative
recovers its existing class by the proved single-layer physical isomorphism. -/
theorem physicalCreatedClassReroot_fixed
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (roots : Finset ℕ) (same : roots = target.1.labels.rootLabelSet target.1.data.layers) :
    physicalCreatedClassReroot (definition510Equation525PhysicalCreatedClass target) roots =
      definition510Equation525PhysicalCreatedClass target := by
  apply Quotient.sound
  exact ⟨(definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer target.1
    (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target) roots same).symm⟩

/-- Two consecutive external rerootings keep precisely the last prescribed
set; this equality changes no incidence or physical particle label. -/
theorem physicalCreatedClassReroot_twice
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (first second : Finset ℕ) :
    physicalCreatedClassReroot (physicalCreatedClassReroot cls first) second =
      physicalCreatedClassReroot cls second := by
  refine Quotient.inductionOn cls ?_
  intro target
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
