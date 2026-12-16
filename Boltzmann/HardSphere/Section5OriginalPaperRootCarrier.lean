module

public import Boltzmann.HardSphere.Section5ActualPaperRootExpansion
public import Boltzmann.HardSphere.Section5PhysicalBaseSourceTransport

/-!
# Exact intrinsic carrier of the original fixed-root expansion

Transport to the chosen normalized base is proved by actual creation chains.
Consequently the original trace image is exactly the free-ended part of the
existing fixed-[s] created carrier. No extra end decorations enter the sum.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- Free ends on the existing physical created quotient. -/
def physicalCreatedClassIsFull
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) : Prop :=
  Quotient.liftOn cls (fun target => target.1.data.IsFull)
    (fun _ _ ⟨iso⟩ => propext iso.dataIso.isFull_iff.symm)

/-- Changing root markers preserves every original end. -/
theorem physicalCreatedClassIsFull_reroot
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (roots : Finset ℕ) :
    physicalCreatedClassIsFull (physicalCreatedClassReroot cls roots) ↔
      physicalCreatedClassIsFull cls := by
  refine Quotient.inductionOn cls ?_
  intro target
  rfl

/-- A trace from any normalized presentation is represented in the original
sum, even when the quotient's chosen base uses different carrier names. -/
theorem normalizedSource_createdClassHasTrace
    (base : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma)
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase base.1)
      s_le_N parameters.Lambda)
    (target : Definition510Equation525PhysicalOrderedCreationTarget base.1 s_le_N forest) :
    ∃ baseClass, originalBaseCreatedClassHasTrace baseClass
      (definition510Equation525PhysicalCreatedClass
        (definition510Equation525PhysicalForget ⟨base.1, forest, target⟩)) := by
  let baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma := Quotient.mk _ base
  have same : Quotient.mk (normalizedPhysicalCSetoid N ell parameters.Lambda parameters.Gamma) base =
      Quotient.mk (normalizedPhysicalCSetoid N ell parameters.Lambda parameters.Gamma) baseClass.out :=
    (Quotient.out_eq baseClass).symm
  obtain ⟨iso⟩ := Quotient.exact same
  obtain ⟨moved, targetIso⟩ := physicalCreation_transportBaseIso base.1 baseClass.out.1 iso forest target
  refine ⟨baseClass, physicalBaseIsoForest base.1 baseClass.out.1 iso forest, moved, ?_⟩
  exact Quotient.sound ⟨(Classical.choice targetIso).symm⟩

/-- The original normalized trace image contains only free-ended targets. -/
theorem originalCreatedClassHasTrace_isFull
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N}
    (member : ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls) :
    physicalCreatedClassIsFull cls := by
  obtain ⟨baseClass, forest, target, targetClass⟩ := member
  obtain ⟨schedule, ⟨trace⟩⟩ := target.2
  rw [← targetClass]
  exact full_source_of_complete_deletion trace.allODeletion baseClass.out.2.1

/-- The exact original fixed-root image is characterized intrinsically:
the existing created class has free ends and precisely the paper roots [s]. -/
theorem paperRootCreatedClassHasOriginalTrace_iff
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :
    paperRootCreatedClassHasOriginalTrace cls ↔
      physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls := by
  constructor
  · intro member
    refine ⟨?_, paperRootCreatedClassHasOriginalTrace_hasPaperRoots member⟩
    obtain ⟨original, originalMember, rfl⟩ := member
    exact (physicalCreatedClassIsFull_reroot original _).mpr
      (originalCreatedClassHasTrace_isFull originalMember)
  · refine Quotient.inductionOn cls ?_
    intro target ⟨full, roots⟩
    obtain ⟨base, forest, schedule, ⟨trace⟩⟩ := target.2
    let source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N :=
      ⟨base, forest, target.1, schedule, ⟨trace⟩⟩
    let rerooted := physicalSourceReroot source (Finset.Icc 1 N)
    have baseFull : rerooted.1.1.1.1.data.IsFull := trace.allODeletion.target_isFull full
    have baseRoots : ∀ line, rerooted.1.1.1.1.data.layers.IsRootLine line := by
      apply (definition57AllLinesRoot_iff
        (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase rerooted.1))).mp
      exact (rerootFullC_rootLabelSet (definition510Equation525PhysicalUnderlyingBase base)
        (Finset.Icc 1 N) (Finset.Subset.refl _)).trans
          (definition510BaseLineLabeling_labelSet _).symm
    let normalized : NormalizedPhysicalCRepresentative N ell parameters.Lambda parameters.Gamma :=
      ⟨rerooted.1, baseFull, baseRoots⟩
    refine ⟨physicalCreatedClassReroot (definition510Equation525PhysicalCreatedClass target)
      (Finset.Icc 1 N), ?_, ?_⟩
    · exact normalizedSource_createdClassHasTrace normalized rerooted.2.1 rerooted.2.2
    · rw [physicalCreatedClassReroot_twice]
      exact physicalCreatedClassReroot_fixed target (Finset.Icc 1 s) roots.symm

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The actual truncated dynamics is the complete sum over the intrinsically
specified free-ended paper-root carrier, with coefficient one and absolute
convergence on one output conull set before all densities. -/
theorem ae_actualTruncatedOperator_eq_fullPaperRootSum (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
            physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls} =>
          |physicalCreatedClassOperator hd positive two tau cls.1 density output|) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
                physicalCreatedClassIsFull cls ∧ Definition510Equation525PhysicalCreatedClassHasPaperRoots cls},
              physicalCreatedClassOperator hd positive two tau cls.1 density output := by
  have predicates : (paperRootCreatedClassHasOriginalTrace (N := N) (ell := ell)
      (parameters := parameters) (s_le_N := s_le_N)) =
      (fun cls => physicalCreatedClassIsFull cls ∧
        Definition510Equation525PhysicalCreatedClassHasPaperRoots cls) :=
    funext fun cls => propext (paperRootCreatedClassHasOriginalTrace_iff cls)
  have original := ae_actualTruncatedOperator_eq_paperRootImageSum
    (ell := ell) (s_le_N := s_le_N) hd positive two tau ellPositive
  rw [predicates] at original
  exact original

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
