module

public import Boltzmann.HardSphere.Section5OriginalForestClassDisjoint

/-!
# The original base-class masks form a disjoint partition

All-O reconstruction identifies the original base class from any created
class that admits a trace. Together with literal forest uniqueness, this
gives coefficient one and a summable original-base-class series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- Every forest in the original literal selection carrier occurs in
the finite Penrose sum; the totalization outside the domain adds nothing. -/
theorem originalSelectionForest_mem_range
    (base : Definition55FullOneLayerCMolecule N ell) (two : 2 ≤ parameters.Lambda)
    (forest : Definition510SelectionForest base s_le_N parameters.Lambda) :
    forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N parameters.Lambda two).toPenroseMapSpecification.range
      (definition510PossibleOverlapSet base) := by
  obtain ⟨edges, member, selected⟩ := Finset.mem_image.mp forest.2
  apply Finset.mem_image.mpr
  refine ⟨edges, member, ?_⟩
  apply Subtype.ext
  exact ((definition510RootedTruncatedPenroseData base s_le_N).rootedPi_val_of_mem
    parameters.Lambda (definition510PossibleOverlapSet base) member).trans selected

/-- The existing created class admits an original trace over this chosen
representative of the normalized original C class. -/
def originalBaseCreatedClassHasTrace
    (baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) : Prop :=
  ∃ forest, originalForestCreatedClassHasTrace baseClass.out.1 forest cls

/-- A created class cannot be counted under two original normalized C classes. -/
theorem originalBaseCreatedClassHasTrace_base_unique
    {first second : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma}
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N}
    (firstTrace : originalBaseCreatedClassHasTrace first cls)
    (secondTrace : originalBaseCreatedClassHasTrace second cls) : first = second := by
  obtain ⟨firstForest, firstTarget, firstClass⟩ := firstTrace
  obtain ⟨secondForest, secondTarget, secondClass⟩ := secondTrace
  have targetIso : Nonempty (PhysicalLabeledMoleculeIso firstTarget.1 secondTarget.1) :=
    Quotient.exact (firstClass.trans secondClass.symm)
  obtain ⟨baseIso, _⟩ := definition510Equation525PhysicalExtensionalReconstructionCriterion_proved
    ⟨first.out.1, firstForest, firstTarget⟩ ⟨second.out.1, secondForest, secondTarget⟩ targetIso
  have same : Quotient.mk (normalizedPhysicalCSetoid N ell parameters.Lambda parameters.Gamma) first.out =
      Quotient.mk (normalizedPhysicalCSetoid N ell parameters.Lambda parameters.Gamma) second.out :=
    Quotient.sound ⟨baseIso⟩
  simpa only [Quotient.out_eq] using same

/-- Summing all original forests gives coefficient one for each reachable
created class and zero otherwise, without any creation-order index. -/
theorem originalForestCreatedClass_mask_sum
    (baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
    (two : 2 ≤ parameters.Lambda)
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) (value : ℝ) :
    let base := definition510Equation525PhysicalUnderlyingBase baseClass.out.1
    (∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N parameters.Lambda two).toPenroseMapSpecification.range
      (definition510PossibleOverlapSet base),
      if originalForestCreatedClassHasTrace baseClass.out.1 forest cls then value else 0) =
        if originalBaseCreatedClassHasTrace baseClass cls then value else 0 := by
  dsimp only
  by_cases member : originalBaseCreatedClassHasTrace baseClass cls
  · obtain ⟨forest, hasTrace⟩ := member
    rw [ite_eq_left ⟨forest, hasTrace⟩]
    rw [Finset.sum_eq_single forest]
    · exact ite_eq_left hasTrace
    · intro other _ different
      exact ite_eq_right (fun otherTrace => different
        (originalForestCreatedClassHasTrace_forest_unique baseClass.out.1 otherTrace hasTrace))
    · exact fun absent => (absent (originalSelectionForest_mem_range _ two forest)).elim
  · rw [ite_eq_right member]
    apply Finset.sum_eq_zero
    intro forest _
    exact ite_eq_right (fun hasTrace => member ⟨forest, hasTrace⟩)

/-- The complete original-base series of one created class is summable
and has coefficient exactly one on the actual trace image. -/
theorem originalBaseCreatedClass_mask_tsum
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) (value : ℝ) :
    Summable (fun baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
      if originalBaseCreatedClassHasTrace baseClass cls then value else 0) ∧
    (∑' baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
      if originalBaseCreatedClassHasTrace baseClass cls then value else 0) =
        if ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls then value else 0 := by
  by_cases member : ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls
  · obtain ⟨baseClass, hasTrace⟩ := member
    have outside (other : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
        (different : other ≠ baseClass) :
        (if originalBaseCreatedClassHasTrace other cls then value else 0) = 0 :=
      ite_eq_right (fun otherTrace => different (originalBaseCreatedClassHasTrace_base_unique otherTrace hasTrace))
    constructor
    · apply summable_of_hasFiniteSupport
      apply (Set.finite_singleton baseClass).subset
      intro other nonzero
      by_contra different
      exact nonzero (outside other different)
    · rw [tsum_eq_single baseClass outside, ite_eq_left hasTrace, ite_eq_left ⟨baseClass, hasTrace⟩]
  · have allZero (baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma) :
        (if originalBaseCreatedClassHasTrace baseClass cls then value else 0) = 0 :=
      ite_eq_right (fun hasTrace => member ⟨baseClass, hasTrace⟩)
    simp only [allZero, summable_zero, tsum_zero, ite_eq_right member, and_self]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
