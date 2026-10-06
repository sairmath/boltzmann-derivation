module

public import Boltzmann.HardSphere.Section5ActualCreatedClassExpansion
public import Boltzmann.HardSphere.Section5OriginalSourceOperatorBridge
public import Boltzmann.HardSphere.Section5OriginalCreatedClassPartition

/-!
# The actual dynamics as one complete created-class sum

The exact trace masks partition the original normalized C-class and forest
indices. Each created class has at most one such base and forest. Therefore
the complete nested expansion flattens with coefficient one. Summability is
derived from this partition and the finite existing created-class carrier.
The image of the original normalized carrier remains explicit here; fixed
paper roots and their later label average are separate consumers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (two : 2 ≤ parameters.Lambda) (tau : PositiveLayerWidth)

/-- The full created operator restricted to the exact image of the original
normalized C-class/forest carrier, with coefficient one per physical class. -/
def actualFlatCreatedClassOperator
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls then
    physicalCreatedClassOperator hd positive two tau cls density output else 0

/-- Every original class expansion equals its disjoint mask of the
existing created-class operators, before all densities on one output AE set. -/
theorem ae_actualCreatedExpansion_eq_baseMaskSum :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
        (density : Definition51FullConfiguration d N → ℝ),
        actualCreatedExpansionClassOperator (s_le_N := s_le_N) hd positive two tau baseClass density output =
          ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
            if originalBaseCreatedClassHasTrace baseClass cls then
              physicalCreatedClassOperator hd positive two tau cls density output else 0 := by
  letI := normalizedPhysicalCClass_countable N ell parameters.Lambda parameters.Gamma
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI := Fintype.ofFinite (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
  have every := ae_all_iff.mpr fun baseClass : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
    ae_all_iff.mpr fun forest : Definition510SelectionForest
        (definition510Equation525PhysicalUnderlyingBase baseClass.out.1) s_le_N parameters.Lambda =>
      ae_all_iff.mpr fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
      ae_originalForestCreatedClassOperator_eq_masked hd positive two tau baseClass.out forest cls
  filter_upwards [every] with output read
  intro baseClass density
  unfold actualCreatedExpansionClassOperator
  calc
    _ = ∑ forest ∈ (definition510RootedTruncatedPenroseCertificate
        (definition510Equation525PhysicalUnderlyingBase baseClass.out.1) s_le_N parameters.Lambda two).toPenroseMapSpecification.range
        (definition510PossibleOverlapSet (definition510Equation525PhysicalUnderlyingBase baseClass.out.1)),
        ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
          if originalForestCreatedClassHasTrace baseClass.out.1 forest cls then
            physicalCreatedClassOperator hd positive two tau cls density output else 0 := by
      apply Finset.sum_congr rfl
      intro forest _
      exact tsum_congr fun cls => read baseClass forest cls density
    _ = ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
        ∑ forest ∈ (definition510RootedTruncatedPenroseCertificate
          (definition510Equation525PhysicalUnderlyingBase baseClass.out.1) s_le_N parameters.Lambda two).toPenroseMapSpecification.range
          (definition510PossibleOverlapSet (definition510Equation525PhysicalUnderlyingBase baseClass.out.1)),
          if originalForestCreatedClassHasTrace baseClass.out.1 forest cls then
            physicalCreatedClassOperator hd positive two tau cls density output else 0 := by
      simp only [tsum_fintype]
      exact Finset.sum_comm
    _ = _ := tsum_congr fun cls => originalForestCreatedClass_mask_sum baseClass two cls _

/-- The actual truncated operator is the complete single created-class
sum over the original normalized trace image. The cross-class exchange is
justified by proved summability of every disjoint class mask, not assumed. -/
theorem ae_actualTruncatedOperator_eq_flatCreatedSum (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
          |actualFlatCreatedClassOperator hd positive two tau cls density output|) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
              actualFlatCreatedClassOperator hd positive two tau cls density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI := Fintype.ofFinite (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
  filter_upwards [ae_actualCreatedExpansion_eq_baseMaskSum (ell := ell) (s_le_N := s_le_N) hd positive two tau,
    ae_actualTruncatedOperator_eq_createdExpansion (ell := ell) (s_le_N := s_le_N) hd positive two tau ellPositive]
    with output read dynamics
  intro density
  refine ⟨Summable.of_finite, ?_⟩
  rw [(dynamics density).2.2]
  have masks := funext fun baseClass => read baseClass density
  rw [masks]
  simp only [tsum_fintype]
  rw [Summable.tsum_finsetSum (fun cls _ =>
    (originalBaseCreatedClass_mask_tsum cls (physicalCreatedClassOperator hd positive two tau cls density output)).1)]
  apply Finset.sum_congr rfl
  intro cls _
  exact (originalBaseCreatedClass_mask_tsum cls _).2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
