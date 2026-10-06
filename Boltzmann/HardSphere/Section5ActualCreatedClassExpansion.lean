module

public import Boltzmann.HardSphere.Section5OriginalForestClassOperator

/-!
# Actual complete created-class expansion inside the original class sum

Substitute the proved complete forest-to-created-class operator identity
into every original class term. The original countable carrier gives one
output conull set before all densities. The actual dynamics equality and
both grouped summability statements are inherited from the proved original
Penrose expansion. This does not yet flatten or reroot the class indices.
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

/-- The complete original forest and created-class expansion of one
existing normalized C class, with its original physical component flow. -/
def actualCreatedExpansionClassOperator
    (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  let base := definition510Equation525PhysicalUnderlyingBase cls.out.1
  ∑ forest ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N parameters.Lambda two).toPenroseMapSpecification.range
      (definition510PossibleOverlapSet base)),
    ∑' targetClass : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
      originalForestCreatedClassOperator cls.out hd positive two tau forest targetClass density output

/-- ONE output conull set reads every original Penrose class operator as
its complete actual created-class expansion, before arbitrary densities. -/
theorem ae_actualPenroseClass_eq_createdExpansion :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma)
        (density : Definition51FullConfiguration d N → ℝ),
        actualPenroseClassOperator hd positive tau s_le_N two cls density output =
          actualCreatedExpansionClassOperator (s_le_N := s_le_N) hd positive two tau cls density output := by
  letI := normalizedPhysicalCClass_countable N ell parameters.Lambda parameters.Gamma
  have every := ae_all_iff.mpr fun cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
    ae_actualPenroseForestOperator_eq_createdClassSum (s_le_N := s_le_N) cls.out hd positive two tau
  filter_upwards [every] with output every
  intro cls density
  unfold actualPenroseClassOperator actualCreatedExpansionClassOperator
  apply Finset.sum_congr rfl
  intro forest _
  exact (every cls forest density).2

/-- The genuine truncated dynamics has the complete nested original
C-class/forest/created-class expansion on ONE output conull set before ALL
real densities. Both original grouped class series are summable. -/
theorem ae_actualTruncatedOperator_eq_createdExpansion (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
          actualCreatedExpansionClassOperator (s_le_N := s_le_N) hd positive two tau cls (fun initial => |density initial|) output) ∧
        Summable (fun cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma =>
          actualCreatedExpansionClassOperator (s_le_N := s_le_N) hd positive two tau cls density output) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' cls : NormalizedPhysicalCClass N ell parameters.Lambda parameters.Gamma,
              actualCreatedExpansionClassOperator (s_le_N := s_le_N) hd positive two tau cls density output := by
  filter_upwards [ae_actualPenroseClass_eq_createdExpansion (ell := ell) (s_le_N := s_le_N) hd positive two tau,
    ae_actualTruncatedOperator_eq_PenroseClassSum (Gamma := parameters.Gamma) hd positive tau s_le_N two ellPositive]
    with output expansions partition
  intro density
  have absolute := funext fun cls => expansions cls (fun initial => |density initial|)
  have signed := funext fun cls => expansions cls density
  obtain ⟨absoluteSum, signedSum, equal⟩ := partition density
  rw [absolute] at absoluteSum
  rw [signed] at signedSum equal
  exact ⟨absoluteSum, signedSum, equal⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
