module

public import Boltzmann.HardSphere.Section5ActualPenroseExpansion
public import Boltzmann.HardSphere.Section5ActualEquation56

/-!
# The original Penrose forest expansion in the complete actual class sum

The original countable class carrier supplies one output conull set for
all of its actual finite forest expansions. Substituting in actual (5.6)
gives the complete nested class/forest formula. Both grouped class series
remain summable. This does not reorder the signed terms across classes or
assert absolute summability of an ungrouped class/forest series.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s Lambda Gamma : ℕ}
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (s_le_N : s ≤ N) (two : 2 ≤ Lambda)

/-- The complete ORIGINAL finite Penrose forest sum in one existing
physical class. The root subset [s] is fixed and is not another sum index. -/
def actualPenroseClassOperator (cls : NormalizedPhysicalCClass N ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  let base := cls.out.1.1.toFullOneLayerCMolecule
  ∑ forest ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range (definition510PossibleOverlapSet base)),
    actualPenroseForestOperator base hd positive Lambda Gamma tau s_le_N two forest density output

/-- A common output conull set precedes ALL original classes and ALL
densities in the genuine geometric-to-Penrose operator substitution. -/
theorem ae_actualGeometricEdgeClass_eq_PenroseClass :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (cls : NormalizedPhysicalCClass N ell Lambda Gamma)
        (density : Definition51FullConfiguration d N → ℝ),
        actualGeometricEdgeClassOperator hd positive tau cls density output =
          actualPenroseClassOperator hd positive tau s_le_N two cls density output := by
  letI := normalizedPhysicalCClass_countable N ell Lambda Gamma
  have classes := ae_all_iff.mpr (fun cls : NormalizedPhysicalCClass N ell Lambda Gamma =>
    ae_geometricEdgeOperator_eq_PenroseSum cls.out.1.1.toFullOneLayerCMolecule
      hd positive Lambda Gamma tau s_le_N two)
  filter_upwards [classes] with output allClasses
  intro cls density
  exact (allClasses cls density).2

/-- Actual (5.6) with the ORIGINAL (5.24) expansion in EVERY class term,
retaining the fixed roots, actual component flow, complete forest sign,
selected interactions and all AL(F) factors. ONE output conull set works
for ALL densities. The signed and absolute-density GROUPED class series
are summable; no cross-class rearrangement or integral is assumed. -/
theorem ae_actualTruncatedOperator_eq_PenroseClassSum (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : NormalizedPhysicalCClass N ell Lambda Gamma =>
          actualPenroseClassOperator hd positive tau s_le_N two cls (fun initial => |density initial|) output) ∧
        Summable (fun cls : NormalizedPhysicalCClass N ell Lambda Gamma =>
          actualPenroseClassOperator hd positive tau s_le_N two cls density output) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' cls : NormalizedPhysicalCClass N ell Lambda Gamma,
              actualPenroseClassOperator hd positive tau s_le_N two cls density output := by
  filter_upwards [ae_actualGeometricEdgeClass_eq_PenroseClass (ell := ell) (Gamma := Gamma)
      hd positive tau s_le_N two,
    ae_actualEquation56 (N := N) (Gamma := Gamma) hd positive tau (by omega : 1 ≤ Lambda) ellPositive]
    with output expansions partition
  intro density
  have absolute := funext (fun cls => expansions cls (fun initial => |density initial|))
  have signed := funext (fun cls => expansions cls density)
  obtain ⟨absoluteSum, signedSum, equal⟩ := partition density
  rw [absolute] at absoluteSum
  rw [signed] at signedSum equal
  exact ⟨absoluteSum, signedSum, equal⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
