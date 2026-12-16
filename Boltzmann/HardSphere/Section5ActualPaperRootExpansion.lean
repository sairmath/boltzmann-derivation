module

public import Boltzmann.HardSphere.Section5ActualFlatCreatedExpansion
public import Boltzmann.HardSphere.Section5PhysicalRerootedOperator
public import Boltzmann.HardSphere.Section5OriginalPaperRootClassImage

/-!
# Actual dynamics on the exact fixed-root creation image

The proved inverse rerooting gives coefficient one on the fixed [s] image.
The complete operators agree AE under that rerooting, so the original
truncated dynamics is the sum over this exact image of the existing classes.
The image restriction is retained explicitly, including its original ends.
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

/-- The complete fixed-[s] created operator on the exact original image,
on one output conull set before all densities, with absolute convergence. -/
theorem ae_actualTruncatedOperator_eq_paperRootImageSum (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
            paperRootCreatedClassHasOriginalTrace cls} =>
          |physicalCreatedClassOperator hd positive two tau cls.1 density output|) ∧
        phaseFiberSumReal
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount parameters.Lambda parameters.Gamma)).flowMap tau.1)
          (fun initial => density ((definition51FullConfigurationEquiv d N).symm initial))
          (definition51FullConfigurationEquiv d N output) =
            ∑' cls : {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
                paperRootCreatedClassHasOriginalTrace cls},
              physicalCreatedClassOperator hd positive two tau cls.1 density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  have every := ae_all_iff.mpr fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
    ae_physicalCreatedClassOperator_reroot hd positive two tau cls (Finset.Icc 1 s)
  filter_upwards [every,
    ae_actualTruncatedOperator_eq_flatCreatedSum (ell := ell) (s_le_N := s_le_N) hd positive two tau ellPositive]
    with output rerootRead dynamics
  intro density
  refine ⟨Summable.of_finite, ?_⟩
  rw [(dynamics density).2]
  let original : Set (Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) :=
    {cls | ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls}
  let value := fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
    physicalCreatedClassOperator hd positive two tau cls density output
  calc
    _ = ∑' cls : original, value cls.1 := (tsum_subtype original value).symm
    _ = ∑' cls : original, value (physicalCreatedClassReroot cls.1 (Finset.Icc 1 s)) :=
      tsum_congr fun cls => (rerootRead cls.1 density).symm
    _ = _ := originalCreatedPaperRootEquiv.tsum_eq
      (fun cls => physicalCreatedClassOperator hd positive two tau cls.1 density output)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
