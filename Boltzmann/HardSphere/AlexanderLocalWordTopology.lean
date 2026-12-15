module

public import Boltzmann.HardSphere.AlexanderExceptionalSet
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.ContinuousOn

/-!
# Topology of the exact local rational-word exceptional carriers

The branch domains are retained at every intermediate state. Continuity
is used only on each actual open primitive domain; no global continuous
extension or physical realization of an arbitrary rational word is assumed.
The locally compact second-countable source ensures sigma-compactness of
each open subtype, while Hausdorffness of the target makes compact pieces
closed. These hypotheses are needed for the local pullback argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set

/-- The actual local preimage of a sigma-compact set under a continuous
map on an open domain is sigma-compact. Arbitrary continuous preimages
are not asserted to preserve sigma-compactness without these source and
target hypotheses. -/
theorem isSigmaCompact_preimage_inter_of_isOpen
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    {D : Set X} {B : Set Y} {f : X → Y}
    (hD : IsOpen D) (hf : ContinuousOn f D) (hB : IsSigmaCompact B) :
    IsSigmaCompact ((f ⁻¹' B) ∩ D) := by
  letI : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨K, hK, hcover⟩ := hB
  have pieces (n : ℕ) : IsSigmaCompact ((f ⁻¹' K n) ∩ D) := by
    have closed : IsClosed (D.domRestrict f ⁻¹' K n) :=
      (hK n).isClosed.preimage hf.domRestrict
    have compact : IsSigmaCompact (D.domRestrict f ⁻¹' K n) :=
      isSigmaCompact_univ.of_isClosed_subset closed (subset_univ _)
    have imageEq : (Subtype.val : D → X) '' (D.domRestrict f ⁻¹' K n) =
        (f ⁻¹' K n) ∩ D := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.property⟩
      · rintro ⟨hx, hdomain⟩
        exact ⟨⟨x, hdomain⟩, hx, rfl⟩
    rw [← imageEq]
    exact compact.image continuous_subtype_val
  have carrier : (f ⁻¹' B) ∩ D = ⋃ n, (f ⁻¹' K n) ∩ D := by
    rw [← hcover, preimage_iUnion, iUnion_inter]
  rw [carrier]
  exact isSigmaCompact_iUnion _ pieces

/-- Sigma-compactness propagates through the existing literal recursive
word carrier, testing each next primitive at its genuine reached state.
This is a topological branch lemma, not a physical chronology assertion. -/
theorem isSigmaCompact_alexanderRationalWordMap_localPreimage
    {X Branch : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X]
    (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (openDomain : ∀ b q, IsOpen (domain b q))
    (continuousStep : ∀ b q, ContinuousOn (step b q) (domain b q))
    {bad : Set X} (compactBad : IsSigmaCompact bad)
    (w : AlexanderRationalWord Branch) :
    IsSigmaCompact ((alexanderRationalWordMap step w ⁻¹' bad) ∩
      alexanderRationalWordDomain domain step w) := by
  induction w with
  | nil =>
      simpa only [alexanderRationalWordMap, alexanderRationalWordDomain,
        Set.preimage_id, Set.inter_univ] using compactBad
  | cons a w ih =>
      have carrier :
          (alexanderRationalWordMap step (a :: w) ⁻¹' bad) ∩
              alexanderRationalWordDomain domain step (a :: w) =
            (step a.1 a.2 ⁻¹' ((alexanderRationalWordMap step w ⁻¹' bad) ∩
              alexanderRationalWordDomain domain step w)) ∩ domain a.1 a.2 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, alexanderRationalWordMap_cons,
          alexanderRationalWordDomain]
        tauto
      rw [carrier]
      exact isSigmaCompact_preimage_inter_of_isOpen
        (openDomain a.1 a.2) (continuousStep a.1 a.2) ih

/-- The exact countable local-word exceptional set is sigma-compact.
State-dependent domains remain inside every word piece of the union. -/
theorem isSigmaCompact_alexanderLocalExceptionalSet
    {X Branch : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [Countable Branch]
    (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (openDomain : ∀ b q, IsOpen (domain b q))
    (continuousStep : ∀ b q, ContinuousOn (step b q) (domain b q))
    {bad : Set X} (compactBad : IsSigmaCompact bad) :
    IsSigmaCompact (alexanderLocalExceptionalSet domain step bad) := by
  exact isSigmaCompact_iUnion _ (fun w =>
    isSigmaCompact_alexanderRationalWordMap_localPreimage domain step
      openDomain continuousStep compactBad w)

end Boltzmann.HardSphere
