module

public import Boltzmann.HardSphere.AlexanderFiniteWindowGlobalOriginal
public import Boltzmann.HardSphere.AlexanderQuotientMeasure
public import Mathlib.Topology.GDelta.Basic

/-!
# The exact invariant quotient carrier is the full window intersection

A literal global original supplies an actual original future and genuine
preimages at every positive integer time. Thus its states belong to the
unchanged past-complete carrier. Conversely, membership in every literal
finite quotient window constructs a genuine global original by the
separate local-law gluing theorem. Incoming phase equality identifies
its initial quotient class with the same invariant image.

Consequently the actual invariant quotient carrier, not a sufficient
free subset, is exactly a countable intersection of the proved open
finite-window domains. Its G-delta and Borel properties are now derived;
they were not inferred earlier from mere residuality or conullness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Every actual real-time original state has an original future and
actual integer-time preimages, including incoming collisions at each cut.
This derives membership in the existing carrier from the literal path. -/
theorem RealTimeOriginalHardSphereTrajectory.mem_alexanderOriginalInvariantCarrier
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε) (s : ℝ) :
    Γ s ∈ alexanderOriginalInvariantCarrier d N ε := by
  refine ⟨⟨realTimeTrajectoryRestrictFrom Γ s, original.restrictFrom s⟩, ?_⟩
  intro n
  refine ⟨Γ (s - (n : ℝ)),
    ⟨realTimeTrajectoryRestrictFrom Γ (s - (n : ℝ)), original.restrictFrom (s - (n : ℝ))⟩, ?_⟩
  have actual := (original.restrictFrom (s - (n : ℝ))).eq_alexanderOriginalTrajectory hε
  change alexanderOriginalTrajectory ε (Γ (s - (n : ℝ))) (n : ℝ≥0) = Γ s
  rw [← actual]
  change Γ ((s - (n : ℝ)) + ((n : ℝ≥0) : ℝ)) = Γ s
  simp only [NNReal.coe_natCast, sub_add_cancel]

/-- The same invariant quotient image is EXACTLY the intersection of
all literal integer window domains. The reverse inclusion constructs a
global original and genuine pasts, not a replacement completeness premise. -/
theorem alexanderOriginalInvariantQuotientCarrier_eq_iInter_ordinaryFiniteWindowDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderOriginalInvariantQuotientCarrier d N hε =
      ⋂ n : ℕ, alexanderOrdinaryFiniteWindowDomain d N hε (n : ℝ≥0) := by
  ext q
  constructor
  · intro member
    exact mem_iInter.mpr fun n =>
      alexanderOriginalInvariantQuotientCarrier_subset_ordinaryFiniteWindowDomain hε
        (n : ℝ≥0) member
  · intro windows
    obtain ⟨Γ, original, z, initial, represents⟩ :=
      exists_realTimeOriginal_of_mem_all_ordinaryFiniteWindows hε q (mem_iInter.mp windows)
    let Z : alexanderOriginalInvariantCarrier d N ε :=
      ⟨Γ 0, original.mem_alexanderOriginalInvariantCarrier hε 0⟩
    refine ⟨Z, ?_⟩
    have same : (alexanderInvariantCoreIncomingConfiguration hε Z).1 = z := by
      apply Subtype.ext
      apply Subtype.ext
      exact initial
    change alexanderCollisionQuotientMk hε (alexanderInvariantCoreIncomingConfiguration hε Z).1 = q
    rw [same]
    exact represents

/-- The full unchanged invariant quotient carrier is genuinely G-delta
by its exact open-window presentation, not just a set containing a
residual or conull witness. -/
theorem isGDelta_alexanderOriginalInvariantQuotientCarrier
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsGδ (alexanderOriginalInvariantQuotientCarrier d N hε) := by
  rw [alexanderOriginalInvariantQuotientCarrier_eq_iInter_ordinaryFiniteWindowDomain]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_alexanderOrdinaryFiniteWindowDomain hε (n : ℝ≥0)

/-- Actual G-delta regularity proves Borel measurability of the same
invariant carrier for the canonical quotient sigma-algebra. No measurable
incoming representative section is introduced. -/
theorem measurableSet_alexanderOriginalInvariantQuotientCarrier
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (alexanderOriginalInvariantQuotientCarrier d N hε) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε hε) := borelSpace_alexanderCollisionQuotient hε
  exact (isGDelta_alexanderOriginalInvariantQuotientCarrier hε).measurableSet

end Boltzmann.HardSphere
