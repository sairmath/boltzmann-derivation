module

public import Boltzmann.HardSphere.AlexanderSignedFiberPartition

/-!
# Source-exact comparison of signed fiber operators

Almost-everywhere equality of raw maps alone is insufficient for equality
of all-preimage sums. Both actual maps must send the discarded source to
null images. The equivalence below then retains each source point and its
true target equality. Support restrictions are explicit, not a conflation
of ambient volume with volume on the nonoverlap carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- A function vanishing off the displayed source has exactly its
restricted-source signed fiber sum. Nonzero preimages are kept by the
actual inclusion, without a cardinality or injectivity-of-flow argument. -/
theorem localPhaseFiberSumReal_eq_full_of_supported
    {X Y : Type*} (H : X → Y) (s : Set X) (f : X → ℝ)
    (supported : ∀ x, x ∉ s → f x = 0) (y : Y) :
    localPhaseFiberSumReal H s f y = phaseFiberSumReal H f y := by
  let inclusion : {x : X // x ∈ s ∧ H x = y} → {x : X // H x = y} :=
    fun x => ⟨x.1, x.2.2⟩
  have injective : Function.Injective inclusion := by
    intro x z same
    exact Subtype.ext (congrArg (fun w : {x : X // H x = y} => w.1) same)
  apply injective.tsum_eq (f := fun w : {x : X // H x = y} => f w.1)
  intro x nonzero
  have member : x.1 ∈ s := by
    by_contra outside
    exact nonzero (supported x.1 outside)
  exact ⟨⟨x.1, member, x.2⟩, rfl⟩

/-- Two maps agreeing almost everywhere on a source have the same
restricted signed operator when BOTH exact maps send source-null sets to
null images. The output equality is for full target measure. -/
theorem localPhaseFiberSumReal_ae_eq_of_maps_ae_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F G : X → Y) (s : Set X)
    (same : ∀ᵐ x ∂μ, x ∈ s → F x = G x)
    (nullF : ∀ {bad : Set X}, μ bad = 0 → ν (F '' bad) = 0)
    (nullG : ∀ {bad : Set X}, μ bad = 0 → ν (G '' bad) = 0)
    (f : X → ℝ) :
    localPhaseFiberSumReal F s f =ᵐ[ν] localPhaseFiberSumReal G s f := by
  let bad := {x | x ∈ s ∧ F x ≠ G x}
  have badNull : μ bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [same] with x equality
    exact fun member => member.2 (equality member.1)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nullF badNull),
    measure_eq_zero_iff_ae_notMem.mp (nullG badNull)] with y outsideF outsideG
  have equivalent (x : X) : (x ∈ s ∧ F x = y) ↔ (x ∈ s ∧ G x = y) := by
    constructor
    · rintro ⟨member, value⟩
      have equality : F x = G x := by
        by_contra different
        exact outsideF ⟨x, ⟨member, different⟩, value⟩
      exact ⟨member, equality.symm.trans value⟩
    · rintro ⟨member, value⟩
      have equality : F x = G x := by
        by_contra different
        exact outsideG ⟨x, ⟨member, different⟩, value⟩
      exact ⟨member, equality.trans value⟩
  exact (Equiv.subtypeEquivRight equivalent).tsum_eq (fun x => f x.1)

end Boltzmann.HardSphere
