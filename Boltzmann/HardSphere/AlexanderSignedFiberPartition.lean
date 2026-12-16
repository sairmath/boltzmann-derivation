module

public import Boltzmann.HardSphere.AlexanderSignedLocalChangeOfVariables

/-!
# Exact signed fiber decomposition over a disjoint source partition

The equivalence remembers the actual source point and its unique partition
index. Finite actual fibers justify the signed sigma sum. No preimages or
multiplicities are discarded, and no equality is inferred from counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- A disjoint source family supplies an actual equivalence between
partitioned local preimages and the preimages in its union. -/
def localPhaseFiberUnionEquiv {X Y I : Type*} (H : X → Y) (s : I → Set X)
    (disjoint : Pairwise (fun i j => Disjoint (s i) (s j))) (y : Y) :
    (Σ i : I, {x : X // x ∈ s i ∧ H x = y}) ≃
      {x : X // x ∈ ⋃ i, s i ∧ H x = y} := by
  apply Equiv.ofBijective
    (fun p => ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2.1⟩, p.2.2.2⟩)
  constructor
  · rintro ⟨i, x⟩ ⟨j, z⟩ same
    have value : x.1 = z.1 := congrArg Subtype.val same
    have indices : i = j := by
      by_contra different
      exact Set.disjoint_left.mp (disjoint different) x.2.1 (value.symm ▸ z.2.1)
    subst j
    have identical : x = z := Subtype.ext value
    subst z
    rfl
  · rintro ⟨x, member, value⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp member
    exact ⟨⟨i, ⟨x, hi, value⟩⟩, rfl⟩

/-- The true signed fiber sum over a disjoint union is the signed sum
of its actual local fiber sums. Finite fibers supply summability. -/
theorem localPhaseFiberSumReal_iUnion {X Y I : Type*}
    (H : X → Y) (finite : ∀ y, {x | H x = y}.Finite)
    (s : I → Set X) (disjoint : Pairwise (fun i j => Disjoint (s i) (s j)))
    (f : X → ℝ) (y : Y) :
    localPhaseFiberSumReal H (⋃ i, s i) f y = ∑' i, localPhaseFiberSumReal H (s i) f y := by
  have finiteUnion : {x : X | x ∈ ⋃ i, s i ∧ H x = y}.Finite :=
    (finite y).subset (fun _ member => member.2)
  letI : Finite {x : X // x ∈ ⋃ i, s i ∧ H x = y} := finiteUnion.to_subtype
  let equivalence := localPhaseFiberUnionEquiv H s disjoint y
  letI : Finite (Σ i : I, {x : X // x ∈ s i ∧ H x = y}) :=
    Finite.of_injective equivalence equivalence.injective
  have summable : Summable (fun p : (Σ i : I, {x : X // x ∈ s i ∧ H x = y}) => f p.2.1) :=
    Summable.of_finite
  unfold localPhaseFiberSumReal
  calc
    (∑' x : {x : X // x ∈ ⋃ i, s i ∧ H x = y}, f x.1) =
        ∑' p : (Σ i : I, {x : X // x ∈ s i ∧ H x = y}), f p.2.1 :=
      (equivalence.tsum_eq (fun x => f x.1)).symm
    _ = _ := summable.tsum_sigma

/-- Outside the image of the omitted source, the restricted fiber is
exactly the full physical fiber; no raw-map AE equality is used. -/
theorem localPhaseFiberSumReal_eq_full_of_notMem_image_compl
    {X Y : Type*} (H : X → Y) (s : Set X) (f : X → ℝ) {y : Y}
    (outside : y ∉ H '' sᶜ) :
    localPhaseFiberSumReal H s f y = phaseFiberSumReal H f y := by
  let equivalence : {x : X // x ∈ s ∧ H x = y} ≃ {x : X // H x = y} :=
    Equiv.subtypeEquivRight (fun x => ⟨And.right, fun value => ⟨by
      by_contra missing
      exact outside ⟨x, missing, value⟩, value⟩⟩)
  exact equivalence.tsum_eq (fun x => f x.1)

end Boltzmann.HardSphere
