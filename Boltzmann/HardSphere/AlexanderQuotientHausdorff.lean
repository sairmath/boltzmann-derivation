module

public import Boltzmann.HardSphere.AlexanderQuotientCountability
public import Boltzmann.HardSphere.AlexanderOrdinaryBoundedGluing
public import Mathlib.Topology.Separation.Regular

/-!
# Hausdorff separation of the actual ordinary collision quotient

The actual ordinary representative space is a metric subtype and hence
normal. Its genuine quotient is T1 by the constructed matching charts.
The separately proved finite genuine-reflection normalization makes the
actual projection a closed map. Separating two entire closed fibers in
the representative space and taking complements of projected closed
complements gives disjoint open neighborhoods in the full quotient.

No Hausdorff, closed-projection, compact-fiber, open-projection or incoming
homeomorphism premise is supplied by the caller. The existing coinduced
topology and genuine elastic equivalence relation are unchanged. All
ordinary disjoint simultaneous contact states remain in the carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology

private theorem t2Space_of_normal_closed_surjection
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [T1Space Y]
    (f : X → Y) (continuous : Continuous f)
    (closed : IsClosedMap f) (surjective : Function.Surjective f) :
    T2Space Y := by
  refine ⟨?_⟩
  intro x y distinct
  have firstClosed : IsClosed (f ⁻¹' ({x} : Set Y)) :=
    isClosed_singleton.preimage continuous
  have secondClosed : IsClosed (f ⁻¹' ({y} : Set Y)) :=
    isClosed_singleton.preimage continuous
  have fibersDisjoint : Disjoint (f ⁻¹' ({x} : Set Y)) (f ⁻¹' ({y} : Set Y)) := by
    apply Set.disjoint_left.mpr
    intro z first second
    change f z = x at first
    change f z = y at second
    exact distinct (first.symm.trans second)
  obtain ⟨U, V, openU, openV, containsFirst, containsSecond, disjointUV⟩ :=
    normal_separation firstClosed secondClosed fibersDisjoint
  refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ,
    (closed _ openU.isClosed_compl).isOpen_compl,
    (closed _ openV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z, outside, atFirst⟩
    exact outside (containsFirst atFirst)
  · rintro ⟨z, outside, atSecond⟩
    exact outside (containsSecond atSecond)
  · apply Set.disjoint_left.mpr
    intro w first second
    obtain ⟨z, rfl⟩ := surjective w
    have inU : z ∈ U := by
      by_contra outside
      exact first ⟨z, outside, rfl⟩
    have inV : z ∈ V := by
      by_contra outside
      exact second ⟨z, outside, rfl⟩
    exact Set.disjoint_left.mp disjointUV inU inV

/-- The full existing ordinary collision quotient is Hausdorff. Every
input to the separation argument is derived: source normality from its
Euclidean subtype, target T1 from genuine matching charts, and the actual
projection's closedness from at most `2 * N` genuine reflection steps. -/
theorem t2Space_alexanderCollisionQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    T2Space (AlexanderCollisionQuotient d N ε hε) := by
  letI : T1Space (AlexanderCollisionQuotient d N ε hε) :=
    t1Space_alexanderCollisionQuotient hε
  exact t2Space_of_normal_closed_surjection (alexanderCollisionQuotientMk hε)
    (continuous_alexanderCollisionQuotientMk hε)
    (isClosedMap_alexanderCollisionQuotientMk hε)
    (isQuotientMap_alexanderCollisionQuotientMk hε).surjective

end Boltzmann.HardSphere
