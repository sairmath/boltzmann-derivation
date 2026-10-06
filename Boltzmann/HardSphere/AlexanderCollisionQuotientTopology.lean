module

public import Boltzmann.HardSphere.CollisionQuotient
public import Mathlib.Topology.Constructions

/-!
# The actual topology of Alexander's ordinary collision quotient

The carrier is the existing ordinary nonoverlap locus: disjoint simultaneous
contacts are retained, while grazing and shared-particle multiple contacts
are removed. Its inherited Euclidean subtype topology is pushed forward by
the genuine elastic-gluing quotient projection. No indiscrete topology,
new equivalence relation, smooth atlas or residual-set assertion is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

/-- The quotient topology induced from the actual ordinary nonoverlap
subtype. This is the canonical topology of its existing gluing quotient. -/
instance instTopologicalSpaceAlexanderCollisionQuotient
    (d N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    TopologicalSpace (AlexanderCollisionQuotient d N ε hε) :=
  TopologicalSpace.coinduced (alexanderCollisionQuotientMk hε) inferInstance

/-- The actual elastic-gluing projection is a quotient map, not merely a
continuous map into a separately chosen topology. -/
theorem isQuotientMap_alexanderCollisionQuotientMk
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Topology.IsQuotientMap (alexanderCollisionQuotientMk (d := d) (N := N) hε) := by
  exact isQuotientMap_quotient_mk'

/-- Canonical projection is continuous for the genuine quotient topology. -/
theorem continuous_alexanderCollisionQuotientMk
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (alexanderCollisionQuotientMk (d := d) (N := N) hε) :=
  (isQuotientMap_alexanderCollisionQuotientMk hε).continuous

/-- Openness in the quotient means exactly openness of the full preimage
in the actual ordinary carrier, including its ordinary collision strata. -/
theorem isOpen_alexanderCollisionQuotient_iff
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (U : Set (AlexanderCollisionQuotient d N ε hε)) :
    IsOpen U ↔ IsOpen (alexanderCollisionQuotientMk hε ⁻¹' U) :=
  (isQuotientMap_alexanderCollisionQuotientMk hε).isCoinducing.isOpen_preimage.symm

/-- A map out of the quotient is continuous precisely when its pullback
to the ordinary representative space is continuous. -/
theorem continuous_from_alexanderCollisionQuotient_iff
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Y : Type*} [TopologicalSpace Y]
    (f : AlexanderCollisionQuotient d N ε hε → Y) :
    Continuous f ↔ Continuous (f ∘ alexanderCollisionQuotientMk hε) :=
  (isQuotientMap_alexanderCollisionQuotientMk hε).continuous_iff

/-- The canonical projection packaged as an actual continuous map. -/
def alexanderCollisionQuotientProjection
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContinuousMap (AlexanderOrdinaryConfiguration d N ε)
      (AlexanderCollisionQuotient d N ε hε) :=
  ⟨alexanderCollisionQuotientMk hε, continuous_alexanderCollisionQuotientMk hε⟩

/-- The continuous projection has exactly the pre-existing quotient value. -/
theorem alexanderCollisionQuotientProjection_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    alexanderCollisionQuotientProjection hε z = alexanderCollisionQuotientMk hε z := rfl

/-- Real contact reflection is still the actual incoming/outgoing gluing
under the continuous projection, with the ordered normal kept explicit. -/
theorem alexanderCollisionQuotientProjection_collisionUpdate
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (distinct : i ≠ j)
    (contact : ContactAtNormal ε
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) i))
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) j)) ω) :
    alexanderCollisionQuotientProjection hε
      (alexanderOrdinaryCollisionUpdate hε z i j ω distinct contact) =
        alexanderCollisionQuotientProjection hε z :=
  alexanderCollisionQuotientMk_collisionUpdate hε z i j ω distinct contact

end Boltzmann.HardSphere
