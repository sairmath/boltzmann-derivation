module

public import Boltzmann.HardSphere.AlexanderCollisionQuotientTopology
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm
public import Boltzmann.HardSphere.AlexanderOriginalZeroChronology
public import Mathlib.Topology.Baire.Lemmas

/-!
# Free saturated witnesses in the full ordinary collision quotient

A strictly separated ordinary configuration has a singleton class under
the actual collision-boundary EqvGen relation: every particle is inactive,
so the proved inactive-label invariant preserves its whole phase point.
This proves exact saturation, not merely injectivity of a selected section.

Ambient subsets of the strict free locus therefore have genuinely open
images in the FULL ordinary quotient whenever they are open. If their
ambient closure contains the nonoverlap carrier, their ordinary lifts are
dense by the actual double-subtype topology, and their quotient images are
dense by the continuous surjective projection. No incoming-slice
homeomorphism or Baire instance on the quotient is assumed.

For a countable family of such sets, singleton fibers justify the exact
image/intersection identity. Open dense members yield a residual image in
the full quotient. The witness may consist of free states, but the target
quotient is unchanged and still contains every ordinary collision stratum,
including matching simultaneous contacts. This module does not identify
the witness with the invariant carrier or establish a collision atlas.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The exact ordinary lift of an ambient phase set, by the actual two
subtype inclusions. No incoming-section choice is involved. -/
def alexanderOrdinaryAmbientLift {d N : ℕ} (ε : ℝ)
    (S : Set (Boltzmann.Configuration d N)) :
    Set (AlexanderOrdinaryConfiguration d N ε) :=
  (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ⁻¹' S

/-- The actual canonical projection image of an ordinary ambient lift.
The free-locus restriction is explicit in the topology theorems below,
not silently built into a replacement quotient carrier. -/
def alexanderFreeQuotientImage {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S : Set (Boltzmann.Configuration d N)) :
    Set (AlexanderCollisionQuotient d N ε hε) :=
  alexanderCollisionQuotientMk hε '' alexanderOrdinaryAmbientLift ε S

/-- A strictly free ordinary representative is the sole element of its
genuine collision-gluing fiber. All labels are preserved individually by
the inactive-label EqvGen invariant; no cardinality argument is used. -/
theorem alexanderOrdinary_eq_of_quotient_eq_of_strictSeparation
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (free : z.1.1 ∈ originalZeroCollisionChronologyDomain d N ε 0)
    (equal : alexanderCollisionQuotientMk hε z = alexanderCollisionQuotientMk hε w) :
    z = w := by
  have related := (alexanderCollisionQuotientMk_eq_iff z w).mp equal
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply alexanderOrdinary_apply_eq_of_eqvGen_of_noActiveContact related i
  intro j active
  exact (ne_of_gt ((mem_originalZeroCollisionChronologyDomain_zero_iff.mp free)
    i j active.1)) active.2

/-- Strict separation makes the ordinary matching and nongrazing
conditions vacuous, so lifting and then forgetting the ordinary subtype
recovers exactly the ambient set, rather than just a subset of it. -/
theorem image_alexanderOrdinaryAmbientLift_of_subset_strictSeparation
    {d N : ℕ} {ε : ℝ} {S : Set (Boltzmann.Configuration d N)}
    (free : S ⊆ originalZeroCollisionChronologyDomain d N ε 0) :
    (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ''
      alexanderOrdinaryAmbientLift ε S = S := by
  apply Subset.antisymm
  · rintro Z ⟨z, member, rfl⟩
    exact member
  · intro Z member
    have strict := mem_originalZeroCollisionChronologyDomain_zero_iff.mp (free member)
    have noContact (i j : Fin N) : ¬ ActiveContact ε Z i j := by
      intro active
      exact (ne_of_gt (strict i j active.1)) active.2
    have ordinary : AlexanderOrdinaryCollisionState ε Z := by
      apply alexanderOrdinaryCollisionState_iff.mpr
      constructor
      · intro i j k active _other
        exact False.elim (noContact i j active)
      · intro i j active
        exact False.elim (noContact i j active)
    let z : AlexanderOrdinaryConfiguration d N ε :=
      ⟨⟨Z, fun i j distinct => (strict i j distinct).le⟩, ordinary⟩
    exact ⟨z, member, rfl⟩

/-- Exact saturation under the full actual quotient relation. Every
representative of a class meeting this free lift is that same free state. -/
theorem preimage_alexanderFreeQuotientImage_of_subset_strictSeparation
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {S : Set (Boltzmann.Configuration d N)}
    (free : S ⊆ originalZeroCollisionChronologyDomain d N ε 0) :
    alexanderCollisionQuotientMk hε ⁻¹' alexanderFreeQuotientImage hε S =
      alexanderOrdinaryAmbientLift ε S := by
  ext z
  constructor
  · rintro ⟨w, member, equal⟩
    have same : w = z :=
      alexanderOrdinary_eq_of_quotient_eq_of_strictSeparation hε (free member) equal
    simpa only [same] using member
  · intro member
    exact ⟨z, member, rfl⟩

/-- Openness is proved in the full existing quotient topology, using the
entire actual preimage and the proved saturation identity. -/
theorem isOpen_alexanderFreeQuotientImage
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {S : Set (Boltzmann.Configuration d N)}
    (free : S ⊆ originalZeroCollisionChronologyDomain d N ε 0)
    (openS : IsOpen S) : IsOpen (alexanderFreeQuotientImage hε S) := by
  rw [isOpen_alexanderCollisionQuotient_iff hε,
    preimage_alexanderFreeQuotientImage_of_subset_strictSeparation hε free]
  exact openS.preimage (continuous_subtype_val.comp continuous_subtype_val)

/-- Ambient relative density in nonoverlap gives density of the exact
ordinary lift, because the actual double inclusion is inducing and its
image of this lift is exactly S. No openness of S is needed here. -/
theorem dense_alexanderOrdinaryAmbientLift
    {d N : ℕ} {ε : ℝ} {S : Set (Boltzmann.Configuration d N)}
    (free : S ⊆ originalZeroCollisionChronologyDomain d N ε 0)
    (denseS : Boltzmann.nonoverlapSet d N ε ⊆ closure S) :
    Dense (alexanderOrdinaryAmbientLift ε S) := by
  have inducing : Topology.IsInducing
      (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [inducing.dense_iff,
    image_alexanderOrdinaryAmbientLift_of_subset_strictSeparation free]
  intro z
  exact denseS z.1.property

/-- Density is in the full ordinary quotient, obtained from the actual
continuous surjective projection rather than an assumed free-section
homeomorphism. Ordinary collision classes remain in the target. -/
theorem dense_alexanderFreeQuotientImage
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {S : Set (Boltzmann.Configuration d N)}
    (free : S ⊆ originalZeroCollisionChronologyDomain d N ε 0)
    (denseS : Boltzmann.nonoverlapSet d N ε ⊆ closure S) :
    Dense (alexanderFreeQuotientImage hε S) :=
  (isQuotientMap_alexanderCollisionQuotientMk hε).surjective.denseRange.dense_image
    (continuous_alexanderCollisionQuotientMk hε)
    (dense_alexanderOrdinaryAmbientLift free denseS)

/-- Countable intersection commutes with the actual quotient image for
free lifts. A representative from index zero has a singleton fiber and
is therefore the same actual representative at every other index. -/
theorem alexanderFreeQuotientImage_iInter
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S : ℕ → Set (Boltzmann.Configuration d N))
    (free : ∀ n, S n ⊆ originalZeroCollisionChronologyDomain d N ε 0) :
    alexanderFreeQuotientImage hε (⋂ n, S n) =
      ⋂ n, alexanderFreeQuotientImage hε (S n) := by
  ext q
  constructor
  · rintro ⟨z, member, equal⟩
    apply Set.mem_iInter.mpr
    intro n
    exact ⟨z, Set.mem_iInter.mp member n, equal⟩
  · intro member
    obtain ⟨z, initial, equal⟩ := Set.mem_iInter.mp member 0
    refine ⟨z, ?_, equal⟩
    change z.1.1 ∈ ⋂ n, S n
    apply Set.mem_iInter.mpr
    intro n
    obtain ⟨w, atN, equalN⟩ := Set.mem_iInter.mp member n
    have same : z = w := alexanderOrdinary_eq_of_quotient_eq_of_strictSeparation
      hε (free 0 initial) (equal.trans equalN.symm)
    change z.1.1 ∈ S n
    rw [same]
    exact atN

/-- A countable intersection of free ambient open relatively dense sets
has a residual image in the FULL existing quotient. This uses open dense
image sets and the residual filter's countable-intersection property;
no Baire instance or incoming-slice homeomorphism is assumed for Q. -/
theorem alexanderFreeQuotientImage_iInter_mem_residual
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (S : ℕ → Set (Boltzmann.Configuration d N))
    (free : ∀ n, S n ⊆ originalZeroCollisionChronologyDomain d N ε 0)
    (openS : ∀ n, IsOpen (S n))
    (denseS : ∀ n, Boltzmann.nonoverlapSet d N ε ⊆ closure (S n)) :
    alexanderFreeQuotientImage hε (⋂ n, S n) ∈
      residual (AlexanderCollisionQuotient d N ε hε) := by
  rw [alexanderFreeQuotientImage_iInter hε S free]
  apply countable_iInter_mem.mpr
  intro n
  exact residual_of_dense_open
    (isOpen_alexanderFreeQuotientImage hε (free n) (openS n))
    (dense_alexanderFreeQuotientImage hε (free n) (denseS n))

end Boltzmann.HardSphere
