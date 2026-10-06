module

public import Boltzmann.HardSphere.AlexanderMatchingBackwardAnchorLeftInverse
public import Boltzmann.HardSphere.AlexanderMatchingBackwardAnchorRightInverse
public import Boltzmann.HardSphere.AlexanderMatchingBackwardAnchorGluing
public import Boltzmann.HardSphere.AlexanderMatchingFixedTimeInjectivity
public import Boltzmann.HardSphere.AlexanderMatchingQuotientContinuity

/-!
# Fixed-center matching evaluation is an actual open embedding

The map starts from the literal open matching chronology domain of horizon
`2 * δ` and evaluates the actual collision-glued candidate at the fixed
center time `δ`.  It does not use the product of configurations and time as
an injective chart.

For an open set of anchors, take the ordinary backward-anchor test carrier
intersected with the inverse image of those actual ambient anchors.  The
proved backward-anchor continuity makes this representative carrier open.
Genuine collision-gluing invariance makes it saturated.  Actual left and
right reconstruction identify its quotient image with the desired image
of fixed-center evaluation.  The existing coinduced topology on the full
ordinary collision quotient then makes that image open.

No inverse, saturation, open-image, global existence, incoming-section
homeomorphism, target separation or manifold hypothesis is supplied.  This
is a topological open embedding, not a smooth atlas or a full flow theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology

/-- The actual matching candidate evaluated in the full ordinary collision
quotient at the fixed center of its physical horizon. Only its initial
configuration varies; the observation time is fixed. -/
def matchingCenteredQuotientEvaluation
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m) :
    matchingChronologyDomain (d := d) ε (2 * δ) M →
      AlexanderCollisionQuotient d N ε hε :=
  fun W => matchingCollisionQuotientAt hε M W ⟨δ, hδ.le, by linarith⟩

/-- Joint matching quotient continuity restricts to the genuine fixed
center map, with the same closed physical horizon and quotient topology. -/
theorem continuous_matchingCenteredQuotientEvaluation
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m) :
    Continuous (matchingCenteredQuotientEvaluation (d := d) hε hδ M) := by
  let center : Icc (0 : ℝ) (2 * δ) := ⟨δ, hδ.le, by linarith⟩
  have insertion : Continuous (fun W : matchingChronologyDomain (d := d) ε (2 * δ) M =>
      ((W, center) : MatchingChronologyWindow ε (2 * δ) M)) :=
    continuous_id.prodMk continuous_const
  exact (continuous_matchingCollisionQuotientAt hε M).comp insertion

private def matchingAnchorOpenLift
    {d N m : ℕ} (ε δ : ℝ) (M : CollisionLabelMatching N m)
    (V : Set (matchingChronologyDomain (d := d) ε (2 * δ) M)) :
    Set (AlexanderOrdinaryConfiguration d N ε) :=
  matchingBackwardAnchorTestDomain ε δ M ∩
    matchingBackwardAnchor ε δ M ⁻¹'
      ((Subtype.val : matchingChronologyDomain ε (2 * δ) M → Boltzmann.Configuration d N) '' V)

private theorem matchingAnchorOpenLift_saturated
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (V : Set (matchingChronologyDomain (d := d) ε (2 * δ) M)) :
    alexanderCollisionQuotientMk hε ⁻¹'
        (alexanderCollisionQuotientMk hε '' matchingAnchorOpenLift ε δ M V) =
      matchingAnchorOpenLift ε δ M V := by
  ext z
  constructor
  · rintro ⟨w, member, sameQuotient⟩
    have related := (alexanderCollisionQuotientMk_eq_iff w z).mp sameQuotient
    have invariants := matchingBackwardAnchor_invariants_of_eqvGen hε hδ M related
    refine ⟨invariants.1.mp member.1, ?_⟩
    change matchingBackwardAnchor ε δ M z ∈
      (Subtype.val : matchingChronologyDomain ε (2 * δ) M → Boltzmann.Configuration d N) '' V
    rw [invariants.2 member.1]
    exact member.2
  · intro member
    exact ⟨z, member, rfl⟩

private theorem matchingCenteredQuotientEvaluation_image_eq
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (V : Set (matchingChronologyDomain (d := d) ε (2 * δ) M)) :
    matchingCenteredQuotientEvaluation hε hδ M '' V =
      alexanderCollisionQuotientMk hε '' matchingAnchorOpenLift ε δ M V := by
  ext q
  constructor
  · rintro ⟨W, member, rfl⟩
    let z := matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩
    refine ⟨z, ⟨?_, ?_⟩, rfl⟩
    · exact matchingOrdinaryConfigurationAt_center_mem_backwardAnchorTestDomain hε hδ M W
    · change matchingBackwardAnchor ε δ M z ∈
        (Subtype.val : matchingChronologyDomain ε (2 * δ) M → Boltzmann.Configuration d N) '' V
      exact ⟨W, member, (matchingBackwardAnchor_matchingOrdinaryConfigurationAt_center
        hε hδ M W).symm⟩
  · rintro ⟨z, member, rfl⟩
    obtain ⟨W, inV, sameAnchor⟩ := member.2
    refine ⟨W, inV, ?_⟩
    have anchorMember : matchingBackwardAnchor ε δ M z ∈
        matchingChronologyDomain ε (2 * δ) M := sameAnchor ▸ W.property
    have sameSubtype : (⟨matchingBackwardAnchor ε δ M z, anchorMember⟩ :
        matchingChronologyDomain ε (2 * δ) M) = W :=
      Subtype.ext sameAnchor.symm
    have reconstruction := matchingCollisionQuotientAt_backwardAnchor_center hε hδ M z
      member.1 anchorMember
    rw [sameSubtype] at reconstruction
    exact reconstruction

/-- Every relatively open set of actual matching anchors has open image
in the full existing ordinary collision quotient. Its full preimage is
the genuinely saturated open representative carrier supplied by the
actual backward anchor, not an assumed quotient-open set. -/
theorem isOpenMap_matchingCenteredQuotientEvaluation
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m) :
    IsOpenMap (matchingCenteredQuotientEvaluation (d := d) hε hδ M) := by
  intro V openV
  have ambientOpen : IsOpen
      ((Subtype.val : matchingChronologyDomain (d := d) ε (2 * δ) M →
        Boltzmann.Configuration d N) '' V) :=
    (isOpen_matchingChronologyDomain ε (2 * δ) M).isOpenMap_subtype_val V openV
  have liftOpen : IsOpen (matchingAnchorOpenLift ε δ M V) :=
    (continuousOn_matchingBackwardAnchor ε δ M).isOpen_inter_preimage
      (isOpen_matchingBackwardAnchorTestDomain ε δ M) ambientOpen
  rw [matchingCenteredQuotientEvaluation_image_eq hε hδ M V]
  apply (isOpen_alexanderCollisionQuotient_iff hε _).mpr
  rw [matchingAnchorOpenLift_saturated hε hδ M V]
  exact liftOpen

/-- Fixed-center evaluation is an actual open embedding of its exact
Euclidean matching chronology domain into the full ordinary collision
quotient. Injectivity is the already proved incoming-normal-form and
literal local backward-uniqueness theorem; no product-time injectivity or
incoming representative homeomorphism is substituted. -/
theorem isOpenEmbedding_matchingCenteredQuotientEvaluation
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m) :
    IsOpenEmbedding (matchingCenteredQuotientEvaluation (d := d) hε hδ M) := by
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_matchingCenteredQuotientEvaluation hε hδ M)
    (injective_matchingCollisionQuotientAt_fixedTime hε M ⟨δ, hδ.le, by linarith⟩)
    (isOpenMap_matchingCenteredQuotientEvaluation hε hδ M)

end Boltzmann.HardSphere
