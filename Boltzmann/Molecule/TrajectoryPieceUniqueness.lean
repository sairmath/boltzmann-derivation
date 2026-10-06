module

public import Boltzmann.Molecule.TopologicalReduction

/-!
# Uniqueness of maximal linear pieces at shared times

Two maximal linear pieces of the same particle that share a time are
equal.  A free-flight piece carries its constant velocity as the literal
value of the trajectory's velocity field on the piece, so two pieces
sharing a time share their velocity and hence their affine law; their
union is then a free-flight piece extending both, and maximality
identifies all three.  This is the pointwise kernel of Remark 3.9's
uniqueness of C-molecule topological reductions.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Two linear pieces with the same particle and the same time carrier are
equal: the remaining fields are propositions. -/
theorem TrajectoryLinearPiece.ext {d N : ℕ} {gamma : RawTrajectory d N}
    {horizon : ℝ≥0} {first second : TrajectoryLinearPiece gamma horizon}
    (hparticle : first.particle = second.particle)
    (htimes : first.times = second.times) : first = second := by
  obtain ⟨particleF, timesF, _, _, _, _⟩ := first
  obtain ⟨particleS, timesS, _, _, _, _⟩ := second
  dsimp only at hparticle htimes
  subst hparticle
  subst htimes
  rfl

/-- The union of two same-particle free-flight pieces sharing a time is
free flight: the shared time pins the velocity and hence the affine law. -/
theorem particleFreeFlightOn_union {d N : ℕ} {gamma : RawTrajectory d N}
    {particle : Fin N} {firstTimes secondTimes : Set ℝ≥0} {t : ℝ≥0}
    (hfirst : ParticleFreeFlightOn gamma particle firstTimes)
    (hsecond : ParticleFreeFlightOn gamma particle secondTimes)
    (ht1 : t ∈ firstTimes) (ht2 : t ∈ secondTimes) :
    ParticleFreeFlightOn gamma particle (firstTimes ∪ secondTimes) := by
  obtain ⟨x₁, v₁, hpos₁, hvel₁⟩ := hfirst
  obtain ⟨x₂, v₂, hpos₂, hvel₂⟩ := hsecond
  have hv : v₁ = v₂ := (hvel₁ ht1).symm.trans (hvel₂ ht2)
  have hx : x₁ = x₂ := by
    have hshared := (hpos₁ ht1).symm.trans (hpos₂ ht2)
    dsimp only at hshared
    rw [← hv] at hshared
    exact add_right_cancel hshared
  refine ⟨x₁, v₁, ?_, ?_⟩
  · intro time htime
    rcases htime with hmem | hmem
    · exact hpos₁ hmem
    · rw [hx, hv]
      exact hpos₂ hmem
  · intro time htime
    rcases htime with hmem | hmem
    · exact hvel₁ hmem
    · rw [hv]
      exact hvel₂ hmem

/-- The union of two order-connected time sets sharing a point is
order connected. -/
theorem ordConnected_union_of_mem {firstTimes secondTimes : Set ℝ≥0}
    {t : ℝ≥0}
    (hfirst : firstTimes.OrdConnected) (hsecond : secondTimes.OrdConnected)
    (ht1 : t ∈ firstTimes) (ht2 : t ∈ secondTimes) :
    (firstTimes ∪ secondTimes).OrdConnected := by
  constructor
  rintro x (hx | hx) y (hy | hy) z hz
  · exact Or.inl (hfirst.out hx hy hz)
  · rcases le_total z.1 t with hzt | htz
    · exact Or.inl (hfirst.out hx ht1 ⟨hz.1, hzt⟩)
    · exact Or.inr (hsecond.out ht2 hy ⟨htz, hz.2⟩)
  · rcases le_total z.1 t with hzt | htz
    · exact Or.inr (hsecond.out hx ht2 ⟨hz.1, hzt⟩)
    · exact Or.inl (hfirst.out ht1 hy ⟨htz, hz.2⟩)
  · exact Or.inr (hsecond.out hx hy hz)

/-- Two maximal linear pieces of the same particle sharing a time are
equal: the pointwise kernel of Remark 3.9's uniqueness. -/
theorem maximalTrajectoryLinearPiece_eq_of_mem {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle)
    {t : ℝ≥0} (ht1 : t ∈ first.1.times) (ht2 : t ∈ second.1.times) :
    first = second := by
  have hsecondFlight : ParticleFreeFlightOn gamma first.1.particle
      second.1.times := by
    rw [hparticle]
    exact second.1.freeFlight
  have hunionFlight : ParticleFreeFlightOn gamma first.1.particle
      (first.1.times ∪ second.1.times) :=
    particleFreeFlightOn_union first.1.freeFlight hsecondFlight ht1 ht2
  let union : TrajectoryLinearPiece gamma horizon :=
    { particle := first.1.particle
      times := first.1.times ∪ second.1.times
      nonempty := first.1.nonempty.mono Set.subset_union_left
      ordConnected := ordConnected_union_of_mem
        first.1.ordConnected second.1.ordConnected ht1 ht2
      closureMeetsHorizon := first.1.closureMeetsHorizon.mono
        (Set.inter_subset_inter_left _
          (closure_mono Set.subset_union_left))
      freeFlight := hunionFlight }
  have hfirstSub : union.times ⊆ first.1.times :=
    ((first.1.isMaximal_iff).mp first.2) union ⟨rfl, Set.subset_union_left⟩
  have hsecondSub : union.times ⊆ second.1.times :=
    ((second.1.isMaximal_iff).mp second.2) union
      ⟨hparticle.symm, Set.subset_union_right⟩
  apply Subtype.ext
  apply TrajectoryLinearPiece.ext hparticle
  exact Set.Subset.antisymm
    (Set.subset_union_left.trans hsecondSub)
    (Set.subset_union_right.trans hfirstSub)

/-- Distinct maximal pieces of one particle have disjoint time carriers. -/
theorem maximalTrajectoryLinearPiece_times_disjoint_of_ne {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle)
    (hne : first ≠ second) :
    Disjoint first.1.times second.1.times := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  exact hne
    (maximalTrajectoryLinearPiece_eq_of_mem first second hparticle ht1 ht2)

/-- Two disjoint order-connected time sets are totally separated: one lies
entirely below the other. -/
theorem ordConnected_disjoint_separated {A B : Set ℝ≥0}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hdisjoint : Disjoint A B) :
    (∀ a ∈ A, ∀ b ∈ B, a < b) ∨ (∀ a ∈ A, ∀ b ∈ B, b < a) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨a₁, ha₁, b₁, hb₁, hab₁⟩, a₂, ha₂, b₂, hb₂, hab₂⟩ := hboth
  rcases le_total a₂ b₁ with h | h
  · exact Set.disjoint_left.mp hdisjoint
      (hA.out ha₂ ha₁ ⟨h, hab₁⟩) hb₁
  · exact Set.disjoint_left.mp hdisjoint ha₂
      (hB.out hb₁ hb₂ ⟨h, hab₂⟩)

/-- Distinct maximal pieces of one particle are totally time-separated:
the time order on same-particle pieces is linear. -/
theorem maximalTrajectoryLinearPiece_separated_of_ne {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle)
    (hne : first ≠ second) :
    (∀ s ∈ first.1.times, ∀ t ∈ second.1.times, s < t) ∨
      (∀ s ∈ first.1.times, ∀ t ∈ second.1.times, t < s) :=
  ordConnected_disjoint_separated
    first.1.ordConnected second.1.ordConnected
    (maximalTrajectoryLinearPiece_times_disjoint_of_ne
      first second hparticle hne)

/-- A bottom approach yields a carrier time at or below the event. -/
theorem TrajectoryLinearPiece.exists_le_of_approaches_bottom {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {piece : TrajectoryLinearPiece gamma horizon} {t : ℝ≥0}
    (h : piece.ApproachesTimeFromSide .bottom t) :
    ∃ s ∈ piece.times, s ≤ t := by
  rcases h with hclosure | ⟨heq, hmem⟩
  · rcases (piece.times ∩ Set.Iio t).eq_empty_or_nonempty with hempty | hsome
    · rw [hempty, closure_empty] at hclosure
      exact absurd hclosure (Set.notMem_empty _)
    · obtain ⟨s, hsmem, hslt⟩ := hsome
      exact ⟨s, hsmem, le_of_lt hslt⟩
  · exact ⟨t, hmem, le_refl t⟩

/-- A top approach yields a carrier time strictly above the event. -/
theorem TrajectoryLinearPiece.exists_lt_of_approaches_top {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    {piece : TrajectoryLinearPiece gamma horizon} {t : ℝ≥0}
    (h : piece.ApproachesTimeFromSide .top t) :
    ∃ s ∈ piece.times, t < s := by
  have hclosure : t ∈ closure (piece.times ∩ Set.Ioi t) := h
  rcases (piece.times ∩ Set.Ioi t).eq_empty_or_nonempty with hempty | hsome
  · rw [hempty, closure_empty] at hclosure
    exact absurd hclosure (Set.notMem_empty _)
  · obtain ⟨s, hsmem, hsgt⟩ := hsome
    exact ⟨s, hsmem, hsgt⟩

/-- If one maximal piece approaches an event from below and a distinct
same-particle piece approaches it from above, the first lies entirely
below the second. -/
theorem maximalTrajectoryLinearPiece_forall_lt_of_approaches {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle)
    (hne : first ≠ second) {t : ℝ≥0}
    (hbottom : first.1.ApproachesTimeFromSide .bottom t)
    (htop : second.1.ApproachesTimeFromSide .top t) :
    ∀ s ∈ first.1.times, ∀ u ∈ second.1.times, s < u := by
  rcases maximalTrajectoryLinearPiece_separated_of_ne
    first second hparticle hne with h | h
  · exact h
  · exfalso
    obtain ⟨s₀, hs₀, hs₀le⟩ :=
      TrajectoryLinearPiece.exists_le_of_approaches_bottom hbottom
    obtain ⟨u₀, hu₀, hu₀gt⟩ :=
      TrajectoryLinearPiece.exists_lt_of_approaches_top htop
    exact lt_asymm (h s₀ hs₀ u₀ hu₀) (hs₀le.trans_lt hu₀gt)

/-- Two maximal pieces of one particle approaching the same event from
below are equal: for a positive event both carriers accumulate at the
event from strictly below, so order-connectedness forces a shared time;
at time zero both carriers contain zero. -/
theorem maximalTrajectoryLinearPiece_eq_of_approaches_bottom {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle) {t : ℝ≥0}
    (h1 : first.1.ApproachesTimeFromSide .bottom t)
    (h2 : second.1.ApproachesTimeFromSide .bottom t) :
    first = second := by
  rcases h1 with h1c | ⟨rfl, h1m⟩
  · rcases h2 with h2c | ⟨rfl, h2m⟩
    · have hS1 : (first.1.times ∩ Set.Iio t).Nonempty := by
        rcases (first.1.times ∩ Set.Iio t).eq_empty_or_nonempty with
          hempty | hsome
        · rw [hempty, closure_empty] at h1c
          exact absurd h1c (Set.notMem_empty _)
        · exact hsome
      obtain ⟨s₁, hs₁mem, hs₁lt⟩ := hS1
      obtain ⟨u, huIoi, hu2, huLt⟩ :=
        (mem_closure_iff.mp h2c (Set.Ioi s₁) isOpen_Ioi hs₁lt)
      obtain ⟨s₂, hs₂Ioi, hs₂1, _⟩ :=
        (mem_closure_iff.mp h1c (Set.Ioi u) isOpen_Ioi huLt)
      have humem1 : u ∈ first.1.times :=
        first.1.ordConnected.out hs₁mem hs₂1
          ⟨le_of_lt huIoi, le_of_lt hs₂Ioi⟩
      exact maximalTrajectoryLinearPiece_eq_of_mem
        first second hparticle humem1 hu2
    · have hempty : (first.1.times ∩ Set.Iio (0 : ℝ≥0)) = ∅ := by
        ext time
        simp
      rw [hempty, closure_empty] at h1c
      exact absurd h1c (Set.notMem_empty _)
  · rcases h2 with h2c | ⟨-, h2m⟩
    · have hempty : (second.1.times ∩ Set.Iio (0 : ℝ≥0)) = ∅ := by
        ext time
        simp
      rw [hempty, closure_empty] at h2c
      exact absurd h2c (Set.notMem_empty _)
    · exact maximalTrajectoryLinearPiece_eq_of_mem
        first second hparticle h1m h2m

/-- Two maximal pieces of one particle approaching the same event from
above are equal: both carriers accumulate at the event from strictly
above, so order-connectedness forces a shared time. -/
theorem maximalTrajectoryLinearPiece_eq_of_approaches_top {d N : ℕ}
    {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hparticle : first.1.particle = second.1.particle) {t : ℝ≥0}
    (h1 : first.1.ApproachesTimeFromSide .top t)
    (h2 : second.1.ApproachesTimeFromSide .top t) :
    first = second := by
  obtain ⟨s₁, hs₁mem, hs₁gt⟩ :=
    TrajectoryLinearPiece.exists_lt_of_approaches_top h1
  obtain ⟨u, huIio, hu2, huGt⟩ :=
    (mem_closure_iff.mp h2 (Set.Iio s₁) isOpen_Iio hs₁gt)
  obtain ⟨s₂, hs₂Iio, hs₂1, _⟩ :=
    (mem_closure_iff.mp h1 (Set.Iio u) isOpen_Iio huGt)
  have humem1 : u ∈ first.1.times :=
    first.1.ordConnected.out hs₂1 hs₁mem
      ⟨le_of_lt hs₂Iio, le_of_lt huIio⟩
  exact maximalTrajectoryLinearPiece_eq_of_mem
    first second hparticle humem1 hu2

/-- A time whose neighborhood filter contains the carrier admits no
participating collision: the velocity is locally the piece's constant. -/
theorem TrajectoryLinearPiece.not_participates_of_times_mem_nhds
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0} {epsilon : ℝ}
    (piece : TrajectoryLinearPiece gamma horizon) {t : ℝ≥0}
    (hnhds : piece.times ∈ nhds t) :
    ¬ ParticleParticipatesInCollisionAt epsilon gamma t piece.particle := by
  rintro ⟨other, omega, hpair⟩
  obtain ⟨x₀, v, hpos, hvel⟩ := piece.freeFlight
  have hevent : (fun _ : ℝ≥0 => v) =ᶠ[nhds t]
      trajectoryVelocity gamma piece.particle :=
    Filter.eventuallyEq_of_mem hnhds (fun u hu => (hvel hu).symm)
  exact hpair.discontinuities.first (continuousAt_const.congr hevent)

/-- The participating collision time approached from below by one piece is
unique: strictly between two such times the carrier would fill a
neighborhood of the smaller one. -/
theorem TrajectoryLinearPiece.collisionTime_unique_of_approaches_bottom
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0} {epsilon : ℝ}
    (piece : TrajectoryLinearPiece gamma horizon) {t t' : ℝ≥0}
    (ht : piece.ApproachesTimeFromSide .bottom t)
    (ht' : piece.ApproachesTimeFromSide .bottom t')
    (hcollision : ParticleParticipatesInCollisionAt epsilon gamma t
      piece.particle)
    (hcollision' : ParticleParticipatesInCollisionAt epsilon gamma t'
      piece.particle) :
    t = t' := by
  have aux : ∀ {a b : ℝ≥0},
      piece.ApproachesTimeFromSide .bottom a →
      piece.ApproachesTimeFromSide .bottom b →
      ParticleParticipatesInCollisionAt epsilon gamma a piece.particle →
      a < b → False := by
    intro a b ha hb hcol hab
    have hbpos : (0 : ℝ≥0) < b := zero_le.trans_lt hab
    rcases hb with hbc | ⟨hb0, -⟩
    · obtain ⟨s, hsIoi, hsmem, -⟩ :=
        mem_closure_iff.mp hbc (Set.Ioi a) isOpen_Ioi hab
      rcases ha with hac | ⟨ha0, hamem⟩
      · have hS : (piece.times ∩ Set.Iio a).Nonempty := by
          rcases (piece.times ∩ Set.Iio a).eq_empty_or_nonempty with
            hempty | hsome
          · rw [hempty, closure_empty] at hac
            exact absurd hac (Set.notMem_empty _)
          · exact hsome
        obtain ⟨s₀, hs₀mem, hs₀lt⟩ := hS
        have hnhds : piece.times ∈ nhds a :=
          Filter.mem_of_superset (Ioo_mem_nhds hs₀lt hsIoi)
            (fun u hu => piece.ordConnected.out hs₀mem hsmem
              ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
        exact piece.not_participates_of_times_mem_nhds hnhds hcol
      · subst ha0
        have hnhds : piece.times ∈ nhds (0 : ℝ≥0) :=
          Filter.mem_of_superset (isOpen_Iio.mem_nhds hsIoi)
            (fun u hu => piece.ordConnected.out hamem hsmem
              ⟨zero_le, le_of_lt hu⟩)
        exact piece.not_participates_of_times_mem_nhds hnhds hcol
    · exact absurd hb0 hbpos.ne'
  rcases lt_trichotomy t t' with h | h | h
  · exact (aux ht ht' hcollision h).elim
  · exact h
  · exact (aux ht' ht hcollision' h).elim

/-- The participating collision time approached from above by one piece is
unique: strictly between two such times the carrier would fill a
neighborhood of the larger one. -/
theorem TrajectoryLinearPiece.collisionTime_unique_of_approaches_top
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0} {epsilon : ℝ}
    (piece : TrajectoryLinearPiece gamma horizon) {t t' : ℝ≥0}
    (ht : piece.ApproachesTimeFromSide .top t)
    (ht' : piece.ApproachesTimeFromSide .top t')
    (hcollision : ParticleParticipatesInCollisionAt epsilon gamma t
      piece.particle)
    (hcollision' : ParticleParticipatesInCollisionAt epsilon gamma t'
      piece.particle) :
    t = t' := by
  have aux : ∀ {a b : ℝ≥0},
      piece.ApproachesTimeFromSide .top a →
      piece.ApproachesTimeFromSide .top b →
      ParticleParticipatesInCollisionAt epsilon gamma b piece.particle →
      a < b → False := by
    intro a b ha hb hcol hab
    have hac : a ∈ closure (piece.times ∩ Set.Ioi a) := ha
    obtain ⟨s, hsIio, hsmem, hsIoi⟩ :=
      mem_closure_iff.mp hac (Set.Iio b) isOpen_Iio hab
    obtain ⟨s₁, hs₁mem, hs₁gt⟩ :=
      TrajectoryLinearPiece.exists_lt_of_approaches_top hb
    have hnhds : piece.times ∈ nhds b :=
      Filter.mem_of_superset (Ioo_mem_nhds hsIio hs₁gt)
        (fun u hu => piece.ordConnected.out hsmem hs₁mem
          ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    exact piece.not_participates_of_times_mem_nhds hnhds hcol
  rcases lt_trichotomy t t' with h | h | h
  · exact (aux ht ht' hcollision' h).elim
  · exact h
  · exact (aux ht' ht hcollision h).elim

end

end Boltzmann.Molecule
