import Boltzmann.Molecule.TopologicalReduction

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

end

end Boltzmann.Molecule
