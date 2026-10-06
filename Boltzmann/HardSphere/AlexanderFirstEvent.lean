module

public import Boltzmann.HardSphere.AlexanderLinearBadSet
public import Boltzmann.HardSphere.AlexanderGrazingBadSet

/-!
# A unique first inward event outside a proved null set

The common linear first-event exceptional set consists of initial contact,
simultaneous contact of distinct unordered pairs at some real time, and
grazing contact at some real time.  Each constituent is proved null.
Outside it the finite set of positive inward free-flight contact times is
either empty or has a least time, a unique unordered physical pair and a
strict incoming collision coefficient.  This constructs the first-event
selection kernel without assuming a first-collision oracle.

Initial overlap is permitted.  This module selects a potential inward
event; it does not construct an entire history-dependent modified
trajectory or assert that a governing property enables that event.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The single proved-null linear first-event exceptional set. -/
def alexanderLinearExceptionalSet (d N : ℕ) (epsilon : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  configurationContactBoundary d N epsilon ∪
    linearMultipleContactInitialSet d N epsilon ∪ linearGrazingInitialSet d N epsilon

/-- The common first-event exceptional set is Lebesgue null for positive
diameter.  Both later simultaneous and later grazing contacts use actual
existential real-time carriers. -/
theorem volume_alexanderLinearExceptionalSet
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    volume (alexanderLinearExceptionalSet d N epsilon) = 0 :=
  measure_union_null
    (measure_union_null (volume_configurationContactBoundary hepsilon)
      (volume_linearMultipleContactInitialSet hepsilon))
    (volume_linearGrazingInitialSet hepsilon)

/-- The positive real times at which some distinct physical pair is
pre-collisional during free transport.  The oriented unit normal and the
paper's non-strict incoming sign are retained explicitly. -/
def linearInwardContactTimes {d N : ℕ} (epsilon : ℝ) (z : Boltzmann.Configuration d N) :
    Set ℝ :=
  {t | 0 < t ∧ ∃ (i j : Fin N) (omega : Boltzmann.Velocity d), i ≠ j ∧
    PrecollisionalAtNormal epsilon (Boltzmann.Kinetic.freeTransport t (z i))
      (Boltzmann.Kinetic.freeTransport t (z j)) omega}

/-- Initial separation from the contact boundary alone makes the set of
positive inward candidate times finite; overlapping initial pairs are
allowed. -/
theorem finite_linearInwardContactTimes
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (z : Boltzmann.Configuration d N)
    (initial : z ∉ configurationContactBoundary d N epsilon) :
    (linearInwardContactTimes epsilon z).Finite := by
  have hpair (i j : Fin N) : {t : ℝ | LinearContactAt epsilon (z i) (z j) t}.Finite :=
    finite_linearContactTimes_of_not_initialContact hepsilon (z i) (z j)
      (fun h => initial ⟨i, j, h⟩)
  apply (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hpair i j).subset
  intro t ht
  obtain ⟨_, i, j, omega, _, hpre⟩ := ht
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, contactAtNormal_dist hepsilon.le hpre.1⟩⟩

/-- Every inward contact outside the grazing bad set has strictly negative
coefficient.  The proof uses the actual contact normal and affine relative
position to exclude the zero case. -/
theorem linearPrecollisional_coefficient_lt_zero
    {d N : ℕ} {epsilon t : ℝ} (hepsilon : 0 < epsilon)
    (z : Boltzmann.Configuration d N)
    (nongrazing : z ∉ linearGrazingInitialSet d N epsilon)
    {i j : Fin N} (distinct : i ≠ j) {omega : Boltzmann.Velocity d}
    (precollisional : PrecollisionalAtNormal epsilon
      (Boltzmann.Kinetic.freeTransport t (z i)) (Boltzmann.Kinetic.freeTransport t (z j)) omega) :
    collisionCoefficient (z i).2 (z j).2 omega < 0 := by
  have hle : collisionCoefficient (z i).2 (z j).2 omega ≤ 0 := precollisional.2
  apply lt_of_le_of_ne hle
  intro hzero
  have relative : ((z i).1 - (z j).1) + t • ((z i).2 - (z j).2) =
      (Boltzmann.Kinetic.freeTransport t (z i)).1 -
        (Boltzmann.Kinetic.freeTransport t (z j)).1 := by
    unfold Boltzmann.Kinetic.freeTransport
    module
  have contact : ‖((z i).1 - (z j).1) + t • ((z i).2 - (z j).2)‖ = epsilon := by
    rw [relative, ← dist_eq_norm]
    exact contactAtNormal_dist hepsilon.le precollisional.1
  have tangent : inner ℝ (((z i).1 - (z j).1) + t • ((z i).2 - (z j).2))
      ((z i).2 - (z j).2) = 0 := by
    have contactVector : (Boltzmann.Kinetic.freeTransport t (z i)).1 -
        (Boltzmann.Kinetic.freeTransport t (z j)).1 = epsilon • omega := precollisional.1.1
    rw [relative, contactVector, real_inner_smul_left, real_inner_comm]
    change epsilon * collisionCoefficient (z i).2 (z j).2 omega = 0
    rw [hzero, mul_zero]
  exact nongrazing ⟨i, j, distinct, t, contact, tangent⟩

/-- At any fixed real contact time outside the multiple-contact bad set,
the unordered physical pair is unique. -/
theorem linearContact_pair_eq_or_swap
    {d N : ℕ} {epsilon t : ℝ} (z : Boltzmann.Configuration d N)
    (uniquePair : z ∉ linearMultipleContactInitialSet d N epsilon)
    {i j k l : Fin N} (firstDistinct : i ≠ j) (secondDistinct : k ≠ l)
    (first : LinearContactAt epsilon (z i) (z j) t)
    (second : LinearContactAt epsilon (z k) (z l) t) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_contra different
  exact uniquePair ⟨i, j, k, l, firstDistinct, secondDistinct, different, t, first, second⟩

/-- A nonempty candidate set has a unique least positive real event time.
This is derived from the actual finite contact-time carrier. -/
theorem existsUnique_least_linearInwardContactTime
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (z : Boltzmann.Configuration d N)
    (initial : z ∉ configurationContactBoundary d N epsilon)
    (nonempty : (linearInwardContactTimes epsilon z).Nonempty) :
    ∃! t : ℝ, IsLeast (linearInwardContactTimes epsilon z) t := by
  obtain ⟨t, ht, hleast⟩ := Set.exists_min_image (linearInwardContactTimes epsilon z) id
    (finite_linearInwardContactTimes hepsilon z initial) nonempty
  have hmin : IsLeast (linearInwardContactTimes epsilon z) t := ⟨ht, hleast⟩
  exact ⟨t, hmin, fun s hs => hs.unique hmin⟩

/-- There is no pre-collisional pair at any nonnegative time strictly
before the selected least event.  The initial-contact exclusion handles
time zero explicitly. -/
theorem not_linearPrecollisional_before_least
    {d N : ℕ} {epsilon t s : ℝ} (hepsilon : 0 < epsilon)
    (z : Boltzmann.Configuration d N)
    (initial : z ∉ configurationContactBoundary d N epsilon)
    (least : IsLeast (linearInwardContactTimes epsilon z) t)
    (nonnegative : 0 ≤ s) (before : s < t)
    {i j : Fin N} (distinct : i ≠ j) (omega : Boltzmann.Velocity d) :
    ¬ PrecollisionalAtNormal epsilon (Boltzmann.Kinetic.freeTransport s (z i))
      (Boltzmann.Kinetic.freeTransport s (z j)) omega := by
  intro pre
  by_cases hzero : s = 0
  · subst s
    have contact : dist (z i).1 (z j).1 = epsilon := by
      simpa only [Boltzmann.Kinetic.freeTransport_zero, Boltzmann.position] using
        contactAtNormal_dist hepsilon.le pre.1
    exact initial ⟨i, j, contact⟩
  · have positive : 0 < s := lt_of_le_of_ne nonnegative (Ne.symm hzero)
    exact (not_le_of_gt before) (least.2 ⟨positive, i, j, omega, distinct, pre⟩)

/-- The actual first-event kernel: either there is no future inward linear
contact, or there is a least positive time with a strictly incoming
oriented contact and a unique unordered contacting pair.  Initial overlap
and the empty-event case remain explicit. -/
theorem no_inwardContact_or_exists_firstLinearEvent
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (z : Boltzmann.Configuration d N)
    (regular : z ∉ alexanderLinearExceptionalSet d N epsilon) :
    linearInwardContactTimes epsilon z = ∅ ∨
      ∃ (t : ℝ) (i j : Fin N) (omega : Boltzmann.Velocity d),
        IsLeast (linearInwardContactTimes epsilon z) t ∧ 0 < t ∧ i ≠ j ∧
        PrecollisionalAtNormal epsilon (Boltzmann.Kinetic.freeTransport t (z i))
          (Boltzmann.Kinetic.freeTransport t (z j)) omega ∧
        collisionCoefficient (z i).2 (z j).2 omega < 0 ∧
        ∀ (k l : Fin N), k ≠ l → LinearContactAt epsilon (z k) (z l) t →
          (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have initial : z ∉ configurationContactBoundary d N epsilon :=
    fun h => regular (Or.inl (Or.inl h))
  have uniquePair : z ∉ linearMultipleContactInitialSet d N epsilon :=
    fun h => regular (Or.inl (Or.inr h))
  have nongrazing : z ∉ linearGrazingInitialSet d N epsilon :=
    fun h => regular (Or.inr h)
  by_cases nonempty : (linearInwardContactTimes epsilon z).Nonempty
  · obtain ⟨t, hleast, _⟩ := existsUnique_least_linearInwardContactTime hepsilon z initial nonempty
    obtain ⟨positive, i, j, omega, distinct, pre⟩ := hleast.1
    refine Or.inr ⟨t, i, j, omega, hleast, positive, distinct, pre,
      linearPrecollisional_coefficient_lt_zero hepsilon z nongrazing distinct pre, ?_⟩
    intro k l hkl hcontact
    exact linearContact_pair_eq_or_swap z uniquePair distinct hkl
      (contactAtNormal_dist hepsilon.le pre.1) hcontact
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp nonempty)

/-- The source first-event dichotomy holds for almost every ambient initial
configuration, with no restriction to the non-overlap domain. -/
theorem ae_no_inwardContact_or_exists_firstLinearEvent
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ z : Boltzmann.Configuration d N ∂volume,
      linearInwardContactTimes epsilon z = ∅ ∨
        ∃ t : ℝ, IsLeast (linearInwardContactTimes epsilon z) t := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderLinearExceptionalSet (d := d) (N := N) hepsilon)] with z hz
  rcases no_inwardContact_or_exists_firstLinearEvent hepsilon z hz with hempty | hfirst
  · exact Or.inl hempty
  · obtain ⟨t, _, _, _, ht, _⟩ := hfirst
    exact Or.inr ⟨t, ht⟩

end

end Boltzmann.HardSphere
