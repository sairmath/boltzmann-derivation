module

public import Boltzmann.HardSphere.AlexanderOneCollisionPairLocal

/-!
# A common-clock candidate for a finite matching of physical pairs

The matching is an actual injective finite endpoint labeling. Each label
belongs to at most one edge, proved by injectivity rather than counting.
The trajectory uses the selected edge's literal one-collision coordinate,
on the same real clock and from the same initial phase as every other edge.
Unused labels have their unchanged free flight, and an empty matching is
exactly free transport. No edge order or inequality between hit times is
required; disjoint edges may have the same actual root.

The pair-event conclusions transfer the true selected collision through
equality of its two actual coordinate paths. They do not assert equality
of whole trajectories or assume a realization certificate. The candidate
is not declared globally original or even nonoverlapping: excluding
unselected geometric contacts and constructing an open physical matching
cell are separate tasks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- An actual finite matching of particle labels. The Boolean coordinate
orients each edge, while injectivity makes all its endpoints distinct.
The constructor and sole explicit field are `mk` and `labels`. -/
structure CollisionLabelMatching (N m : ℕ) where
  labels : (Fin m × Bool) ↪ Fin N

/-- The first endpoint in the chosen orientation of one matching edge. -/
def CollisionLabelMatching.left {N m : ℕ} (M : CollisionLabelMatching N m)
    (e : Fin m) : Fin N := M.labels (e, false)

/-- The second endpoint in the chosen orientation of one matching edge. -/
def CollisionLabelMatching.right {N m : ℕ} (M : CollisionLabelMatching N m)
    (e : Fin m) : Fin N := M.labels (e, true)

/-- Literal membership of a particle label in a selected edge. -/
def CollisionLabelMatching.Contains {N m : ℕ} (M : CollisionLabelMatching N m)
    (e : Fin m) (k : Fin N) : Prop := k = M.left e ∨ k = M.right e

/-- A distinct unordered selected pair consists of the two labels in
one actual edge; the definition does not impose an event-time order. -/
def CollisionLabelMatching.Selected {N m : ℕ} (M : CollisionLabelMatching N m)
    (i j : Fin N) : Prop := i ≠ j ∧ ∃ e, M.Contains e i ∧ M.Contains e j

/-- Equality of actual endpoint labels recovers both their edge and
orientation, directly from the injective labeling. -/
theorem CollisionLabelMatching.label_eq_iff {N m : ℕ}
    (M : CollisionLabelMatching N m) {e f : Fin m} {s t : Bool} :
    M.labels (e, s) = M.labels (f, t) ↔ e = f ∧ s = t := by
  constructor
  · intro same
    exact Prod.mk.inj (M.labels.injective same)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Each selected pair has genuinely distinct particle labels. -/
theorem CollisionLabelMatching.left_ne_right {N m : ℕ}
    (M : CollisionLabelMatching N m) (e : Fin m) : M.left e ≠ M.right e := by
  intro same
  have impossible : false = true := (M.label_eq_iff.mp same).2
  cases impossible

/-- A particle belongs to at most one matching edge. This is endpoint
injectivity, not an inference from cardinalities or collision counts. -/
theorem CollisionLabelMatching.contains_unique {N m : ℕ}
    (M : CollisionLabelMatching N m) {e f : Fin m} {k : Fin N}
    (first : M.Contains e k) (second : M.Contains f k) : e = f := by
  rcases first with first | first <;> rcases second with second | second
  all_goals exact (M.label_eq_iff.mp (first.symm.trans second)).1

/-- An unordered selected pair always retains explicit distinctness. -/
theorem CollisionLabelMatching.selected_distinct {N m : ℕ}
    (M : CollisionLabelMatching N m) {i j : Fin N} (selected : M.Selected i j) :
    i ≠ j := selected.1

/-- Selected-pair membership is independent of its orientation. -/
theorem CollisionLabelMatching.selected_symm {N m : ℕ}
    (M : CollisionLabelMatching N m) {i j : Fin N} (selected : M.Selected i j) :
    M.Selected j i := by
  obtain ⟨distinct, e, first, second⟩ := selected
  exact ⟨distinct.symm, e, second, first⟩

/-- The selected unordered carrier is exactly an actual oriented edge
or its swap. The same-endpoint cases are ruled out by distinctness. -/
theorem CollisionLabelMatching.selected_iff_exists_edge {N m : ℕ}
    (M : CollisionLabelMatching N m) (i j : Fin N) :
    M.Selected i j ↔ ∃ e,
      (i = M.left e ∧ j = M.right e) ∨ (i = M.right e ∧ j = M.left e) := by
  constructor
  · rintro ⟨distinct, e, first, second⟩
    rcases first with first | first <;> rcases second with second | second
    · exact False.elim (distinct (first.trans second.symm))
    · exact ⟨e, Or.inl ⟨first, second⟩⟩
    · exact ⟨e, Or.inr ⟨first, second⟩⟩
    · exact False.elim (distinct (first.trans second.symm))
  · rintro ⟨e, oriented | swapped⟩
    · obtain ⟨rfl, rfl⟩ := oriented
      exact ⟨M.left_ne_right e, e, Or.inl rfl, Or.inr rfl⟩
    · obtain ⟨rfl, rfl⟩ := swapped
      exact ⟨(M.left_ne_right e).symm, e, Or.inr rfl, Or.inl rfl⟩

/-- The literal per-label matching trajectory, with one common real
clock and initial phase. The selected edge is unique whenever it exists;
its own true smaller root determines the incoming/outgoing switch. -/
def matchingRealCandidate {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N) (t : ℝ) : Boltzmann.Configuration d N := by
  classical
  exact fun k => if hasEdge : ∃ e, M.Contains e k then
      oneCollisionRealCandidate ε (M.left (Classical.choose hasEdge))
        (M.right (Classical.choose hasEdge)) Z t k
      else configurationFreeTransport t Z k

/-- A selected label has exactly its own edge's actual one-collision
coordinate, with no effect from the time ordering of other edges. -/
theorem matchingRealCandidate_apply_of_contains {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N)
    (t : ℝ) (e : Fin m) (k : Fin N) (contains : M.Contains e k) :
    matchingRealCandidate ε M Z t k =
      oneCollisionRealCandidate ε (M.left e) (M.right e) Z t k := by
  classical
  unfold matchingRealCandidate
  split_ifs with hasEdge
  · have same : Classical.choose hasEdge = e :=
      M.contains_unique (Classical.choose_spec hasEdge) contains
    rw [same]
  · exact False.elim (hasEdge ⟨e, contains⟩)

/-- Exact first-label formula, including the incoming phase at its root. -/
theorem matchingRealCandidate_apply_left {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N)
    (t : ℝ) (e : Fin m) :
    matchingRealCandidate ε M Z t (M.left e) =
      oneCollisionRealCandidate ε (M.left e) (M.right e) Z t (M.left e) :=
  matchingRealCandidate_apply_of_contains ε M Z t e (M.left e) (Or.inl rfl)

/-- Exact second-label formula, including the incoming phase at its root. -/
theorem matchingRealCandidate_apply_right {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N)
    (t : ℝ) (e : Fin m) :
    matchingRealCandidate ε M Z t (M.right e) =
      oneCollisionRealCandidate ε (M.left e) (M.right e) Z t (M.right e) :=
  matchingRealCandidate_apply_of_contains ε M Z t e (M.right e) (Or.inr rfl)

/-- Every unused particle is transported once on the actual common clock. -/
theorem matchingRealCandidate_apply_unused {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N)
    (t : ℝ) (k : Fin N) (unused : ∀ e, ¬ M.Contains e k) :
    matchingRealCandidate ε M Z t k = configurationFreeTransport t Z k := by
  classical
  have noEdge : ¬ ∃ e, M.Contains e k := not_exists.mpr unused
  simp only [matchingRealCandidate, dite_eq_right noEdge]

/-- Empty matching is literally free transport, not an arbitrary physical
realization or an unrestricted admissible carrier. -/
theorem matchingRealCandidate_empty {d N : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N 0) (Z : Boltzmann.Configuration d N)
    (t : ℝ) : matchingRealCandidate ε M Z t = configurationFreeTransport t Z := by
  funext k
  apply matchingRealCandidate_apply_unused
  intro e
  exact Fin.elim0 e

/-- An actual ordered pair collision transfers through equality of just
its two coordinate trajectories. Unrelated labels are neither compared
nor assumed to satisfy any global physical certificate. -/
theorem RealTimeOriginalCollisionAtPair.congr_pair
    {d N : ℕ} {ε t : ℝ} {i j : Fin N} {ω : Boltzmann.Velocity d}
    {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω)
    (first : ∀ s, Δ s i = Γ s i) (second : ∀ s, Δ s j = Γ s j) :
    RealTimeOriginalCollisionAtPair ε Δ t i j ω where
  distinct := collision.distinct
  contact := by simpa only [first, second] using collision.contact
  firstDiscontinuous := by simpa only [first] using collision.firstDiscontinuous
  secondDiscontinuous := by simpa only [second] using collision.secondDiscontinuous
  outgoing := by simpa only [first, second] using collision.outgoing

/-- A selected edge has a genuine physical event at its own actual root.
The other roots may coincide with it, and no other-pair chronology
exclusion is used. This is a pair-event conclusion, not full path validity. -/
theorem matchingRealCandidate_selectedCollision {d N m : ℕ}
    {ε T : ℝ} (hε : 0 < ε) (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N) (e : Fin m)
    (pairDomain : Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)) :
    RealTimeOriginalCollisionAtPair ε (matchingRealCandidate ε M Z)
      (oneCollisionTime ε (M.left e) (M.right e) Z)
      (M.left e) (M.right e) (oneCollisionNormal ε (M.left e) (M.right e) Z) := by
  apply (oneCollisionRealCandidate_selectedCollision_of_pairDomain
    hε (M.left_ne_right e) pairDomain).congr_pair
  · intro s
    exact matchingRealCandidate_apply_left ε M Z s e
  · intro s
    exact matchingRealCandidate_apply_right ε M Z s e

/-- The same actual matching event with reversed labels and the negated
oriented normal. The physical edge itself is unordered. -/
theorem matchingRealCandidate_swappedCollision {d N m : ℕ}
    {ε T : ℝ} (hε : 0 < ε) (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N) (e : Fin m)
    (pairDomain : Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)) :
    RealTimeOriginalCollisionAtPair ε (matchingRealCandidate ε M Z)
      (oneCollisionTime ε (M.left e) (M.right e) Z)
      (M.right e) (M.left e) (-oneCollisionNormal ε (M.left e) (M.right e) Z) :=
  (matchingRealCandidate_selectedCollision hε M Z e pairDomain).swap

end Boltzmann.HardSphere
