module

public import Boltzmann.HardSphere.BFKHardSphereReflection
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Infix

/-!
# Finite Euclidean hard-sphere trajectories for the BFK argument

The certificate below records actual positions, velocities, strictly positive
free-flight lengths, particle pairs, and the equation (1.14) updates. A counted
collision changes the velocity. Its unordered collision word is preserved by
taking consecutive subpaths. No collision-count bound is a certificate field.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped InnerProductSpace BigOperators

/-- A concrete finite, unit-speed Euclidean hard-sphere path. Its `n`
collisions occur at vertices `position (k + 1)` for `k < n`, and its `n + 1`
free flights have positive lengths. Zero-angle contacts do not count as
collisions, because `collision_changes` requires an actual velocity change. -/
structure FiniteTrajectory (N d : ℕ) where
  collisionCount : ℕ
  position : ℕ → Configuration N d
  velocity : ℕ → Configuration N d
  flightLength : ℕ → ℝ
  first : ℕ → Fin N
  second : ℕ → Fin N
  normal : ℕ → Boltzmann.Velocity d
  flightLength_pos : ∀ k ≤ collisionCount, 0 < flightLength k
  velocity_unit : ∀ k ≤ collisionCount, ‖velocity k‖ = 1
  flight : ∀ k ≤ collisionCount,
    position (k + 1) = position k + flightLength k • velocity k
  distinct : ∀ k < collisionCount, first k ≠ second k
  normal_unit : ∀ k < collisionCount, ‖normal k‖ = 1
  contact : ∀ k < collisionCount,
    position (k + 1) (first k) - position (k + 1) (second k) = normal k
  incoming : ∀ k < collisionCount,
    collisionCoefficient (velocity k (first k)) (velocity k (second k)) (normal k) ≤ 0
  collision : ∀ k < collisionCount,
    velocity (k + 1) = configurationCollision (first k) (second k) (normal k) (velocity k)
  collision_changes : ∀ k < collisionCount, velocity (k + 1) ≠ velocity k

namespace FiniteTrajectory

/-- The unordered pair of physical particles at a collision. -/
def collisionPair {N d : ℕ} (p : FiniteTrajectory N d) (k : ℕ) : Sym2 (Fin N) :=
  Sym2.mk (p.first k) (p.second k)

/-- The exact finite word of unordered collision pairs. -/
def collisionWord {N d : ℕ} (p : FiniteTrajectory N d) : List (Sym2 (Fin N)) :=
  List.ofFn (fun k : Fin p.collisionCount => p.collisionPair k)

/-- The actual collision pairs all belong to the chosen obstacle graph. -/
def SupportedBy {N d : ℕ} (p : FiniteTrajectory N d) (G : SimpleGraph (Fin N)) : Prop :=
  ∀ k < p.collisionCount, G.Adj (p.first k) (p.second k)

/-- The collision word contains exactly one entry per actual velocity change. -/
theorem collisionWord_length {N d : ℕ} (p : FiniteTrajectory N d) :
    p.collisionWord.length = p.collisionCount := by
  simp [collisionWord]

/-- Indexing the collision word recovers the actual unordered particle pair. -/
theorem collisionWord_getElem {N d : ℕ} (p : FiniteTrajectory N d)
    (k : ℕ) (hk : k < p.collisionCount) :
    p.collisionWord[k]'(by simpa [collisionWord_length] using hk) = p.collisionPair k := by
  simp [collisionWord]

/-- Every actual collision pair consists of two distinct particles. -/
theorem collisionPair_not_isDiag {N d : ℕ} (p : FiniteTrajectory N d)
    (k : ℕ) (hk : k < p.collisionCount) : ¬(p.collisionPair k).IsDiag := by
  exact fun h => p.distinct k hk (Sym2.mk_isDiag_iff.mp h)

/-- Graph support is equivalent to actual word membership in the graph's
unordered edge carrier. -/
theorem supportedBy_iff_collisionWord_mem_edgeSet {N d : ℕ}
    (p : FiniteTrajectory N d) (G : SimpleGraph (Fin N)) :
    p.SupportedBy G ↔ ∀ a ∈ p.collisionWord, a ∈ G.edgeSet := by
  constructor
  · intro hp a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact (SimpleGraph.mem_edgeSet G).mpr (hp k k.isLt)
  · intro hp k hk
    apply (SimpleGraph.mem_edgeSet G).mp
    apply hp (p.collisionPair k)
    exact List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩

/-- An unordered pair equality places the actual collision position in the
requested cylinder, including the reversed representative of the pair. -/
theorem contact_mem_cylinder_of_collisionPair_eq {N d : ℕ} (p : FiniteTrajectory N d)
    (k : ℕ) (hk : k < p.collisionCount) (i j : Fin N)
    (hpair : p.collisionPair k = Sym2.mk i j) :
    p.position (k + 1) ∈ cylinder i j := by
  have hcontact : ‖p.position (k + 1) (p.first k) -
      p.position (k + 1) (p.second k)‖ = 1 := by
    rw [p.contact k hk, p.normal_unit k hk]
  change ‖p.position (k + 1) i - p.position (k + 1) j‖ ≤ 1
  rcases (Sym2.mk_eq_mk_iff (p := (p.first k, p.second k)) (q := (i, j))).mp hpair with hp | hp
  · have hi : p.first k = i := congrArg Prod.fst hp
    have hj : p.second k = j := congrArg Prod.snd hp
    simpa [hi, hj] using hcontact.le
  · have hi : p.first k = j := congrArg Prod.fst hp
    have hj : p.second k = i := congrArg Prod.snd hp
    simpa [hi, hj, norm_sub_rev] using hcontact.le

/-- Strict incoming incidence follows from the actual velocity change. -/
theorem incoming_strict {N d : ℕ} (p : FiniteTrajectory N d)
    (k : ℕ) (hk : k < p.collisionCount) :
    collisionCoefficient (p.velocity k (p.first k)) (p.velocity k (p.second k))
      (p.normal k) < 0 := by
  have hne : collisionCoefficient (p.velocity k (p.first k))
      (p.velocity k (p.second k)) (p.normal k) ≠ 0 := by
    intro he
    apply p.collision_changes k hk
    rw [p.collision k hk, configurationCollision_eq_reflection _ _ _ (p.distinct k hk) _,
      inner_collisionCylinderNormal, he]
    simp
  exact lt_of_le_of_ne (p.incoming k hk) hne

/-- Consecutive subpaths preserve every physical law of the certificate. -/
def subpath {N d : ℕ} (p : FiniteTrajectory N d)
    (start count : ℕ) (hbound : start + count ≤ p.collisionCount) : FiniteTrajectory N d where
  collisionCount := count
  position k := p.position (start + k)
  velocity k := p.velocity (start + k)
  flightLength k := p.flightLength (start + k)
  first k := p.first (start + k)
  second k := p.second (start + k)
  normal k := p.normal (start + k)
  flightLength_pos k hk := p.flightLength_pos (start + k) (by omega)
  velocity_unit k hk := p.velocity_unit (start + k) (by omega)
  flight k hk := by simpa [Nat.add_assoc] using p.flight (start + k) (by omega)
  distinct k hk := p.distinct (start + k) (by omega)
  normal_unit k hk := p.normal_unit (start + k) (by omega)
  contact k hk := by simpa [Nat.add_assoc] using p.contact (start + k) (by omega)
  incoming k hk := p.incoming (start + k) (by omega)
  collision k hk := by simpa [Nat.add_assoc] using p.collision (start + k) (by omega)
  collision_changes k hk := by
    simpa [Nat.add_assoc] using p.collision_changes (start + k) (by omega)

/-- A subpath retains the supporting graph. -/
theorem subpath_supportedBy {N d : ℕ} (p : FiniteTrajectory N d)
    (G : SimpleGraph (Fin N)) (hp : p.SupportedBy G)
    (start count : ℕ) (hbound : start + count ≤ p.collisionCount) :
    (p.subpath start count hbound).SupportedBy G := by
  intro k hk
  exact hp (start + k) (by change k < count at hk; omega)

/-- The subpath word is the actual consecutive slice of the original word. -/
theorem subpath_collisionWord {N d : ℕ} (p : FiniteTrajectory N d)
    (start count : ℕ) (hbound : start + count ≤ p.collisionCount) :
    (p.subpath start count hbound).collisionWord = (p.collisionWord.drop start).take count := by
  apply List.ext_getElem
  · simp only [collisionWord_length, subpath, List.length_take, List.length_drop]
    omega
  · intro k hk hk'
    simp [collisionWord, subpath, collisionPair]

/-- Consequently every subpath collision word is an infix of the original. -/
theorem subpath_collisionWord_isInfix {N d : ℕ} (p : FiniteTrajectory N d)
    (start count : ℕ) (hbound : start + count ≤ p.collisionCount) :
    (p.subpath start count hbound).collisionWord <:+: p.collisionWord := by
  rw [subpath_collisionWord]
  exact (List.take_prefix count (p.collisionWord.drop start)).isInfix.trans
    (List.drop_suffix start p.collisionWord).isInfix

/-- Every infix of the collision word is realized by a concrete physical
subpath, including the empty infix. -/
theorem exists_subpath_of_collisionWord_isInfix {N d : ℕ} (p : FiniteTrajectory N d)
    (word : List (Sym2 (Fin N))) (hw : word <:+: p.collisionWord) :
    ∃ q : FiniteTrajectory N d, q.collisionWord = word := by
  obtain ⟨before, after, heq⟩ := hw
  have hbound : before.length + word.length ≤ p.collisionCount := by
    have hlen := congrArg List.length heq
    simp only [List.length_append, p.collisionWord_length] at hlen
    omega
  refine ⟨p.subpath before.length word.length hbound, ?_⟩
  rw [subpath_collisionWord, ← heq, List.append_assoc]
  simp

/-- The actual path length satisfies the BFK comparison inequality. -/
theorem length_le_of_common_intersection {N d : ℕ} (p : FiniteTrajectory N d)
    (g : Configuration N d)
    (hg : ∀ k < p.collisionCount, g ∈ cylinder (p.first k) (p.second k)) :
    ∑ k ∈ Finset.range (p.collisionCount + 1), dist (p.position k) (p.position (k + 1)) ≤
      dist (p.position 0) g + dist g (p.position (p.collisionCount + 1)) := by
  exact finite_hardSphere_path_length_le p.collisionCount p.position p.velocity
    p.flightLength p.first p.second p.normal g p.velocity_unit
    (fun k hk => (p.flightLength_pos k hk).le) p.flight p.distinct p.normal_unit
    p.contact p.incoming p.collision hg

/-- Strict common-intersection membership repairs the strictness statement
in `BFK.tex`, for any nonempty sequence of actual velocity changes. -/
theorem length_lt_of_strict_common_intersection {N d : ℕ} (p : FiniteTrajectory N d)
    (hn : 0 < p.collisionCount) (g : Configuration N d)
    (hg : ∀ k < p.collisionCount, ‖g (p.first k) - g (p.second k)‖ < 1) :
    ∑ k ∈ Finset.range (p.collisionCount + 1), dist (p.position k) (p.position (k + 1)) <
      dist (p.position 0) g + dist g (p.position (p.collisionCount + 1)) := by
  apply finite_specular_path_length_lt_of_strict_support p.collisionCount p.position p.velocity
    (fun k => collisionCylinderNormal (p.first k) (p.second k) (p.normal k))
    p.flightLength g p.velocity_unit (fun k hk => (p.flightLength_pos k hk).le) p.flight
  · intro k hk
    exact (collisionCylinder_incoming_iff _ _ _ _).2 (p.incoming k hk)
  · intro k hk
    exact (collisionCylinder_strict_support _ _ _ _ _ (p.normal_unit k hk)
      (p.contact k hk) (hg k hk)).le
  · intro k hk
    rw [p.collision k hk]
    exact configurationCollision_eq_reflection _ _ _ (p.distinct k hk) _
  · refine ⟨0, hn, ?_, ?_⟩
    · apply collisionCylinder_strict_incoming_of_change _ _ _ (p.distinct 0 hn) _
        (p.incoming 0 hn)
      rw [← p.collision 0 hn]
      exact p.collision_changes 0 hn
    · exact collisionCylinder_strict_support _ _ _ _ _ (p.normal_unit 0 hn)
        (p.contact 0 hn) (hg 0 hn)

/-- An interior gap point before collision `h` has positive maximal distance
to the graph's obstacle family. The parameter `s` measures the remaining
positive free-flight length until that contact. -/
theorem maxCylinderDistance_pos_before_collision {N d : ℕ}
    (p : FiniteTrajectory N d) (G : SimpleGraph (Fin N)) (hp : p.SupportedBy G)
    (h : ℕ) (hh : h < p.collisionCount) {s : ℝ} (hs : 0 < s) :
    0 < (maxCylinderDistance G (p.position (h + 1) - s • p.velocity h) : ℝ) := by
  exact (infDist_cylinder_pos_before_contact _ _ _ _ _ (p.normal_unit h hh)
    (p.contact h hh) (p.incoming_strict h hh) hs).trans_le
      (infDist_cylinder_le_max G _ _ _ (hp h hh))

/-- In particular the midpoint of the actual free-flight gap has positive
maximal obstacle distance. -/
theorem maxCylinderDistance_pos_gap_midpoint {N d : ℕ}
    (p : FiniteTrajectory N d) (G : SimpleGraph (Fin N)) (hp : p.SupportedBy G)
    (h : ℕ) (hh : h < p.collisionCount) :
    0 < (maxCylinderDistance G
      (p.position h + (p.flightLength h / 2) • p.velocity h) : ℝ) := by
  have he : p.position h + (p.flightLength h / 2) • p.velocity h =
      p.position (h + 1) - (p.flightLength h / 2) • p.velocity h := by
    rw [p.flight h hh.le]
    module
  rw [he]
  exact p.maxCylinderDistance_pos_before_collision G hp h hh
    (half_pos (p.flightLength_pos h hh.le))

end FiniteTrajectory

end Boltzmann.HardSphere.BFK
