module

public import Boltzmann.HardSphere.BFKFiniteTrajectory
public import Boltzmann.HardSphere.BFKEncounterGeometry
public import Boltzmann.HardSphere.BFKCollisionBlocks
public import Boltzmann.HardSphere.BFKPathShortcuts
public import Boltzmann.HardSphere.BFKCollisionInduction
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Closing the geometric BFK encounter-pair bound

The collision indices below are actual, chronologically ordered velocity
changes of a Euclidean hard-sphere path. Each comparison uses the same
unordered physical pair in two consecutive complete blocks. No collision
count estimate is a field of the trajectory certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

namespace FiniteTrajectory

/-- The graph of exactly the unordered pairs occurring in the actual path. -/
def collisionGraph {N d : ℕ} (p : FiniteTrajectory N d) : SimpleGraph (Fin N) :=
  SimpleGraph.fromEdgeSet (p.collisionWord.toFinset : Set (Sym2 (Fin N)))

/-- The actual pair graph supports every collision in the original path. -/
theorem supportedBy_collisionGraph {N d : ℕ} (p : FiniteTrajectory N d) :
    p.SupportedBy p.collisionGraph := by
  classical
  intro k hk
  apply (SimpleGraph.fromEdgeSet_adj _).mpr
  refine ⟨?_, p.distinct k hk⟩
  exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)

/-- Removing diagonal pairs does not change the actual collision alphabet:
every counted collision already has two distinct labels. -/
theorem collisionGraph_edgeFinset {N d : ℕ} (p : FiniteTrajectory N d) :
    p.collisionGraph.edgeFinset = p.collisionWord.toFinset := by
  classical
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  simp only [collisionGraph, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp he)
    exact p.collisionPair_not_isDiag k k.isLt

/-- Two complete blocks supply ordered actual encounters and a strict
common-interior comparison point with the dimension-independent excess bound. -/
theorem exists_block_pair_comparison {N d : ℕ} (p : FiniteTrajectory N d)
    (G : SimpleGraph (Fin N)) (hp : p.SupportedBy G) (B j : ℕ)
    (properBound : ∀ w : List (Sym2 (Fin N)), w <:+: p.collisionWord →
      ¬G.edgeFinset ⊆ w.toFinset → w.length ≤ B)
    (hj : j < collisionWordPairCount p.collisionWord B) :
    ∃ r s : ℕ, ∃ g : Configuration N d,
      (2 * j) * (B + 1) ≤ r ∧ r < (2 * j + 1) * (B + 1) ∧
      (2 * j + 1) * (B + 1) ≤ s ∧ s < (2 * j + 2) * (B + 1) ∧
      s < p.collisionCount ∧
      (∀ k l, G.Adj k l → ‖g k - g l‖ < 1) ∧
      triangleExcess (p.position (r + 1)) (p.position (s + 1)) g ≤
        (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 *
          triangleExcess (p.position (r + 1)) (p.position (s + 1))
            (p.position ((2 * j + 1) * (B + 1)) +
              (p.flightLength ((2 * j + 1) * (B + 1)) / 2) •
                p.velocity ((2 * j + 1) * (B + 1))) := by
  classical
  have hfit := (collisionWordPair_complete p.collisionWord G.edgeFinset B j
    properBound hj).2.1
  rw [p.collisionWord_length] at hfit
  have hh : (2 * j + 1) * (B + 1) < p.collisionCount := by nlinarith
  have hpos := p.maxCylinderDistance_pos_gap_midpoint G hp _ hh
  obtain ⟨i, k, g, hik, _, hg, hcomp⟩ := exists_strict_comparison_point G _
    (show 0 < maxCylinderDistance G _ by exact_mod_cast hpos)
  obtain ⟨r, hr, s, hs, hrlo, hrhi, hslo, hshi, hre, hse⟩ :=
    collisionWordPair_label_encounters p.collisionWord G.edgeFinset B j properBound hj
      (Sym2.mk i k) (by simpa using hik)
  have hrn : r < p.collisionCount := by simpa only [p.collisionWord_length] using hr
  have hsn : s < p.collisionCount := by simpa only [p.collisionWord_length] using hs
  refine ⟨r, s, g, hrlo, hrhi, hslo, hshi, hsn, hg, ?_⟩
  apply hcomp
  · apply p.contact_mem_cylinder_of_collisionPair_eq r hrn i k
    exact (p.collisionWord_getElem r hrn).symm.trans hre
  · apply p.contact_mem_cylinder_of_collisionPair_eq s hsn i k
    exact (p.collisionWord_getElem s hsn).symm.trans hse

/-- The actual number of complete encounter pairs is strictly below the
geometric comparison constant whenever at least one pair exists. -/
theorem collisionWordPairCount_lt {N d : ℕ} (p : FiniteTrajectory N d)
    (G : SimpleGraph (Fin N)) (hp : p.SupportedBy G) (B : ℕ)
    (properBound : ∀ w : List (Sym2 (Fin N)), w <:+: p.collisionWord →
      ¬G.edgeFinset ⊆ w.toFinset → w.length ≤ B)
    (hcount : 0 < collisionWordPairCount p.collisionWord B) :
    (collisionWordPairCount p.collisionWord B : ℝ) <
      (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 := by
  classical
  let t := collisionWordPairCount p.collisionWord B
  let edge : ℕ → ℕ := fun j => (2 * j + 1) * (B + 1)
  let z : ℕ → Configuration N d := fun j =>
    p.position (edge j) + (p.flightLength (edge j) / 2) • p.velocity (edge j)
  have hex : ∀ j : ℕ, ∃ r s : ℕ, ∃ g : Configuration N d, j < t →
      (2 * j) * (B + 1) ≤ r ∧ r < edge j ∧
      edge j ≤ s ∧ s < (2 * j + 2) * (B + 1) ∧ s < p.collisionCount ∧
      (∀ k l, G.Adj k l → ‖g k - g l‖ < 1) ∧
      triangleExcess (p.position (r + 1)) (p.position (s + 1)) g ≤
        (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 *
          triangleExcess (p.position (r + 1)) (p.position (s + 1)) (z j) := by
    intro j
    by_cases hj : j < t
    · obtain ⟨r, s, g, h⟩ := p.exists_block_pair_comparison G hp B j properBound hj
      exact ⟨r, s, g, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (hj h).elim⟩
  choose r s g h using hex
  let a := fun j => r j + 1
  let b := fun j => s j + 1
  have hins : ∀ j < t, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ p.collisionCount + 1 := by
    intro j hj
    have hh := h j hj
    dsimp [a, b]
    omega
  have hord : ∀ i j, i < j → j < t → b i ≤ a j := by
    intro i j hij hj
    have hi := h i (lt_trans hij hj)
    have hj' := h j hj
    have horder := collisionWordPair_ranges_ordered B i j hij
    dsimp [a, b]
    omega
  have hedge : ∀ j < t, a j ≤ edge j ∧ edge j < b j := by
    intro j hj
    have hh := h j hj
    dsimp [a, b]
    omega
  have hon : ∀ j < t, dist (p.position (edge j)) (z j) +
      dist (z j) (p.position (edge j + 1)) =
        dist (p.position (edge j)) (p.position (edge j + 1)) := by
    intro j hj
    have hh : edge j ≤ p.collisionCount := by have hh := h j hj; omega
    rw [p.flight (edge j) hh]
    exact affine_edge_point_dist_add _ _ _ _
      (half_pos (p.flightLength_pos _ hh)).le (by linarith [p.flightLength_pos _ hh])
  have hn : 0 < p.collisionCount := by
    have hh := h 0 hcount
    omega
  have hsum := bfk_encounter_pair_card_lt (Finset.range t)
    ⟨0, Finset.mem_range.mpr hcount⟩
    (fun j => triangleExcess (p.position (a j)) (p.position (b j)) (z j))
    (fun j => triangleExcess (p.position (a j)) (p.position (b j)) (g j))
    ((1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2)
    (fun j _ => triangleExcess_nonneg _ _ _)
    (by
      intro j hj
      have hjt := Finset.mem_range.mp hj
      have hs := p.length_lt_of_strict_common_intersection hn (g j)
        (fun k hk => (h j hjt).2.2.2.2.2.1 _ _ (hp k hk))
      rw [← polygonalIntervalLength_zero] at hs
      simpa [triangleExcess, dist_comm] using
        polygonalPath_sum_triangleExcess_lt t p.position a b edge z 0
          (p.collisionCount + 1) j (g j) hins hord hedge hon hjt hs)
    (by
      intro j hj
      exact (h j (Finset.mem_range.mp hj)).2.2.2.2.2.2)
  simpa [t] using hsum

/-- A natural upper bound on the proved geometric coefficient bounds the
number of complete block pairs, also when no complete pair exists. -/
theorem collisionWordPairCount_le {N d : ℕ} (p : FiniteTrajectory N d)
    (G : SimpleGraph (Fin N)) (hp : p.SupportedBy G) (B T : ℕ)
    (properBound : ∀ w : List (Sym2 (Fin N)), w <:+: p.collisionWord →
      ¬G.edgeFinset ⊆ w.toFinset → w.length ≤ B)
    (hT : (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 ≤ T) :
    collisionWordPairCount p.collisionWord B ≤ T := by
  by_cases ht : 0 < collisionWordPairCount p.collisionWord B
  · have hle := (p.collisionWordPairCount_lt G hp B properBound ht).le.trans hT
    exact_mod_cast hle
  · omega

/-- Finite-alphabet induction applied to concrete Euclidean physical paths.
The only numerical premise bounds the explicit scalar coefficient; the
collision count is derived from the reflection laws. -/
theorem collisionCount_le_recurrence {N d : ℕ} (p : FiniteTrajectory N d) (T : ℕ)
    (hT : (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 ≤ T) :
    p.collisionCount ≤ bfkCollisionRecurrence T (N.choose 2) := by
  classical
  let Valid : List (Sym2 (Fin N)) → Prop := fun w =>
    ∃ q : FiniteTrajectory N d, q.collisionWord = w
  have hhereditary : ∀ word subword, Valid word → subword <:+: word → Valid subword := by
    rintro word subword ⟨q, rfl⟩ hs
    exact q.exists_subpath_of_collisionWord_isInfix subword hs
  have hpairs : ∀ word B, Valid word →
      (∀ subword, subword <:+: word → ¬word.toFinset ⊆ subword.toFinset →
        subword.length ≤ B) → collisionWordPairCount word B ≤ T := by
    rintro word B ⟨q, rfl⟩ hproper
    exact q.collisionWordPairCount_le q.collisionGraph q.supportedBy_collisionGraph B T
      (by simpa only [q.collisionGraph_edgeFinset] using hproper) hT
  have hcard : p.collisionWord.toFinset.card ≤ N.choose 2 := by
    rw [← p.collisionGraph_edgeFinset]
    simpa using p.collisionGraph.card_edgeFinset_le_card_choose_two
  simpa only [p.collisionWord_length] using
    collisionWord_length_le_recurrence_of_card_le Valid T hhereditary hpairs
      (N.choose 2) p.collisionWord ⟨p, rfl⟩ hcard

end FiniteTrajectory

end Boltzmann.HardSphere.BFK
