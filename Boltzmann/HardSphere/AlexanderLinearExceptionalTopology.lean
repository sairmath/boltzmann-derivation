module

public import Boltzmann.HardSphere.AlexanderFirstEvent
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Topology of Alexander's actual linear first-event bad sets

The contact boundary is closed. The actual multiple-contact and grazing
initial sets are sigma-compact: for each fixed tuple of labels, their
literal existential-real-time carriers are continuous projections of
closed subsets of configuration space times the real line. This retains
all real contact times, the distinctness of each particle pair, and the
inequality of the two unordered pairs in the multiple-contact carrier.

The grazing carrier is not replaced by a discriminant envelope. No
positivity, dimension lower bound, nonoverlap, trajectory existence, or
collision-selection premise is needed for these topological facts. This
module does not assert that the real-time existential sets are closed,
nor that a full invariant physical carrier is residual.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped InnerProductSpace

noncomputable section

/-- Projecting a closed relation with its actual real-time witness gives
a sigma-compact set when the state space is sigma-compact. The time
coordinate is the whole real line; it is not a rational approximation or
a bounded-time substitute. -/
theorem isSigmaCompact_setOf_exists_real_of_isClosed
    {X : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    (relation : X → ℝ → Prop)
    (closed : IsClosed {p : X × ℝ | relation p.1 p.2}) :
    IsSigmaCompact {x : X | ∃ t : ℝ, relation x t} := by
  have sigma : IsSigmaCompact {p : X × ℝ | relation p.1 p.2} :=
    isSigmaCompact_univ.of_isClosed_subset closed (subset_univ _)
  have carrier : {x : X | ∃ t : ℝ, relation x t} =
      Prod.fst '' {p : X × ℝ | relation p.1 p.2} := by
    ext x
    constructor
    · rintro ⟨t, related⟩
      exact ⟨(x, t), related, rfl⟩
    · rintro ⟨⟨y, t⟩, related, rfl⟩
      exact ⟨t, related⟩
  rw [carrier]
  exact sigma.image continuous_fst

private theorem sigmaCompact_union {X : Type*} [TopologicalSpace X]
    {s t : Set X} (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) :
    IsSigmaCompact (s ∪ t) := by
  obtain ⟨K, compactK, coversK⟩ := hs
  obtain ⟨L, compactL, coversL⟩ := ht
  refine ⟨fun n => K n ∪ L n, fun n => (compactK n).union (compactL n), ?_⟩
  rw [iUnion_union_distrib, coversK, coversL]

/-- The literal fixed-time contact boundary is closed, including the
equal-label terms present in its definition. No positive-diameter
hypothesis is needed for closedness. -/
theorem isClosed_configurationContactBoundary (d N : ℕ) (epsilon : ℝ) :
    IsClosed (configurationContactBoundary d N epsilon) := by
  have carrier : configurationContactBoundary d N epsilon =
      ⋃ i : Fin N, ⋃ j : Fin N,
        {Z : Boltzmann.Configuration d N |
          dist (Boltzmann.position (Z i)) (Boltzmann.position (Z j)) = epsilon} := by
    ext Z
    simp only [configurationContactBoundary, mem_ofPred_eq, mem_iUnion]
  rw [carrier]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_eq _ continuous_const
  unfold Boltzmann.position
  fun_prop

/-- The actual multiple-contact initial set is sigma-compact. Both
contact equations share one real time, and the exact distinctness and
unordered-pair inequality gates are preserved. -/
theorem isSigmaCompact_linearMultipleContactInitialSet
    (d N : ℕ) (epsilon : ℝ) :
    IsSigmaCompact (linearMultipleContactInitialSet d N epsilon) := by
  have carrier : linearMultipleContactInitialSet d N epsilon =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ k : Fin N, ⋃ l : Fin N,
        {Z : Boltzmann.Configuration d N | i ≠ j ∧ k ≠ l ∧
          ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧ ∃ t : ℝ,
            LinearContactAt epsilon (Z i) (Z j) t ∧
              LinearContactAt epsilon (Z k) (Z l) t} := by
    ext Z
    simp only [linearMultipleContactInitialSet, mem_ofPred_eq, mem_iUnion]
  rw [carrier]
  apply isSigmaCompact_iUnion
  intro i
  apply isSigmaCompact_iUnion
  intro j
  apply isSigmaCompact_iUnion
  intro k
  apply isSigmaCompact_iUnion
  intro l
  by_cases valid : i ≠ j ∧ k ≠ l ∧
      ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))
  · have piece : {Z : Boltzmann.Configuration d N | i ≠ j ∧ k ≠ l ∧
          ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧ ∃ t : ℝ,
            LinearContactAt epsilon (Z i) (Z j) t ∧
              LinearContactAt epsilon (Z k) (Z l) t} =
        {Z : Boltzmann.Configuration d N | ∃ t : ℝ,
          LinearContactAt epsilon (Z i) (Z j) t ∧
            LinearContactAt epsilon (Z k) (Z l) t} := by
      ext Z
      exact ⟨fun member => member.2.2.2,
        fun member => ⟨valid.1, valid.2.1, valid.2.2, member⟩⟩
    rw [piece]
    apply isSigmaCompact_setOf_exists_real_of_isClosed
    unfold LinearContactAt Boltzmann.Kinetic.freeTransport
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      fun_prop
    · apply isClosed_eq _ continuous_const
      fun_prop
  · have empty : {Z : Boltzmann.Configuration d N | i ≠ j ∧ k ≠ l ∧
          ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧ ∃ t : ℝ,
            LinearContactAt epsilon (Z i) (Z j) t ∧
              LinearContactAt epsilon (Z k) (Z l) t} = ∅ := by
      ext Z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun member => valid ⟨member.1, member.2.1, member.2.2.1⟩
    rw [empty]
    exact isSigmaCompact_empty

/-- The actual grazing initial set is sigma-compact. The proof projects
the simultaneous norm and tangency equations at their genuine common
real time, including stationary relative velocities when they satisfy
those equations; no discriminant-envelope equality is assumed. -/
theorem isSigmaCompact_linearGrazingInitialSet
    (d N : ℕ) (epsilon : ℝ) :
    IsSigmaCompact (linearGrazingInitialSet d N epsilon) := by
  have carrier : linearGrazingInitialSet d N epsilon =
      ⋃ i : Fin N, ⋃ j : Fin N,
        {Z : Boltzmann.Configuration d N | i ≠ j ∧ ∃ t : ℝ,
          ‖((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2)‖ = epsilon ∧
            inner ℝ (((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2))
              ((Z i).2 - (Z j).2) = 0} := by
    ext Z
    simp only [linearGrazingInitialSet, mem_ofPred_eq, mem_iUnion]
  rw [carrier]
  apply isSigmaCompact_iUnion
  intro i
  apply isSigmaCompact_iUnion
  intro j
  by_cases distinct : i ≠ j
  · have piece : {Z : Boltzmann.Configuration d N | i ≠ j ∧ ∃ t : ℝ,
          ‖((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2)‖ = epsilon ∧
            inner ℝ (((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2))
              ((Z i).2 - (Z j).2) = 0} =
        {Z : Boltzmann.Configuration d N | ∃ t : ℝ,
          ‖((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2)‖ = epsilon ∧
            inner ℝ (((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2))
              ((Z i).2 - (Z j).2) = 0} := by
      ext Z
      exact ⟨fun member => member.2, fun member => ⟨distinct, member⟩⟩
    rw [piece]
    apply isSigmaCompact_setOf_exists_real_of_isClosed
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      fun_prop
    · apply isClosed_eq _ continuous_const
      fun_prop
  · have empty : {Z : Boltzmann.Configuration d N | i ≠ j ∧ ∃ t : ℝ,
          ‖((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2)‖ = epsilon ∧
            inner ℝ (((Z i).1 - (Z j).1) + t • ((Z i).2 - (Z j).2))
              ((Z i).2 - (Z j).2) = 0} = ∅ := by
      ext Z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun member => distinct member.1
    rw [empty]
    exact isSigmaCompact_empty

/-- Alexander's exact common linear first-event bad set is sigma-compact
in the finite Euclidean configuration space. This is a topological
statement for every real diameter, independent of its positive-diameter
nullity theorem and of any later trajectory construction. -/
theorem isSigmaCompact_alexanderLinearExceptionalSet
    (d N : ℕ) (epsilon : ℝ) :
    IsSigmaCompact (alexanderLinearExceptionalSet d N epsilon) := by
  have boundary : IsSigmaCompact (configurationContactBoundary d N epsilon) :=
    isSigmaCompact_univ.of_isClosed_subset
      (isClosed_configurationContactBoundary d N epsilon) (subset_univ _)
  unfold alexanderLinearExceptionalSet
  exact sigmaCompact_union
    (sigmaCompact_union boundary (isSigmaCompact_linearMultipleContactInitialSet d N epsilon))
    (isSigmaCompact_linearGrazingInitialSet d N epsilon)

end

end Boltzmann.HardSphere
