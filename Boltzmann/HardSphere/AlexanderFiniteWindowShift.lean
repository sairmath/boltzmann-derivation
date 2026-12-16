module

public import Boltzmann.HardSphere.AlexanderFiniteWindowEvaluationTopology

/-!
# The actual whole-domain finite-time partial shift

The proved open embedding of the whole literal finite-window domain
produces one actual partial homeomorphism on the unchanged quotient.
Its source is exactly that domain and its target is exactly the image
of the actual evaluation. An actual domain point supplies nonemptiness
only for the total off-carrier extensions; the physical values are the
same unique finite-time evaluations throughout the whole source.

All source points have literal original witnesses, including those
outside the global invariant carrier. The stationary-complement global
representative is not used as their physical evaluation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology
open scoped NNReal

/-- The actual partial shift whose source is the WHOLE finite-window
domain. The displayed domain point supplies only the nonemptiness needed
for total off-source functions, not a realization or inverse certificate. -/
def alexanderFiniteWindowShift
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε) := by
  letI : Nonempty (alexanderOrdinaryFiniteWindowDomain d N hε T) := ⟨witness⟩
  letI : Nonempty (AlexanderCollisionQuotient d N ε hε) := ⟨witness.1⟩
  let inclusion : OpenPartialHomeomorph (alexanderOrdinaryFiniteWindowDomain d N hε T)
      (AlexanderCollisionQuotient d N ε hε) :=
    (isOpen_alexanderOrdinaryFiniteWindowDomain hε T).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : alexanderOrdinaryFiniteWindowDomain d N hε T →
        AlexanderCollisionQuotient d N ε hε)
  exact (inclusion.lift_openEmbedding (isOpenEmbedding_alexanderFiniteWindowEvaluation hd hε T s time)).symm

/-- The exact whole physical source is unchanged; it is not the
particular local chart selected at the nonemptiness witness. -/
theorem alexanderFiniteWindowShift_source
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    (alexanderFiniteWindowShift hd hε T s time witness).source =
      alexanderOrdinaryFiniteWindowDomain d N hε T := by
  simp only [alexanderFiniteWindowShift, OpenPartialHomeomorph.symm_source,
    OpenPartialHomeomorph.lift_openEmbedding_target, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- The target is precisely the full actual finite-time image, not
the entire quotient or an assumed invariant finite-window carrier. -/
theorem alexanderFiniteWindowShift_target
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    (alexanderFiniteWindowShift hd hε T s time witness).target =
      range (alexanderFiniteWindowEvaluation hd hε T s time) := by
  simp only [alexanderFiniteWindowShift, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.lift_openEmbedding_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    image_univ]

/-- The genuine inverse on an actual evaluated point recovers its
literal original quotient input. -/
theorem alexanderFiniteWindowShift_symm_apply_evaluation
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness q : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    (alexanderFiniteWindowShift hd hε T s time witness).symm
      (alexanderFiniteWindowEvaluation hd hε T s time q) = q.1 := by
  simp only [alexanderFiniteWindowShift, OpenPartialHomeomorph.symm_symm,
    OpenPartialHomeomorph.lift_openEmbedding_apply, IsOpenEmbedding.toOpenPartialHomeomorph_apply]

/-- Throughout the whole actual source the partial shift is exactly
the single physical finite-time evaluation, not a null-modified substitute. -/
theorem alexanderFiniteWindowShift_apply
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness q : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    alexanderFiniteWindowShift hd hε T s time witness q.1 =
      alexanderFiniteWindowEvaluation hd hε T s time q := by
  have target : alexanderFiniteWindowEvaluation hd hε T s time q ∈
      (alexanderFiniteWindowShift hd hε T s time witness).target := by
    rw [alexanderFiniteWindowShift_target]
    exact ⟨q, rfl⟩
  have inverse := (alexanderFiniteWindowShift hd hε T s time witness).right_inv target
  rw [alexanderFiniteWindowShift_symm_apply_evaluation] at inverse
  exact inverse

/-- The ONE full-domain shift has a literal original witness at
every actual source point, including points without a global original. -/
theorem originalIntervalTransition_alexanderFiniteWindowShift
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    OriginalIntervalTransition hε 0 s (alexanderFiniteWindowShift hd hε T s time witness) := by
  intro q source
  rw [alexanderFiniteWindowShift_source] at source
  let r : alexanderOrdinaryFiniteWindowDomain d N hε T := ⟨q, source⟩
  rw [alexanderFiniteWindowShift_apply hd hε T s time witness r]
  exact (originalIntervalTransition_alexanderFiniteWindowSelectedMap hd hε T s time r)
    q (mem_alexanderFiniteWindowSelectedMap_source hd hε T s time r)

end Boltzmann.HardSphere
