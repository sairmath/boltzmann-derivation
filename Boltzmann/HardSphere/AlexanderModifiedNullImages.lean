module

public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers
public import Boltzmann.HardSphere.AlexanderOriginalZeroChart

/-!
# Actual modified flows send null sets to null sets

The physical rational-word representation also controls null IMAGES.
Each word is differentiable on its actual chronological domain, so the
finite-dimensional Haar null-image theorem applies there. A countable
cover then controls the selected physical flow, even without measurable
selection of words. The stationary exceptional fallback is kept explicit.

As a consequence the signed all-preimage operator respects almost-everywhere
equality of its INPUT functions. This is not an integral-preservation
theorem, or a claim that arbitrary governing properties are measurable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open BFK.PhysicalFiniteTrajectory
open scoped NNReal

/-- Each concrete rational branch is differentiable on its actual local
source. The free-flight branch has the whole configuration carrier. -/
theorem differentiableOn_alexanderConcreteBranch {d N : ℕ}
    (ε : ℝ) (b : AlexanderCollisionChoice N) (q : ℚ) :
    DifferentiableOn ℝ (alexanderConcreteBranch (d := d) ε b q)
      (alexanderConcreteBranchDomain ε b q) := by
  cases b with
  | none =>
      intro Z _
      exact (hasFDerivAt_configurationFreeTransport (q : ℝ) Z).differentiableAt.differentiableWithinAt
  | some p =>
      exact (contDiffOn_oneCollisionBranch ε (q : ℝ) p.1.1 p.1.2).differentiableOn (by simp)

/-- Differentiability of the genuine chronological word on the domain
which tests each later branch at its actual preceding endpoint. -/
theorem differentiableOn_alexanderConcreteWord {d N : ℕ}
    (ε : ℝ) (w : AlexanderRationalWord (AlexanderCollisionChoice N)) :
    DifferentiableOn ℝ (alexanderRationalWordMap (alexanderConcreteBranch (d := d) ε) w)
      (alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
        (alexanderConcreteBranch ε) w) := by
  induction w with
  | nil => exact differentiable_id.differentiableOn
  | cons a w ih =>
      exact ih.comp ((differentiableOn_alexanderConcreteBranch ε a.1 a.2).mono
        Set.inter_subset_left) (fun _ hx => hx.2)

/-- A genuine physical word maps every null subset of its local source
to a null set. No measurability of the subset or selected word is assumed. -/
theorem volume_alexanderConcreteWord_image_inter_of_null
    {d N : ℕ} (ε : ℝ) (w : AlexanderRationalWord (AlexanderCollisionChoice N))
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume (alexanderRationalWordMap (alexanderConcreteBranch ε) w ''
      (alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
        (alexanderConcreteBranch ε) w ∩ bad)) = 0 := by
  letI := configurationVolume_isAddHaarMeasure d N
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((differentiableOn_alexanderConcreteWord ε w).mono Set.inter_subset_left)
    (measure_mono_null Set.inter_subset_right bad_null)

/-- Every fixed-time constructed modified flow sends every null set to
a null set. This is for its SAME pointwise representative, including the
stationary exceptional extension, and does not presume gate measurability. -/
theorem volume_image_alexanderModifiedFlow_of_null
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (t : ℝ≥0)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume ((alexanderModifiedDynamicsRegularRealization hd hε Pro).flowMap t '' bad) = 0 := by
  letI := configurationVolume_isAddHaarMeasure d N
  cases N with
  | zero =>
      have he : (alexanderModifiedDynamicsRegularRealization hd hε Pro).flowMap t = id := by
        funext Z i
        exact Fin.elim0 i
      simpa only [he, Set.image_id] using bad_null
  | succ n =>
      let realization := alexanderModifiedDynamicsRegularRealization hd hε Pro
      let B := fun q : ℚ => fun w : AlexanderRationalWord (AlexanderCollisionChoice (n + 1)) =>
        configurationFreeTransport ((t : ℝ) - (q : ℝ)) ''
          (alexanderRationalWordMap (alexanderConcreteBranch ε) w ''
            (alexanderRationalWordDomain (alexanderConcreteBranchDomain ε)
              (alexanderConcreteBranch ε) w ∩ bad))
      have hB (q : ℚ) (w : AlexanderRationalWord (AlexanderCollisionChoice (n + 1))) :
          volume (B q w) = 0 := by
        apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
          (f := configurationFreeTransport ((t : ℝ) - (q : ℝ)))
        · intro Z _
          exact (hasFDerivAt_configurationFreeTransport _ Z).differentiableAt.differentiableWithinAt
        · exact volume_alexanderConcreteWord_image_inter_of_null ε w bad_null
      apply measure_mono_null (t := bad ∪ ⋃ q : ℚ, ⋃ w, B q w) ?_
        (measure_union_null bad_null (measure_iUnion_null fun q =>
          measure_iUnion_null fun w => hB q w))
      rintro W ⟨Z, hZ, rfl⟩
      by_cases exceptional : Z ∈ realization.exceptional
      · apply Or.inl
        change realization.flowMap t Z ∈ bad
        simpa only [ModifiedDynamicsRegularRealization.flowMap,
          ModifiedDynamicsRegularRealization.trajectory,
          ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional] using hZ
      · apply Or.inr
        let certificate := realization.certificate Z exceptional
        obtain ⟨p, hp⟩ := certificate.exists_physicalRealization_of_notMem_exceptional
          ⟨0, Nat.zero_lt_succ n⟩ exceptional
        obtain ⟨q, w, _, _, _, _, _, domain, value⟩ :=
          p.exists_finiteRationalRepresentation hε t
        have initial : p.rawTrajectory 0 = Z := by rw [hp]; exact certificate.initial
        have hflow : realization.flowMap t Z = p.rawTrajectory t := by
          change realization.extendTrajectory (fun initial _ => initial) Z t = _
          rw [realization.extendTrajectory_eq_certificate _ exceptional, hp]
        refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨w, ?_⟩⟩
        refine ⟨alexanderRationalWordMap (alexanderConcreteBranch ε) w Z,
          ⟨Z, ⟨by simpa only [initial] using domain, hZ⟩, rfl⟩, ?_⟩
        rw [initial] at value
        rw [← value, ← hflow]

/-- Changing the input function on a null set changes the constructed
modified signed fiber operator only on a null set. Actual null images,
not a formal declaration of an L1 operator, justify this representative law. -/
theorem alexanderModifiedFlowOperatorReal_ae_congr
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) (t : ℝ≥0)
    {f g : Boltzmann.Configuration d N → ℝ} (same : f =ᵐ[volume] g) :
    (alexanderModifiedDynamicsRegularRealization hd hε Pro).flowOperatorReal t f =ᵐ[volume]
      (alexanderModifiedDynamicsRegularRealization hd hε Pro).flowOperatorReal t g := by
  have bad_null : volume {Z | f Z ≠ g Z} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [same] with Z hZ
    exact not_not_intro hZ
  have image_null := volume_image_alexanderModifiedFlow_of_null hd hε Pro t bad_null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp image_null] with W outside
  apply tsum_congr
  intro Z
  by_contra different
  exact outside ⟨Z.1, different, Z.2⟩

end Boltzmann.HardSphere
