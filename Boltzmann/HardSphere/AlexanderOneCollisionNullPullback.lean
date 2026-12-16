module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse
public import Boltzmann.HardSphere.AlexanderExceptionalSet
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Null-set transport through the actual one-collision branches

The smooth, explicitly proved inverse maps null sets to null sets. The
finite-dimensional differentiable-image theorem provides the required
countable local linear-approximation cover internally. Thus the actual
one-collision branch is nonsingular on its exact open domain, without any
volume-preservation or determinant premise.

The final declarations instantiate Alexander's rational-word exceptional-set
construction with these concrete branches and actual free transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped InnerProductSpace
open Boltzmann.Kinetic

noncomputable section

/-- The project's explicitly normalized product configuration volume is an
additive Haar measure, as required by the finite-dimensional null-image
theorem. -/
theorem configurationVolume_isAddHaarMeasure (d N : ℕ) :
    (volume : Measure (Boltzmann.Configuration d N)).IsAddHaarMeasure := by
  haveI : (volume : Measure (Boltzmann.PhasePoint d)).IsAddHaarMeasure := by
    rw [Boltzmann.phasePoint_volume_eq_prod]
    infer_instance
  rw [Boltzmann.configuration_volume_eq_pi]
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin N =>
    (volume : Measure (Boltzmann.PhasePoint d)))

/-- Exact carrier identity for a local branch preimage, using both actual
inverse identities and retaining the domain and inverse domain. -/
theorem oneCollisionBranch_preimage_eq_inverse_image {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j)
    (bad : Set (Boltzmann.Configuration d N)) :
    oneCollisionDomain epsilon t i j ∩ oneCollisionBranch epsilon t i j ⁻¹' bad =
      oneCollisionInverse epsilon t i j '' (oneCollisionInverseDomain epsilon t i j ∩ bad) := by
  apply Set.Subset.antisymm
  · rintro Z ⟨hZ, hbad⟩
    refine ⟨oneCollisionBranch epsilon t i j Z, ?_, ?_⟩
    · exact ⟨oneCollisionBranch_mapsTo_inverseDomain epsilon_pos i j distinct hZ, hbad⟩
    · exact oneCollisionInverse_leftInverse epsilon_pos i j distinct Z hZ
  · rintro Z ⟨Y, ⟨hY, hbad⟩, rfl⟩
    refine ⟨oneCollisionInverse_mapsTo_domain epsilon_pos i j distinct hY, ?_⟩
    change oneCollisionBranch epsilon t i j (oneCollisionInverse epsilon t i j Y) ∈ bad
    rwa [oneCollisionInverse_rightInverse epsilon_pos i j distinct Y hY]

/-- Actual branch null-set pullback, with no measurability assumption on the
null set and no measure-preserving branch premise. -/
theorem volume_oneCollisionBranch_preimage_inter_domain {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume (oneCollisionDomain epsilon t i j ∩ oneCollisionBranch epsilon t i j ⁻¹' bad) = 0 := by
  letI := configurationVolume_isAddHaarMeasure d N
  rw [oneCollisionBranch_preimage_eq_inverse_image epsilon_pos i j distinct]
  have hs : volume (oneCollisionInverseDomain epsilon t i j ∩ bad) = 0 :=
    measure_mono_null Set.inter_subset_right bad_null
  have hd : DifferentiableOn ℝ (oneCollisionInverse epsilon t i j)
      (oneCollisionInverseDomain epsilon t i j ∩ bad) :=
    ((contDiffOn_oneCollisionInverse epsilon t i j).differentiableOn (by simp)).mono
      Set.inter_subset_left
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hs

/-- The explicit total branch formula is Borel measurable, including outside
its physical domain where the total real division convention is used. -/
theorem measurable_oneCollisionBranch {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    Measurable (oneCollisionBranch (d := d) epsilon t i j) := by
  have ht : Measurable (oneCollisionTime (d := d) epsilon i j) := by
    unfold oneCollisionTime affineFirstCollisionTime affineCollisionDiscriminant
      oneCollisionRelativePosition oneCollisionRelativeVelocity
    fun_prop
  have hn : Measurable (oneCollisionNormal (d := d) epsilon i j) := by
    unfold oneCollisionNormal affineFirstCollisionNormal
    change Measurable (fun Z : Boltzmann.Configuration d N => epsilon⁻¹ •
      (oneCollisionRelativePosition i j Z + oneCollisionTime epsilon i j Z •
        oneCollisionRelativeVelocity i j Z))
    unfold oneCollisionRelativePosition oneCollisionRelativeVelocity
    fun_prop
  apply Measurable.of_eval
  intro k
  by_cases hki : k = i
  · simp only [oneCollisionBranch, ite_eq_left hki]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    fun_prop
  · by_cases hkj : k = j
    · simp only [oneCollisionBranch, ite_eq_right hki, ite_eq_left hkj]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      fun_prop
    · simp only [oneCollisionBranch, ite_eq_right hki, ite_eq_right hkj]
      unfold freeTransport
      fun_prop

/-- The actual one-collision branch satisfies the precise local
nonsingularity input of Alexander's rational-word construction. -/
theorem quasiMeasurePreserving_oneCollisionBranch {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j) :
    MeasureTheory.QuasiMeasurePreserving (oneCollisionBranch (d := d) epsilon t i j)
      (volume.restrict (oneCollisionDomain epsilon t i j)) volume := by
  have hm := measurable_oneCollisionBranch (d := d) epsilon t i j
  refine ⟨hm, Measure.AbsolutelyContinuous.mk ?_⟩
  intro bad hbad hnull
  rw [Measure.map_apply hm hbad, Measure.restrict_apply (hm hbad)]
  simpa only [Set.inter_comm] using
    volume_oneCollisionBranch_preimage_inter_domain epsilon_pos i j distinct hnull

/-- Actual free-flight and fixed-pair one-collision maps, indexed by the
paper's finite unordered pair carrier and rational elapsed times. -/
def alexanderConcreteBranch {d N : ℕ} (epsilon : ℝ) :
    AlexanderCollisionChoice N → ℚ → Boltzmann.Configuration d N → Boltzmann.Configuration d N
  | none, q => configurationFreeTransport (q : ℝ)
  | some p, q => oneCollisionBranch epsilon (q : ℝ) p.1.1 p.1.2

/-- The actual local domain attached to each rational branch choice. -/
def alexanderConcreteBranchDomain {d N : ℕ} (epsilon : ℝ) :
    AlexanderCollisionChoice N → ℚ → Set (Boltzmann.Configuration d N)
  | none, _ => Set.univ
  | some p, q => oneCollisionDomain epsilon (q : ℝ) p.1.1 p.1.2

/-- All concrete rational-time branches are locally nonsingular. -/
theorem quasiMeasurePreserving_alexanderConcreteBranch {d N : ℕ} {epsilon : ℝ}
    (epsilon_pos : 0 < epsilon) (b : AlexanderCollisionChoice N) (q : ℚ) :
    MeasureTheory.QuasiMeasurePreserving (alexanderConcreteBranch (d := d) epsilon b q)
      (volume.restrict (alexanderConcreteBranchDomain epsilon b q)) volume := by
  cases b with
  | none =>
      simpa [alexanderConcreteBranch, alexanderConcreteBranchDomain] using
        (measurePreserving_configurationFreeTransport (d := d) (N := N) (q : ℝ)).quasiMeasurePreserving
  | some p =>
      exact quasiMeasurePreserving_oneCollisionBranch epsilon_pos p.1.1 p.1.2 (ne_of_lt p.2)

/-- The rational-word exceptional set built from the actual one-collision
maps is null whenever its base first-event bad set is null. -/
theorem volume_alexanderConcreteLocalExceptionalSet {d N : ℕ} {epsilon : ℝ}
    (epsilon_pos : 0 < epsilon) {bad : Set (Boltzmann.Configuration d N)}
    (bad_null : volume bad = 0) :
    volume (alexanderLocalExceptionalSet (alexanderConcreteBranchDomain epsilon)
      (alexanderConcreteBranch epsilon) bad) = 0 :=
  measure_alexanderLocalExceptionalSet volume (alexanderConcreteBranchDomain epsilon)
    (alexanderConcreteBranch epsilon) (quasiMeasurePreserving_alexanderConcreteBranch epsilon_pos) bad_null

/-- One almost-everywhere statement simultaneously controls every defined
finite rational word of actual branches, including state-dependent choices. -/
theorem ae_all_alexanderConcreteWords_notMem {d N : ℕ} {epsilon : ℝ}
    (epsilon_pos : 0 < epsilon) {bad : Set (Boltzmann.Configuration d N)}
    (bad_null : volume bad = 0) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      ∀ w : AlexanderRationalWord (AlexanderCollisionChoice N),
        Z ∈ alexanderRationalWordDomain (alexanderConcreteBranchDomain epsilon)
          (alexanderConcreteBranch epsilon) w →
        alexanderRationalWordMap (alexanderConcreteBranch epsilon) w Z ∉ bad :=
  ae_all_alexanderLocalWords_notMem volume (alexanderConcreteBranchDomain epsilon)
    (alexanderConcreteBranch epsilon) (quasiMeasurePreserving_alexanderConcreteBranch epsilon_pos) bad_null

end

end Boltzmann.HardSphere
