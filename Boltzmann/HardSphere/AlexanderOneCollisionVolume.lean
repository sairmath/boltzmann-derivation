module

public import Boltzmann.HardSphere.AlexanderOneCollisionJacobian
public import Boltzmann.HardSphere.AlexanderOneCollisionNullPullback

/-!
# Exact volume preservation of the actual one-collision branch

The finite-dimensional change-of-variables theorem is applied to the actual
smooth branch and its proved Jacobian, on the exact collision-time domain.
Its image is the actual time-reversed inverse domain. No volume-preservation
or determinant assumption is supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory

noncomputable section

/-- The genuine fixed-time one-collision map preserves the normalized
configuration volume between its actual open domain and inverse domain. -/
theorem measurePreserving_oneCollisionBranch {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (hij : i ≠ j) :
    MeasurePreserving (oneCollisionBranch (d := d) epsilon t i j)
      (volume.restrict (oneCollisionDomain epsilon t i j))
      (volume.restrict (oneCollisionInverseDomain epsilon t i j)) := by
  letI := configurationVolume_isAddHaarMeasure d N
  have hopen := isOpen_oneCollisionDomain (d := d) epsilon t i j
  have hderiv : ∀ Z ∈ oneCollisionDomain (d := d) epsilon t i j,
      HasFDerivWithinAt (oneCollisionBranch epsilon t i j)
        (fderiv ℝ (oneCollisionBranch epsilon t i j) Z)
        (oneCollisionDomain epsilon t i j) Z := by
    intro Z hZ
    have hf := (((contDiffOn_oneCollisionBranch epsilon t i j) Z hZ).contDiffAt
      (hopen.mem_nhds hZ)).differentiableAt (by simp)
    exact hf.hasFDerivAt.hasFDerivWithinAt
  have hchange := map_withDensity_abs_det_fderiv_eq_addHaar volume
    hopen.measurableSet.nullMeasurableSet hderiv
      (oneCollisionBranch_injOn hepsilon i j hij)
  have hdensity : (fun Z : Boltzmann.Configuration d N => ENNReal.ofReal
      |(fderiv ℝ (oneCollisionBranch epsilon t i j) Z).det|) =ᵐ[
        volume.restrict (oneCollisionDomain epsilon t i j)] 1 := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with Z hZ
    change ENNReal.ofReal |LinearMap.det
      (fderiv ℝ (oneCollisionBranch epsilon t i j) Z).toLinearMap| = 1
    rw [det_fderiv_oneCollisionBranch hepsilon i j hij Z hZ]
    norm_num
  rw [withDensity_congr_ae hdensity, withDensity_one,
    oneCollisionBranch_image_domain hepsilon i j hij] at hchange
  exact ⟨measurable_oneCollisionBranch epsilon t i j, hchange⟩

/-- The exact image carrier for a rational free-flight or selected-pair
collision branch. The free-flight branch is globally invertible. -/
def alexanderConcreteBranchInverseDomain {d N : ℕ} (epsilon : ℝ) :
    AlexanderCollisionChoice N → ℚ → Set (Boltzmann.Configuration d N)
  | none, _ => Set.univ
  | some p, q => oneCollisionInverseDomain epsilon (q : ℝ) p.1.1 p.1.2

/-- Every concrete rational branch preserves volume between its explicit
source and image carriers. These are the local maps used in Alexander's
countable rational-word construction. -/
theorem measurePreserving_alexanderConcreteBranch {d N : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (choice : AlexanderCollisionChoice N) (q : ℚ) :
    MeasurePreserving (alexanderConcreteBranch (d := d) epsilon choice q)
      (volume.restrict (alexanderConcreteBranchDomain epsilon choice q))
      (volume.restrict (alexanderConcreteBranchInverseDomain epsilon choice q)) := by
  cases choice with
  | none =>
    simpa only [alexanderConcreteBranch, alexanderConcreteBranchDomain,
      alexanderConcreteBranchInverseDomain, Measure.restrict_univ] using
      measurePreserving_configurationFreeTransport (d := d) (N := N) (q : ℝ)
  | some p =>
    exact measurePreserving_oneCollisionBranch hepsilon p.1.1 p.1.2 (ne_of_lt p.2)

end

end Boltzmann.HardSphere
