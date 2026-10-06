module

public import Boltzmann.HardSphere.AlexanderExtendedOutgoingRecognition
public import Boltzmann.HardSphere.AlexanderExtendedZeroVolume
public import Boltzmann.HardSphere.AlexanderOneCollisionJacobian

/-!
# The actual E-flow measure law on its one-collision open chronology

Actual trajectory recognition supplies the branch equality. The selected
branch's proved differential, determinant and inverse yield the exact
restricted image measure. We use the SAME invariant-domain E representative
as the signed semigroup, not the separately constructed modified flow.

The target is the geometric branch image of the FULL open domain. No
pointwise equality with an exceptional-modified raw image, global branch
partition, or global signed integral theorem is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual invariant E-flow has the recognized one-collision value
at every regular initial state in the genuine E chronology. -/
theorem alexanderExtendedInvariantFlowMap_eq_oneCollisionBranch_of_domain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε (T : ℝ) i j)
    (regular : Z ∉ (alexanderExtendedInvariantRegularRealization hd hε).exceptional) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowMap T Z =
      oneCollisionBranch ε (T : ℝ) i j Z := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  let certificate : ExtendedDynamicsCertificate ε Z := realization.certificate Z regular
  change realization.extendTrajectory (fun initial _ => initial) Z T = _
  rw [realization.extendTrajectory_eq_certificate _ regular]
  exact certificate.oneCollisionChronology_endpoint domain

/-- On the full open one-collision domain, the invariant raw E-flow
agrees almost everywhere with the actual geometric branch. -/
theorem ae_alexanderExtendedInvariantFlowMap_eq_oneCollisionBranch_on_domain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) (i j : Fin N) :
    (alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T =ᵐ[
      volume.restrict (extendedOneCollisionChronologyDomain ε (T : ℝ) i j)]
        oneCollisionBranch ε (T : ℝ) i j := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  have regular : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (extendedOneCollisionChronologyDomain ε (T : ℝ) i j),
      Z ∉ realization.exceptional :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null)
  filter_upwards [regular,
    ae_restrict_mem (isOpen_extendedOneCollisionChronologyDomain ε (T : ℝ) i j).measurableSet]
    with Z good domain
  exact alexanderExtendedInvariantFlowMap_eq_oneCollisionBranch_of_domain hd hε T domain good

/-- The SAME actual invariant E-flow is AE measurable on its entire
open one-collision chronology and sends its restricted volume to the
exact geometric branch-image measure. Injectivity and the unit Jacobian
are proved for the actual selected-pair map, not assumed of the flow. -/
theorem aemeasurable_map_alexanderExtendedInvariantFlowMap_oneCollisionDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    (i j : Fin N) (distinct : i ≠ j) :
    AEMeasurable ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T)
      (volume.restrict (extendedOneCollisionChronologyDomain ε (T : ℝ) i j)) ∧
      Measure.map ((alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T)
        (volume.restrict (extendedOneCollisionChronologyDomain ε (T : ℝ) i j)) =
        volume.restrict (oneCollisionBranch ε (T : ℝ) i j ''
          extendedOneCollisionChronologyDomain ε (T : ℝ) i j) := by
  letI := configurationVolume_isAddHaarMeasure d N
  have branch := aemeasurable_map_restrict_eq_image_of_unitJacobian
    (volume : Measure (Boltzmann.Configuration d N))
    (f := oneCollisionBranch ε (T : ℝ) i j)
    (L := fun Z => fderiv ℝ (oneCollisionBranch ε (T : ℝ) i j) Z)
    (isOpen_extendedOneCollisionChronologyDomain ε (T : ℝ) i j).measurableSet.nullMeasurableSet
    (fun Z domain => by
      have root := domain.2.2.2.1
      have smooth := ((contDiffOn_oneCollisionBranch ε (T : ℝ) i j) Z root).contDiffAt
        ((isOpen_oneCollisionDomain ε (T : ℝ) i j).mem_nhds root)
      exact (smooth.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    ((oneCollisionBranch_injOn hε i j distinct).mono (fun _ domain => domain.2.2.2.1))
    (fun Z domain => by
      change |LinearMap.det (fderiv ℝ (oneCollisionBranch ε (T : ℝ) i j) Z).toLinearMap| = 1
      rw [det_fderiv_oneCollisionBranch hε i j distinct Z domain.2.2.2.1]
      norm_num)
  have same := ae_alexanderExtendedInvariantFlowMap_eq_oneCollisionBranch_on_domain
    (N := N) hd hε T i j
  exact ⟨branch.1.congr same.symm, (Measure.map_congr same).trans branch.2⟩

end Boltzmann.HardSphere
