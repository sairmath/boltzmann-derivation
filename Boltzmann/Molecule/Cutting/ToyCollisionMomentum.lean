module

public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Momentum of the original C/O serial rules and local kernels

Locked source: Definition 7.3(2), equations (7.3)--(7.4), printed page 64.
C uses the stated elastic scattering rule; O preserves both serial phases.
The negative-part incoming flux is a weight, not another C identity or
negative branch. Simultaneously exchanging the two serial branches does
not change their velocity sum.

Pointwise serial-output momentum holds for every diameter and time, before
contact or incoming assumptions. Kernel assertions concern exactly the
existing vector, flux-vector, and strict-incoming regular-contact kernels.
Their no-strict-contact zero branch is only the existing totalization; no
physical grazing-null or complete Delta_n assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- Both source atom kinds preserve the two serial velocities' sum. -/
theorem toy_definition73SerialOutput_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    (definition73SerialOutput kind epsilon p).1.2 +
      (definition73SerialOutput kind epsilon p).2.2 = p.2.1.2 + p.2.2.2 := by
  cases kind
  · exact HardSphere.postCollision_momentum _ _ _
  · rfl

/-- Exchanging the two output slots leaves the same conserved sum. This
is serial relabeling, not an additional collision branch. -/
theorem toy_definition73SerialOutput_swapped_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    (Prod.swap (definition73SerialOutput kind epsilon p)).1.2 +
      (Prod.swap (definition73SerialOutput kind epsilon p)).2.2 = p.2.1.2 + p.2.2.2 := by
  rw [show (Prod.swap (definition73SerialOutput kind epsilon p)).1.2 +
      (Prod.swap (definition73SerialOutput kind epsilon p)).2.2 =
      (definition73SerialOutput kind epsilon p).1.2 +
        (definition73SerialOutput kind epsilon p).2.2 from add_comm _ _]
  exact toy_definition73SerialOutput_momentum kind epsilon p

/-- The exact four C-atom vector residual equations of (7.3) imply momentum
conservation, independently of the scalar contact and incoming-flux factors. -/
theorem toy_definition73_collision_constraints_momentum {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d)
    (hconstraints :
      let w := definition73ContactNormal epsilon p
      let a := HardSphere.collisionCoefficient p.2.1.2 p.2.2.2 w
      q.1.1 - p.2.1.1 + p.1 • (q.1.2 - p.2.1.2) = 0 ∧
        q.2.1 - p.2.2.1 + p.1 • (q.2.2 - p.2.2.2) = 0 ∧
        q.1.2 - p.2.1.2 + a • w = 0 ∧ q.2.2 - p.2.2.2 - a • w = 0) :
    q.1.2 + q.2.2 = p.2.1.2 + p.2.2.2 := by
  rw [(definition73_collision_constraints_iff epsilon p q).mp hconstraints]
  exact toy_definition73SerialOutput_momentum .C epsilon p

/-- The exact O-atom identity constraints of (7.4) also preserve momentum. -/
theorem toy_definition73_overlap_constraints_momentum {d : ℕ} (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d)
    (hconstraints : q.1.1 - p.2.1.1 = 0 ∧ q.2.1 - p.2.2.1 = 0 ∧
      q.1.2 - p.2.1.2 = 0 ∧ q.2.2 - p.2.2.2 = 0) :
    q.1.2 + q.2.2 = p.2.1.2 + p.2.2.2 := by
  rw [(definition73_overlap_constraints_iff epsilon p q).mp hconstraints]
  exact toy_definition73SerialOutput_momentum .O epsilon p

/-- The actual vector-Dirac kernel is concentrated on momentum-conserving
outputs for each of the two source atom kinds. -/
theorem toy_definition73VectorDiracKernel_ae_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    ∀ᵐ q ∂definition73VectorDiracKernel kind epsilon p,
      q.1.2 + q.2.2 = p.2.1.2 + p.2.2.2 := by
  rw [definition73VectorDiracKernel, Kernel.deterministic_apply]
  simp only [ae_dirac_eq, Filter.eventually_pure]
  exact toy_definition73SerialOutput_momentum kind epsilon p

/-- Weighting by the exact negative-part flux does not introduce outputs
that fail momentum, including a zero-flux fiber. -/
theorem toy_definition73FluxVectorKernel_ae_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    ∀ᵐ q ∂definition73FluxVectorKernel kind epsilon p,
      q.1.2 + q.2.2 = p.2.1.2 + p.2.2.2 := by
  exact Measure.ae_smul_measure
    (toy_definition73VectorDiracKernel_ae_momentum kind epsilon p) _

/-- Actual topological support of the vector kernel obeys momentum. -/
theorem toy_definition73VectorDiracKernel_support_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d))
    {q : PhasePoint d × PhasePoint d}
    (hq : q ∈ (definition73VectorDiracKernel kind epsilon p).support) :
    q.1.2 + q.2.2 = p.2.1.2 + p.2.2.2 := by
  exact Measure.support_subset_of_isClosed
    (isClosed_eq (by fun_prop) continuous_const)
    (toy_definition73VectorDiracKernel_ae_momentum kind epsilon p) hq

/-- Actual topological support of the flux-vector kernel obeys momentum. -/
theorem toy_definition73FluxVectorKernel_support_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d))
    {q : PhasePoint d × PhasePoint d}
    (hq : q ∈ (definition73FluxVectorKernel kind epsilon p).support) :
    q.1.2 + q.2.2 = p.2.1.2 + p.2.2.2 := by
  exact Measure.support_subset_of_isClosed
    (isClosed_eq (by fun_prop) continuous_const)
    (toy_definition73FluxVectorKernel_ae_momentum kind epsilon p) hq

/-- The existing time-before-phase regular-contact kernel has momentum
almost everywhere, in both its actual-contact and totalized zero cases. -/
theorem toy_definition73RegularContactKernel_ae_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    ∀ᵐ q ∂definition73RegularContactKernel d kind (epsilon, z),
      q.2.1.2 + q.2.2.2 = z.1.2 + z.2.2 := by
  by_cases hcontact : ∃ t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    rw [definition73RegularContactKernel_eq_dirac kind z ht hc]
    simp only [ae_dirac_eq, Filter.eventually_pure]
    exact toy_definition73SerialOutput_momentum kind epsilon (t, z)
  · rw [definition73RegularContactKernel_eq_zero kind epsilon z hcontact]
    simp

/-- Actual topological support of this restricted regular-contact kernel
obeys momentum; no statement about unrepresented contact kinds is made. -/
theorem toy_definition73RegularContactKernel_support_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    {q : ℝ × (PhasePoint d × PhasePoint d)}
    (hq : q ∈ (definition73RegularContactKernel d kind (epsilon, z)).support) :
    q.2.1.2 + q.2.2.2 = z.1.2 + z.2.2 := by
  exact Measure.support_subset_of_isClosed
    (isClosed_eq (by fun_prop) continuous_const)
    (toy_definition73RegularContactKernel_ae_momentum kind epsilon z) hq

/-- The original phase-before-time representation has the same momentum
property, for C scattering and O identity alike. -/
theorem toy_definition73PhaseTimeRegularContactKernel_ae_momentum {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    ∀ᵐ q ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, z),
      q.1.1.2 + q.1.2.2 = z.1.2 + z.2.2 := by
  by_cases hcontact : ∃ t ∈ definition73IncomingTimes
      (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon
  · obtain ⟨t, ht, hc⟩ := hcontact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac kind z ht hc]
    simp only [ae_dirac_eq, Filter.eventually_pure]
    exact toy_definition73SerialOutput_momentum kind epsilon (t, z)
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero kind epsilon z hcontact]
    simp

/-- Momentum is a necessary condition for membership in the actual
phase-before-time local regular-contact support. -/
theorem toy_definition73PhaseTimeRegularContactKernel_support_momentum {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    {q : (PhasePoint d × PhasePoint d) × ℝ}
    (hq : q ∈ (definition73PhaseTimeRegularContactKernel d kind (epsilon, z)).support) :
    q.1.1.2 + q.1.2.2 = z.1.2 + z.2.2 := by
  exact Measure.support_subset_of_isClosed
    (isClosed_eq (by fun_prop) continuous_const)
    (toy_definition73PhaseTimeRegularContactKernel_ae_momentum kind epsilon z) hq

/-- The same local kernel assigns zero measure to the actual set of
momentum-violating outputs. This is not a statement about Q itself. -/
theorem toy_definition73PhaseTimeRegularContactKernel_momentum_violation_measure_zero
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z : PhasePoint d × PhasePoint d) :
    definition73PhaseTimeRegularContactKernel d kind (epsilon, z)
      {q | q.1.1.2 + q.1.2.2 ≠ z.1.2 + z.2.2} = 0 := by
  exact toy_definition73PhaseTimeRegularContactKernel_ae_momentum kind epsilon z

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-- A literal atom presentation in the existing local kernel support has
identical incoming and outgoing velocity sums on its actual edge slots. -/
theorem toy_phaseTimeRegularContactFiber_support_momentum {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (hreader : presentation.kernelOutputCoordinates reader ∈
      (presentation.phaseTimeRegularContactFiber (epsilon, reader.1)).support) :
    (presentation.outgoingPhasePair reader.1).1.2 +
      (presentation.outgoingPhasePair reader.1).2.2 =
        (presentation.incomingPhasePair reader.1).1.2 +
          (presentation.incomingPhasePair reader.1).2.2 := by
  exact toy_definition73PhaseTimeRegularContactKernel_support_momentum (M.atomKind atom)
    epsilon (presentation.incomingPhasePair reader.1) hreader

/-- Unequal actual velocity sums exclude the exact C/O serial rule at the
reader's original atom time. -/
theorem toy_ne_serialOutput_of_momentum_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (hne : (presentation.outgoingPhasePair reader.1).1.2 +
      (presentation.outgoingPhasePair reader.1).2.2 ≠
        (presentation.incomingPhasePair reader.1).1.2 +
          (presentation.incomingPhasePair reader.1).2.2) :
    presentation.outgoingPhasePair reader.1 ≠ definition73SerialOutput (M.atomKind atom)
      epsilon (reader.2 atom, presentation.incomingPhasePair reader.1) := by
  intro hserial
  apply hne
  rw [hserial]
  exact toy_definition73SerialOutput_momentum (M.atomKind atom) epsilon _

/-- Unequal actual velocity sums exclude membership in the existing local
regular-contact fiber's topological support. -/
theorem toy_notMem_phaseTimeRegularContactFiber_support_of_momentum_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M)
    (hne : (presentation.outgoingPhasePair reader.1).1.2 +
      (presentation.outgoingPhasePair reader.1).2.2 ≠
        (presentation.incomingPhasePair reader.1).1.2 +
          (presentation.incomingPhasePair reader.1).2.2) :
    presentation.kernelOutputCoordinates reader ∉
      (presentation.phaseTimeRegularContactFiber (epsilon, reader.1)).support := by
  intro hreader
  exact hne (presentation.toy_phaseTimeRegularContactFiber_support_momentum epsilon reader hreader)

end RawIncidence.Definition73AtomBranchPresentation

end
end Boltzmann.Molecule
