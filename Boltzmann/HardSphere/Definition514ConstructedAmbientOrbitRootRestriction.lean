module

public import Boltzmann.HardSphere.Definition514ConstructedAmbientOrbitEndpoint

/-!
# The component root configurations induced by the ambient root configuration

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 5.16,
equations (5.58)-(5.60), printed page 52.

In (5.58)-(5.60) the component terms `IN^Pen_{M_ℓ(r),∅}(z_r)` and
`IN^Pen_{M'_ℓ,H_{ℓ-1}}(z_{H_ℓ})` are evaluated at the restrictions of the one
ambient root configuration `z_{Q_ℓ}`: the single component of the discarded
root `r` at `z_r`, the retained component at `z_{H_ℓ}`.  The constructed
ambient-orbit endpoint of equation (5.61) takes the component root
configurations as a separate argument, so its pointwise Penrose
compatibility premise is stated for arbitrary component root configurations,
where it need not hold.

This file defines the induced restriction and restates the endpoint and its
premise at it.  The realized single components carry the paper's normalized
root label set `[1]`, so the restriction places `z_r` at label `1`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-- The restriction of the ambient root configuration `z_Q` to each realized
component's root labels. -/
def definition514Equation561RootRestriction
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (z : Definition514RootLabelConfiguration d Q) :
    Definition514Equation561RealizedComponentRootConfigurations d realization
  | none => fun label ↦
      z ⟨label.1, rhs.classChoice.retainedRootLabels_subset
        (realization.retainedRootLabels_eq ▸ label.2)⟩
  | some root => fun _ ↦ z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩

/-- The retained component reads `z` on its own root labels. -/
theorem definition514Equation561RootRestriction_none
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (z : Definition514RootLabelConfiguration d Q)
    (label : {label : ℕ // label ∈ definition514Equation561RealizedComponentRootLabels
      realization none}) :
    definition514Equation561RootRestriction realization z none label =
      z ⟨label.1, rhs.classChoice.retainedRootLabels_subset
        (realization.retainedRootLabels_eq ▸ label.2)⟩ :=
  rfl

/-- The single component of a discarded root reads `z_r` at label `1`. -/
theorem definition514Equation561RootRestriction_some
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (label : {label : ℕ // label ∈ definition514Equation561RealizedComponentRootLabels
      realization (some root)}) :
    definition514Equation561RootRestriction realization z (some root) label =
      z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ :=
  rfl

/-- The pointwise Penrose compatibility of equation (5.61) at the induced
component root configurations: the paper's actual instance. -/
def Definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) : Prop :=
  Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
    reconstruction epsilon fA cumulant z
    (definition514Equation561RootRestriction realization z)

/-- **Equations (5.59)-(5.60) in the constructed endpoint, at the induced
root configurations.**  The ambient marked orbit average at `z_Q` is the
product of the component orbit averages at the restrictions of `z_Q`, under
the compatibility premise at those restrictions. -/
theorem definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq_rootRestriction
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (compatible :
      Definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot penrose
        reconstruction epsilon fA cumulant z) :
    definition514MarkedEquation542OrbitAverage penrose
        reconstruction.ambient epsilon fA cumulant z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant
        (definition514Equation561RootRestriction realization z part) :=
  definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq penrose
    epsilon fA cumulant z (definition514Equation561RootRestriction realization z)
    compatible

end

end Boltzmann.HardSphere
