module

public import Boltzmann.Molecule.Definition73NonfullSharpDomainProfileLimit
public import Boltzmann.Molecule.Definition93ActualThirtyThreeASharpDomainProfileLimit
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Signed compact sharp-domain profile limit on the original whole33A source



Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed 64--65,
and Proposition 9.3(1), printed 78--79. The nonnegative sharp-D joint limit
is applied to the positive and negative parts of the SAME signed test.
Both parts remain continuous and compactly supported. Actual-source L1
and ordinary-volume L1 of the positive-scale sharp approximants are
derived before integral subtraction. Their difference restores the exact
original Q, original time domain, profile scale and fixed coordinates.

No integrability, source-law, boundary-nullity or nonnegativity premise
is added for Q. The profiles retain their existing nonnegative compact
unit-mass scope. This is a joint regular-source limit, not a physical
Delta identity or a pointwise conditional law at every fixed parameter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASignedSharpDomainLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- Signed continuous compact joint tests converge at the SAME single
profile scale with the literal original strict-D indicator. -/
theorem tendsto_compact_sharp_domain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input,
        {input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence |
          input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (∫ input,
        {input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence |
          input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  have boundary := ActualThirtyThreeANonfullTimeBoundary.nonfull_time_frontier_preimage_eq_zero
    data wellFormed regular shape seven presentations schedule tau hd he
  exact NonfullSharpDomainProfileLimit.tendsto_compact_sharp_domain_of_boundary_null
    schedule wellFormed.linePathWellFormed presentations data.layers tau hd he boundary
    Q continuousQ compactQ profiles nonnegative compactProfiles unitMass

end

end Boltzmann.Molecule.ActualThirtyThreeASignedSharpDomainLimit
