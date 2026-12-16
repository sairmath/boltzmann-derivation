module

public import Boltzmann.Molecule.OriginalNonserialCCTimeDomainBoundary
public import Boltzmann.Molecule.Definition73NonfullSharpDomainProfileLimit

/-!
# The original nonserial sharp-domain profile limit


Locked Definition 7.3/Remark 7.4, printed 64--65, and Proposition 9.3(2),
Case 3, printed 81--82. The bond is literally F.bottom1 = G.top0, with
all original fixed parameters and signed clocks retained in the nonfull
joint carrier. Actual unwindowed boundary nullity is derived internally;
it is not an input and does not follow from a D-restricted tie assertion.

The original nonnegative compact unit-mass profiles share one scale.
The positive and signed continuous compact tests keep the literal sharp-D
indicator on BOTH sides. No collision kind, fixed-end shape, whole33A,
regularity, seven-edge count, source law, L1 or nullity premise is added.
This is a joint regular-source limit, not a physical Delta identity or a
pointwise profile limit at every prescribed fixed tuple.

C1376 reuses the already proved diagonal_any_slots, exported without changing
its statement or proof; this draft does not edit that source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCSharpDomainProfileLimit

open Classical MeasureTheory Filter Set NonfullFixedCoordinateTransfer
open scoped Topology

noncomputable section

/-- The nonnegative SAME joint test converges with its original strict-D
indicator, after deriving actual nonserial source-boundary nullity. -/
theorem tendsto_nonnegative_compact_sharp_domain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input)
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
  have boundary := OriginalNonserialCCTimeDomainBoundary.nonfull_time_frontier_preimage_eq_zero
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule tau hd he
  exact NonfullSharpDomainProfileLimit.tendsto_nonnegative_compact_sharp_domain_of_boundary_null
    schedule wellFormed.linePathWellFormed presentations data.layers tau hd he boundary
    Q continuousQ compactQ nonnegativeQ profiles nonnegative compactProfiles unitMass

/-- The SAME signed continuous compact joint test has the same single-scale
sharp-domain limit, with no supplied source or approximant integrability. -/
theorem tendsto_compact_sharp_domain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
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
  have boundary := OriginalNonserialCCTimeDomainBoundary.nonfull_time_frontier_preimage_eq_zero
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule tau hd he
  exact NonfullSharpDomainProfileLimit.tendsto_compact_sharp_domain_of_boundary_null
    schedule wellFormed.linePathWellFormed presentations data.layers tau hd he boundary
    Q continuousQ compactQ profiles nonnegative compactProfiles unitMass

end

end Boltzmann.Molecule.OriginalNonserialCCSharpDomainProfileLimit
