module

public import Boltzmann.Molecule.Definition73NonfullSharpDomainProfileLimit
public import Boltzmann.Molecule.Definition73NonfullSharpDomainCutoffLimits
public import Boltzmann.Molecule.Definition73TwoSidedIntegralLimitSqueeze
public import Boltzmann.Molecule.Definition93ActualThirtyThreeANonfullTimeBoundary
public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit

/-!
# The original sharp-D joint profile limit for actual whole33A



Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(1),
printed78--79. Original star/time variables and ALL fixed parameters stay
in the same joint test. Continuous lower and upper time cutoffs enclose
the literal strict-D indicator. Their profile limits are already proved;
actual original frontier nullity makes their source limits agree.
The two-index squeeze gives one profile-scale limit, not an exchange of
limits and not a probability normalization of the source.

This result keeps the nonnegative continuous compact test and original
nonnegative compact unit-mass profile scope. It does not identify an
arbitrary physical indicator, noncompact test or every prescribed fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASharpDomainProfileLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- A single common profile scale converges with the SAME sharp original
time domain and all original fixed parameters retained. -/
theorem tendsto_nonnegative_compact_sharp_domain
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
  have boundary := ActualThirtyThreeANonfullTimeBoundary.nonfull_time_frontier_preimage_eq_zero
    data wellFormed regular shape seven presentations schedule tau hd he
  exact NonfullSharpDomainProfileLimit.tendsto_nonnegative_compact_sharp_domain_of_boundary_null
    schedule wellFormed.linePathWellFormed presentations data.layers tau hd he boundary
    Q continuousQ compactQ nonnegativeQ profiles nonnegative compactProfiles unitMass

end

end Boltzmann.Molecule.ActualThirtyThreeASharpDomainProfileLimit
