module

public import Boltzmann.Molecule.Definition73SharpDomainLiminf
public import Boltzmann.Molecule.Definition812CutProfileOrderedIntegral

/-!
# Sharp-domain lower bounds for actual canonical cut approximants

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. Complete source contexts were read. This is an
additive one-sided regular-approximation result, not a numbered closure.

The compact canonical profile is evaluated on the ORIGINAL full local
residual and printed negative-part flux. Actual source L1 and finiteness
of the ordinary kernel justify the real/lower-integral bridge. Inner
cutoffs lie below the SAME sharp-D test at every point, including boundary;
liminf monotonicity and regular-measure dominated convergence give the
one-sided sharp-domain lower bound WITHOUT exchanging limits or assuming
boundary nullity. The actual ordered cut formula preserves SAME Q, whole
original D, free-outer/fixed-inner order and outer-dependent fixed phases.

Scope: FULL source, positive spatial dimension and epsilon, nonnegative
continuous compact base test; unnormalized regular integral and ordinary
local profiles. No sharp-D convergence, arbitrary fixed-end singular
composition, general O-segment surgery, unrestricted Delta, Proposition
8.14, Sections 1--8 or Theorem 1 closure is asserted. Existing epsilon
normalizations are unchanged. See docs/SHARP_DOMAIN_LIMINF_C546.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

private theorem fullGlue {M : RawIncidence} {d : ℕ} (full : M.IsFull)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    (definition73GlueFixedPhase d M fixed input.1, input.2) =
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input := by
  have phases := congrArg
    (fun chart : Definition73StarPhaseConfiguration d M ≃ᵐ Definition73AllEdgePhaseConfiguration d M =>
      chart input.1)
    (definition73StarPhaseFixedFiber_full_coherence full d fixed)
  exact Prod.ext phases rfl

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

set_option maxHeartbeats 1000000 in
/-- The sharp-domain regular source integral is bounded by the liminf of
the ACTUAL free-outer/fixed-inner ordinary cut approximants. The SAME Q
and whole original D are evaluated through the actual inverse chart;
fixed-copy parameters depend on the outer free phases. This is an
unnormalized one-sided bound, not convergence or singular composition. -/
theorem integral_wholeDomain_le_liminf_toyCut_canonical_of_full_compact {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (layers : LayerData data.incidence) (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input) :
    let free := data.toyCutOutputBranchPresentationFamily wellFormed selection true presentations
    let fixed := data.toyCutOutputBranchPresentationFamily wellFormed selection false presentations
    let profiles := fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection false atom).val
    let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
    let sharpQ := (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q
    ENNReal.ofReal (∫ input, sharpQ input ∂schedule.definition73FullRegularAssociatedMeasure
      full wellFormed.linePathWellFormed presentations epsilon) ≤
      Filter.liminf (fun scale : ℝ =>
        ∫⁻ outer,
          definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
            (definition73GlueFixedPhase d Free
              (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2) *
            ∫⁻ inner, ENNReal.ofReal (sharpQ (chart.symm (outer, inner))) *
              definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                (definition73GlueFixedPhase d Fixed
                  (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed outer.1)
                  inner.1, inner.2)
              ∂definition73RealAssociatedLebesgueVolume d Fixed
          ∂definition73RealAssociatedLebesgueVolume d Free) atTop := by
  dsimp only
  have lower := integral_definition73WholeRealDomain_le_liminf_canonical
    schedule full wellFormed.linePathWellFormed presentations hd positive
    layers tau Q continuousQ compactQ nonnegativeQ
  refine lower.trans_eq (congrArg (fun f : ℝ → ℝ≥0∞ => Filter.liminf f atTop) ?_)
  funext scale
  have measurableDomain : MeasurableSet
      (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau :
        Set (Definition73RealAssociatedVariables d data.incidence)) :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableTest := ENNReal.continuous_ofReal.measurable.comp
    (continuousQ.measurable.indicator measurableDomain)
  have ordered := data.lintegral_toyCutOutput_profileFlux_ordered wellFormed selection d
    originalFixed presentations epsilon
    (definition73ScaledLocalResidualProfiles
      (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
    (measurable_definition73CanonicalScaledLocalResidualProfiles scale)
    (fun input => ENNReal.ofReal
      ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau).indicator Q input))
    measurableTest
  simpa only [fullGlue full] using ordered

end
end Boltzmann.Molecule.MoleculeData
