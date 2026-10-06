module

public import Boltzmann.Molecule.Definition812CutCanonicalLimit
public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff

/-!
# Canonical profiles and the original whole-domain ordered cut limit

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.6),
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. The compact normalized profile is CONSTRUCTED in
the unchanged full local residual Lebesgue volume. Both cut outputs keep
their original integer epsilon factors in the free-outer/fixed-inner order.

Continuous inner cutoffs approximate the ORIGINAL open strict domain D,
including every layer and parent inequality, without assuming boundary
nullity. Compact original signed tests supply actual regular-source L1.
At each cutoff, the canonical normalized cut approximation converges;
only afterwards is the cutoff removed by dominated convergence.

This is explicitly an ORDERED TWO-stage limit in the inherited FULL-source
compact-test regular-measure scope. There is no exchange of limits, sharp-D
single-scale claim, arbitrary fixed-end singular composition, unrestricted
Delta, general O-segment surgery or Proposition 8.14 closure. SAME Q and
outer-dependent fixed parameters are retained. See docs/CANONICAL_CUT_DOMAIN_C545.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

set_option maxHeartbeats 1000000 in
/-- The original strict whole-domain regular functional is obtained by
an explicitly ORDERED two-stage limit of actual normalized cut integrals.
For each continuous inner cutoff of D, first take the residual-profile
scale to infinity; then remove that cutoff. Both limits are proved, with
the same original Q and D. No exchange or diagonal limit is asserted. -/
theorem exists_toyCut_canonical_wholeDomain_iteratedLimit_of_full_compact {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let free := data.toyCutOutputBranchPresentationFamily wellFormed selection true presentations
    let fixed := data.toyCutOutputBranchPresentationFamily wellFormed selection false presentations
    let profiles := fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (data.toyCutOutputAtoms wellFormed selection false atom).val
    let chart := data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d
    ∃ values : ℕ → ℝ,
      (∀ n, Tendsto (fun scale : ℝ =>
        definition73AssociatedEpsilonFactor d Free epsilon *
          ∫ outer,
            (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
              (definition73GlueFixedPhase d Free
                (data.toyCutFreeFixedParameters wellFormed selection d originalFixed) outer.1, outer.2)).toReal *
              (definition73AssociatedEpsilonFactor d Fixed epsilon *
                ∫ inner,
                  (definition73WholeRealDomainCutoff data.layers tau n (chart.symm (outer, inner)).2 *
                    Q (chart.symm (outer, inner))) *
                    (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                      (definition73GlueFixedPhase d Fixed
                        (data.toyCutRemainderFixedParameters wellFormed selection d originalFixed outer.1)
                        inner.1, inner.2)).toReal
                  ∂definition73RealAssociatedLebesgueVolume d Fixed)
            ∂definition73RealAssociatedLebesgueVolume d Free)
        atTop (𝓝 (values n))) ∧
      Tendsto values atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral
        full wellFormed.linePathWellFormed presentations epsilon
        ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau).indicator Q))) := by
  dsimp only
  refine ⟨fun n => schedule.definition73FullRegularAssociatedIntegral
    full wellFormed.linePathWellFormed presentations epsilon
      (fun input => definition73WholeRealDomainCutoff data.layers tau n input.2 * Q input), ?_, ?_⟩
  · intro n
    have regular := continuous_hasCompactSupport_definition73WholeRealDomainCutoff_test
      data.layers tau Q continuousQ compactQ n
    exact data.tendsto_toyCut_canonical_normalized_of_full_compact wellFormed selection
      schedule full presentations hd positive originalFixed _ regular.1 regular.2
  · unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
    exact (tendsto_integral_definition73WholeRealDomainCutoff_fullRegular
      schedule full wellFormed.linePathWellFormed presentations epsilon data.layers tau
      Q continuousQ compactQ).const_mul (definition73AssociatedEpsilonFactor d data.incidence epsilon)

end
end Boltzmann.Molecule.MoleculeData
