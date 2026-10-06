module

public import Boltzmann.Molecule.Definition814AllCGeneralCutCompactLimit
public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff

/-!
# Actual general-cut regularization on the original whole strict domain

Locked arXiv:2408.07818v3, Definition 7.3, Proposition 8.14 and
Remark 8.15. For an arbitrary selected subset of an all-C full source,
the existing canonical residual profiles are evaluated on the ACTUAL
generalCutOutputData outputs with their exact copied fixed parameters.
The same original signed Q and the original whole strict time domain
remain inside the exact inverse output-star/time chart.

This uses the existing continuous inner cutoff of that original domain,
including every original layer and parent inequality. For each cutoff,
first take the profile scale to infinity in the WHOLE ordered normalized
cut integral; only afterwards remove the cutoff using the already proved
original-source dominated-convergence theorem. No analytic cutoff or
profile construction is duplicated.

The conclusion is an ordered TWO-stage limit for compact continuous real
Q, positive dimension and epsilon, and an original full all-C molecule.
It is not a sharp-domain single-scale limit, a limit exchange, an
individual mixed-fixed native fiber limit, unrestricted Delta, a physical
event identification, or all of Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllCGeneralCutWholeDomainLimit

open Classical MeasureTheory Set Filter
open AllCGeneralCutCompactLimit
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOutputNormalization
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal Topology

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- At each original continuous inner cutoff, the actual normalized cut
expression converges; the resulting source values then converge to the
original exact strict-domain functional. The two limits are ordered, not
exchanged, and no output-fiber convergence premise is supplied. -/
theorem exists_allC_generalCut_canonical_wholeDomain_iteratedLimit_of_full_compact {d : ℕ}
    (allC : ∀ atom : (M).Atom, (M).atomKind atom = .C)
    (schedule : (M).Definition73AtomLinearization) (full : (M).IsFull)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let whole := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false whole
    let profiles := fun _ : (M).Atom => definition73CanonicalLocalResidualProfile d
    let freeProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun scale atom => definition73ScaledLocalResidualProfiles profiles scale
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    ∃ values : ℕ → ℝ,
      (∀ n, Tendsto (fun scale : ℝ =>
        definition73AssociatedEpsilonFactor d Free epsilon *
          ∫ outer,
            (definition73AllEdgeProfileFluxProduct free epsilon (freeProfiles scale)
              (generalCutOutputParameterizedState data wellFormed selection d true
                (parameters outer) outer)).toReal *
              (definition73AssociatedEpsilonFactor d Fixed epsilon *
                ∫ inner,
                  (definition73WholeRealDomainCutoff data.layers tau n (chart.symm (outer, inner)).2 *
                    Q (chart.symm (outer, inner))) *
                    (definition73AllEdgeProfileFluxProduct fixed epsilon (fixedProfiles scale)
                      (generalCutOutputParameterizedState data wellFormed selection d false
                        (parameters outer) inner)).toReal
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
    exact tendsto_allC_generalCut_canonical_normalized_of_full_compact
      data wellFormed selection allC schedule full presentations hd positive originalFixed
      _ regular.1 regular.2
  · unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
    exact (tendsto_integral_definition73WholeRealDomainCutoff_fullRegular
      schedule full wellFormed.linePathWellFormed presentations epsilon data.layers tau
      Q continuousQ compactQ).const_mul (definition73AssociatedEpsilonFactor d M epsilon)

end

end Boltzmann.Molecule.AllCGeneralCutWholeDomainLimit
