module

public import Boltzmann.Molecule.Definition818ActualProfileCutTree
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile
public import Boltzmann.Molecule.Definition73ScaledProfileIntegrable
public import Boltzmann.Molecule.Definition73WholeDomainInnerCutoff

/-!
# The common regularization limit of an actual arbitrary finite cut tree

The independently constructed actual cut-tree kernel uses the same local
profile at every literal original atom, transported through each true
output carrier. Its proved kernel identity transfers the existing full
original compact-source convergence to the WHOLE finite tree. No leafwise
singular limit or exchange of nested limits is needed or asserted.

The original full-source, positive dimension/epsilon and continuous
compact real test assumptions remain those of the existing convergence
theorem. The exact original whole time domain is recovered by first taking
the common scale limit at each inner cutoff and then removing that cutoff.
Output fullness, source-identification and inner-measurability assumptions
are not added. Native mixed-fixed singular contraction is still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTreeCompactLimit

open Classical MeasureTheory Filter ProbabilityTheory
open FixedProfileFluxKernel ActualProfileCutTree
open scoped ENNReal Topology

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (d : ℕ)

private theorem canonicalMeasurable (scale : ℝ) :
    ∀ atom : data.incidence.Atom, Measurable
      (definition73ScaledLocalResidualProfiles
        (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale atom) := by
  intro atom
  change Measurable (fun residual : Definition73LocalPhaseTimeOutput d =>
    ENNReal.ofReal (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
      definition73CanonicalLocalResidualProfile d (scale • residual)))
  apply Measurable.ennreal_ofReal
  exact (continuous_const.mul
    ((continuous_definition73CanonicalLocalResidualProfile d).comp
      (continuous_const_smul scale))).measurable

private theorem fullGlue (full : data.incidence.IsFull)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) =
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input := by
  exact Prod.ext (congrArg
    (fun chart : Definition73StarPhaseConfiguration d data.incidence ≃ᵐ
      Definition73AllEdgePhaseConfiguration d data.incidence => chart input.1)
    (definition73StarPhaseFixedFiber_full_coherence full d fixed)) rfl

private theorem canonicalTreeIntegral_eq
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon scale : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ) :
    (∫ input, Q input ∂profileKernel tree d presentations epsilon
      (definition73ScaledLocalResidualProfiles
        (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale) fixed) =
      ∫ input, Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles
            (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale)
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)).toReal
        ∂definition73RealAssociatedLebesgueVolume d data.incidence := by
  let profiles := definition73ScaledLocalResidualProfiles
    (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale
  have measurableProfiles : ∀ atom, Measurable (profiles atom) := canonicalMeasurable d scale
  have finiteProfiles : ∀ atom point, profiles atom point ≠ ∞ :=
    fun _ _ => ENNReal.ofReal_ne_top
  rw [profileKernel_eq tree d allC presentations epsilon profiles measurableProfiles finiteProfiles,
    fixedProfileFluxKernel, Kernel.withDensity_apply _
      (measurable_fixedProfileFluxDensity presentations epsilon profiles measurableProfiles)]
  simp only [Kernel.const_apply]
  have measurableDensity : Measurable
      (fixedProfileFluxDensity presentations epsilon profiles fixed) := by
    apply (measurable_definition73AllEdgeProfileFluxProduct
      presentations epsilon profiles measurableProfiles).comp
    exact ((definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fixedProfileFluxDensity presentations epsilon profiles fixed) measurableDensity
    (Filter.Eventually.of_forall (fun input => lt_top_iff_ne_top.mpr
      (fixedProfileFluxDensity_ne_top presentations epsilon profiles finiteProfiles fixed input))) Q]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input => by
    dsimp only [fixedProfileFluxDensity]
    rw [fullGlue d full fixed input]
    exact mul_comm _ _

/-- Every actual finite tree of ordinary-profile cuts has the ORIGINAL
normalized full regular compact-test limit, using one common scale. -/
theorem tendsto_profileKernel_canonical_normalized_full_compact
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (schedule : data.incidence.Definition73AtomLinearization)
    (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    Tendsto (fun scale : ℝ => definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ input, Q input ∂profileKernel tree d presentations epsilon
        (definition73ScaledLocalResidualProfiles
          (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale) fixed)
      atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
        presentations epsilon Q)) := by
  have original := (tendsto_integral_definition73ScaledProfileFluxProduct_compact
    schedule full wellFormed.linePathWellFormed presentations hd positive Q continuousQ compactQ
    (fun _ => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)).const_mul
      (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  apply original.congr'
  exact Filter.Eventually.of_forall fun scale =>
    congrArg (fun value : ℝ => definition73AssociatedEpsilonFactor d data.incidence epsilon * value)
      (canonicalTreeIntegral_eq tree d allC full presentations epsilon scale fixed Q).symm

/-- The SAME original whole strict domain survives an arbitrary actual
finite cut tree. Scale first, then cutoff: no boundary-nullity, independent
output-domain, leafwise limit or native singular composition premise. -/
theorem exists_profileKernel_canonical_wholeDomain_iteratedLimit
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (schedule : data.incidence.Definition73AtomLinearization)
    (full : data.incidence.IsFull)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (tau : PositiveLayerWidth)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    ∃ values : ℕ → ℝ,
      (∀ n, Tendsto (fun scale : ℝ =>
        definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ input, (definition73WholeRealDomainCutoff data.layers tau n input.2 * Q input)
            ∂profileKernel tree d presentations epsilon
              (definition73ScaledLocalResidualProfiles
                (fun _ : data.incidence.Atom => definition73CanonicalLocalResidualProfile d) scale) fixed)
        atTop (𝓝 (values n))) ∧
      Tendsto values atTop (𝓝 (schedule.definition73FullRegularAssociatedIntegral
        full wellFormed.linePathWellFormed presentations epsilon
        ((Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau).indicator Q))) := by
  refine ⟨fun n => schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
    presentations epsilon (fun input => definition73WholeRealDomainCutoff data.layers tau n input.2 * Q input),
    ?_, ?_⟩
  · intro n
    have regular := continuous_hasCompactSupport_definition73WholeRealDomainCutoff_test
      data.layers tau Q continuousQ compactQ n
    exact tendsto_profileKernel_canonical_normalized_full_compact tree d allC schedule full
      presentations hd positive fixed _ regular.1 regular.2
  · unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
    exact (tendsto_integral_definition73WholeRealDomainCutoff_fullRegular schedule full
      wellFormed.linePathWellFormed presentations epsilon data.layers tau Q continuousQ compactQ).const_mul
        (definition73AssociatedEpsilonFactor d data.incidence epsilon)

end

end Boltzmann.Molecule.ActualProfileCutTreeCompactLimit
