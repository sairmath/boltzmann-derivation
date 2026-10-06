module

public import Boltzmann.Molecule.ActualNormalThreeAngularPrefix
public import Boltzmann.Molecule.ActualNormalThreeNormalization
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# A finite actual normal-O prefix outside the existing native remainder

The prefix selects genuine normalThree constructors of the EXISTING
FreeSpine and may stop before any existing native subtree. The remainder
tree, spine and fullness proof below are obtained by the same geometric
recursion, not supplied with a source equality. The production native
measure theorem identifies this independently defined native bind word
with the actual remaining source used by the finite angular-prefix law.

The literal original Q_M indicator retains its full event and real-time
zero extension. The exact original epsilon factor times one surface scalar
per extracted node is displayed first, then proved equal to the actual
remaining factor. All anchors precede dimension, epsilon and the test;
each current anchor is read only after later states have been restored.
All signed clocks and empty ends remain in those complete states.

This is finite normal-O prefix coverage on an actual existing FreeSpine,
not arbitrary C/mixed-node angular extraction or all of equation (9.66).
There is no source, matching, normalization, L1 or finite-mass premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalPrefixNativeConsumer

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularPrefix ActualNormalThreeNormalization
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- The unchanged existing subtree at which extraction stops. -/
def remainderTree {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (chain : NormalPrefix spine) :
    CutTree (remainderData chain) (remainderWellFormed chain) :=
  match chain with
  | .stop _ => tree
  | .step _ _ _ _ next => remainderTree next

/-- The unchanged existing native spine of that subtree. -/
def remainderSpine {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree}
    (chain : NormalPrefix spine) : FreeSpine (remainderTree chain) :=
  match chain with
  | .stop rest => rest
  | .step _ _ _ _ next => remainderSpine next

/-- Fullness is constructed at each actual free output, including empty ends. -/
theorem remainderFull {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (chain : NormalPrefix spine) :
    data.IsFull → (remainderData chain).IsFull :=
  match chain with
  | .stop _ => fun full => full
  | .step deletion _ _ _ next => fun full =>
      remainderFull next (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full)

/-- The existing native bind word on the actual remaining tree. -/
def remainingNativeMeasure (chain : NormalPrefix spine) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence) :=
  nativeMeasure (remainderSpine chain) (remainderFull chain full) d epsilon

/-- A proved production source identity, not a matching hypothesis. -/
theorem remainingNativeMeasure_eq_remainingSource
    (chain : NormalPrefix spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    remainingNativeMeasure chain full d epsilon = remainingSource chain d epsilon := by
  exact nativeMeasure_eq_scheduledRegularJointMeasure
    (remainderSpine chain) (remainderFull chain full)
    (remainderWellFormed chain).parentAcyclic.definition73AtomLinearization
    (remainderWellFormed chain).definition73AtomBranchPresentationFamily d epsilon

/-- Every extracted angle is outside the actual native remaining operator.
The same complete original Q is applied after full prefix restoration. -/
def nativeAngularPairing (chain : NormalPrefix spine) (anchors : Anchors chain)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta, ∫⁻ state,
    fluxProduct chain d anchors epsilon state theta *
      Q (restorePrefix chain d anchors epsilon state theta)
      ∂remainingNativeMeasure chain full d epsilon ∂prefixAngularMeasure chain d

theorem nativeAngularPairing_eq_angularPairing
    (chain : NormalPrefix spine) (anchors : Anchors chain)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    nativeAngularPairing chain anchors full d epsilon Q =
      angularPairing chain anchors d epsilon Q := by
  unfold nativeAngularPairing angularPairing
  rw [remainingNativeMeasure_eq_remainingSource]

/-- Genuine producer for the finite actual prefix: one geometric anchor tuple
works for every full-root witness, dimension, positive epsilon and measurable
complete original test. Neither source equality nor native alignment is a premise. -/
theorem exists_native_eq_prefix_angular (chain : NormalPrefix spine) :
    ∃ anchors : Anchors chain, ∀ (full : data.IsFull) (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂nativeMeasure spine full d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain *
          nativeAngularPairing chain anchors full d epsilon Q := by
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  let presentations := wf.definition73AtomBranchPresentationFamily
  obtain ⟨anchors, angular⟩ :=
    exists_lintegral_original_eq_prefix_angular chain schedule presentations
  refine ⟨anchors, ?_⟩
  intro full d hd epsilon he Q hQ
  rw [nativeMeasure_eq_scheduledRegularJointMeasure spine full
    schedule presentations d epsilon, nativeAngularPairing_eq_angularPairing]
  exact angular d hd epsilon he Q hQ

/-- Accumulate the exact original normalization through the actual prefix.
This iterates the proved actual one-cut identity without a normalization oracle. -/
theorem ofReal_original_mul_prefix_surfaceScalar (chain : NormalPrefix spine)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (remainderData chain).incidence epsilon) := by
  induction chain with
  | stop _ => simp only [length, remainderData, pow_zero, mul_one]
  | @step source target deletion shape free rest next ih =>
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ (length next + 1) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (remainderData next).incidence epsilon)
      rw [pow_succ', ← mul_assoc,
        ofReal_original_mul_surfaceScalar deletion shape d he]
      exact ih

/-- SAME once-chosen prefix anchors and literal original Q_M 1_P. The first
equality displays the original epsilon factor with every extracted surface
scalar; the second uses the proved geometric normalization to collapse it.
No Q-measurability, source-equality, integrability or finite-mass premise is supplied. -/
theorem exists_literal_indicator_eq_prefix_native_angular
    (chain : NormalPrefix spine)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ anchors : Anchors chain, ∀ (d : ℕ), 0 < d →
      ∀ (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
      (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
      (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
      ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
      (event : Set (Definition73RealAssociatedVariables d data.incidence)),
      MeasurableSet event →
      let originalQ := event.indicator (fun input => ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
      let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
      (schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
          presentations epsilon originalQ =
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain) *
          nativeAngularPairing chain anchors hfull d epsilon allEdgeQ) ∧
      (schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
          presentations epsilon originalQ =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (remainderData chain).incidence epsilon) *
          nativeAngularPairing chain anchors hfull d epsilon allEdgeQ) := by
  obtain ⟨anchors, angular⟩ := exists_native_eq_prefix_angular chain
  refine ⟨anchors, ?_⟩
  intro d hd hfull lowest labels tau fA epsilon he initialLinks event hevent originalQ allEdgeQ
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          wf.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state ∂nativeMeasure spine hfull d epsilon := by
    rw [nativeMeasure_eq_scheduledRegularJointMeasure spine hfull
      schedule presentations d epsilon]
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      wf.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  have accumulated :
      schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
          presentations epsilon originalQ =
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain) *
          nativeAngularPairing chain anchors hfull d epsilon allEdgeQ := by
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ input, originalQ input
          ∂schedule.definition73FullRegularAssociatedMeasure hfull
            wf.linePathWellFormed presentations epsilon) = _
    rw [sourcePairing, angular hfull d hd epsilon he allEdgeQ allEdgeMeasurable,
      ← mul_assoc]
  refine ⟨accumulated, ?_⟩
  rw [accumulated, ofReal_original_mul_prefix_surfaceScalar chain d he]

end

end Boltzmann.Molecule.ActualNormalPrefixNativeConsumer
