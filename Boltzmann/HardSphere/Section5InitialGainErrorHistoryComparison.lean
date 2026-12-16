module

public import Boltzmann.HardSphere.Section5InitialGainErrorPaperBound
public import Boltzmann.HardSphere.Section5InitialGainPaperHistoryGeometricReadback
public import Boltzmann.HardSphere.Section5FullErrorSourceJointGeometric

/-!
# The actual exceptional terminal consumes the corrected geometric history

The existing joint PAPER bound supplies the actual prior and its L1.
Here only the proven corrected prefix comparison is transported through
the same exceptional flow. Its existing product null-image theorem keeps
the lower history as frozen coordinates. No geometric L1 is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryComparison
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5InitialGainFullSourcePaperSum Section5InitialGainErrorPaperBound
open Section5InitialGainPaperHistoryGeometricReadback Section5FullErrorSourceJointGeometric
open Section5GeometricCSourceWeight Definition317ActualGeometricDynamics
open Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (H : Finset ℕ)
  (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  (source : FullSource parameters (prefixLayer two) H)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) source.1).Edge → InitialLinkBoundaryConvention)

private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule
private abbrev priorSequence := sequence (ell := prefixLayer two) (normalizedSections parameters) source.1
private abbrev factor := fun point : PhasePoint d => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|

/-- The existing corrected prefix history, without any added coordinates. -/
abbrev ErrorHistory := History (ell := prefixLayer two) source.1 d (ell.1 - 1) le_rfl

/-- The actual corrected geometric prefix at its original literal H. -/
def errorSourceGeometricPrior (input : LabelConfiguration d H × ErrorHistory two H source (d := d)) : ℝ :=
  geometricHistoryKernel (ell := prefixLayer two) source.1 source.2 positiveH hd positive tau fA boundary
    (ell.1 - 1) le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (priorSequence two H source) input.1, input.2)

/-- The same exceptional terminal acting on the corrected geometric prefix. -/
def errorSourceGeometricHistoryKernel (root : MoleculeRootConfiguration d (terminal retained).data)
    (paired : MoleculeNonrootConfiguration d (terminal retained).data × ErrorHistory two H source (d := d)) : ℝ :=
  associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
    geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
      (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
        (fun previous => errorSourceGeometricPrior two H positiveH source hd positive tau fA boundary
          (previous, paired.2)))
      (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))

private theorem terminal_preserving :
    MeasurePreserving (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
      (priorSequence two H source) (d := d)) := by
  let names : {label : ℕ // label ∈ (priorSequence two H source).roots (equation587TerminalRootIndex (prefixLayer two))} ≃
      {label : ℕ // label ∈ H} := Equiv.subtypeEquivRight (fun _ => by rw [(priorSequence two H source).terminalRoot_eq])
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ (priorSequence two H source).roots (equation587TerminalRootIndex (prefixLayer two))} => PhasePoint d) names.symm
  have read : (fun root => chart root) =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (priorSequence two H source) (d := d) := by
    funext root label
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : {label : ℕ // label ∈ (priorSequence two H source).roots (equation587TerminalRootIndex (prefixLayer two))} => PhasePoint d)
      root (names label)
    rw [Equiv.symm_apply_apply] at coordinate
    exact coordinate
  rw [← read]
  exact volume_measurePreserving_piCongrLeft
    (fun _ : {label : ℕ // label ∈ (priorSequence two H source).roots (equation587TerminalRootIndex (prefixLayer two))} => PhasePoint d)
    names.symm

private theorem prior_comparison :
    ∀ᵐ input : LabelConfiguration d H × ErrorHistory two H source (d := d) ∂volume,
      errorSourcePaperHistory source positiveH hd positive tau fA boundary input ≤
        errorSourceGeometricPrior two H positiveH source hd positive tau fA boundary input := by
  have original := ae_paperHistoryKernel_geometric_comparison
    (ell := prefixLayer two) source.1 source.2 positiveH hd positive tau fA boundary (ell.1 - 1) le_rfl
  have transport := (terminal_preserving two H source (d := d)).prod
    (MeasurePreserving.id (volume : Measure (ErrorHistory two H source (d := d))))
  exact transport.quasiMeasurePreserving.ae (original.mono (fun _ law => law.2))

private def previousRead (input : Configuration d (terminal retained).data.incidence.lineCount) :
    LabelConfiguration d H :=
  fun label => input ((((terminal retained).labels.linesLabeledByEquiv H included).symm label).1.val)

private theorem terminal_comparison :
    ∀ᵐ output : Configuration d (terminal retained).data.incidence.lineCount × ErrorHistory two H source (d := d) ∂volume,
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
          (fun previous => errorSourcePaperHistory source positiveH hd positive tau fA boundary
            (previous, output.2))) output.1 ≤
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
          (fun previous => errorSourceGeometricPrior two H positiveH source hd positive tau fA boundary
            (previous, output.2))) output.1 := by
  let R := ErrorHistory two H source (d := d)
  let paper := errorSourcePaperHistory source positiveH hd positive tau fA boundary
  let geometric := errorSourceGeometricPrior two H positiveH source hd positive tau fA boundary
  let flow := fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
    Identity.equivFin hd positive tau initial tau.1
  let support := geometricReductionSupport (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
  let good := fun input : Configuration d (terminal retained).data.incidence.lineCount × R =>
    paper (previousRead retained H included input.1, input.2) ≤
      geometric (previousRead retained H included input.1, input.2)
  have inputRead := MeasureTheory.QuasiMeasurePreserving.prodMap
    (fullErrorSourcePreviousRead_quasiMeasurePreserving (d := d) retained H included)
    (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure R))
  have inputGood := inputRead.ae (prior_comparison two H positiveH source hd positive tau fA boundary)
  have null : volume ((fun input : Configuration d (terminal retained).data.incidence.lineCount × R =>
      (flow input.1, input.2)) '' {input | ¬good input}) = 0 :=
    Section15StructuralEngine.Section5GeometricSourceNullImages.volume_selected_prod_image_of_null
      Identity.equivFin hd positive tau.1
      (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau)
      {input | ¬good input} (ae_iff.mp inputGood)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with output outside
  let Fiber := {initial : Configuration d (terminal retained).data.incidence.lineCount // flow initial = output.1}
  have valid (initial : Fiber) : good (initial.1, output.2) := by
    by_contra bad
    exact outside ⟨(initial.1, output.2), bad, Prod.ext initial.2 rfl⟩
  letI : Fintype Fiber := (finite_fiber_alexanderModifiedFlow hd positive
    (allOGeometricGoverning (fullErrorRetainedDeletion retained) Identity.equivFin tau) tau.1 output.1).fintype
  have flowEq : (fun initial => geometricAllOTrajectory (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau initial (associatedTransportTime (terminal retained).data tau.1)) = flow := by
    funext initial
    have timeEq : associatedTransportTime (terminal retained).data tau.1 = tau.1 :=
      definition57ExactAssociatedTransportTime_eq (fullErrorRetainedOneLayer retained) tau.1
    rw [geometricAllOTrajectory_eq, timeEq]
  change phaseFiberSumReal _ (support.indicator
      (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
        (fun previous => paper (previous, output.2)))) output.1 ≤
    phaseFiberSumReal _ (support.indicator
      (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
        (fun previous => geometric (previous, output.2)))) output.1
  rw [flowEq]
  change (∑' initial : Fiber, support.indicator
      (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
        (fun previous => paper (previous, output.2))) initial.1) ≤
    ∑' initial : Fiber, support.indicator
      (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
        (fun previous => geometric (previous, output.2))) initial.1
  simp_rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro initial _
  by_cases supported : initial.1 ∈ support
  · rw [Set.indicator_of_mem supported, Set.indicator_of_mem supported]
    apply mul_le_mul_of_nonneg_left (valid initial)
    apply Finset.prod_nonneg
    intro line _
    split_ifs
    · exact zero_le_one
    · exact abs_nonneg _
  · rw [Set.indicator_of_notMem supported, Set.indicator_of_notMem supported]

/-- The existing actual terminal row can consume the corrected prefix
comparison. No new integrability or pointwise-prior hypothesis is used. -/
theorem ae_errorSourceTerminalGeometricRow_le_geometricHistory :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      errorSourceTerminalGeometricRow two retained H included positiveH source hd positive tau fA boundary root ≤
        ∫⁻ paired, ENNReal.ofReal
          (errorSourceGeometricHistoryKernel two retained H included positiveH source hd positive tau fA boundary root paired) := by
  let R := ErrorHistory two H source (d := d)
  let split := moleculeConfigurationSplitMeasurableEquiv d (terminal retained).data Identity.equivFin
  let chart : Configuration d (terminal retained).data.incidence.lineCount × R ≃ᵐ
      MoleculeRootConfiguration d (terminal retained).data × (MoleculeNonrootConfiguration d (terminal retained).data × R) :=
    (split.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc
  have chartMP : MeasurePreserving chart
      ((volume : Measure (Configuration d (terminal retained).data.incidence.lineCount)).prod (volume : Measure R))
      ((volume : Measure (MoleculeRootConfiguration d (terminal retained).data)).prod
        ((volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)).prod (volume : Measure R))) :=
    volume_preserving_prodAssoc.comp
      ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d (terminal retained).data Identity.equivFin).prod
        (MeasurePreserving.id (volume : Measure R)))
  have compared := terminal_comparison two retained H included positiveH source hd positive tau fA boundary
  have sections := Measure.ae_ae_of_ae_prod ((chartMP.symm chart).quasiMeasurePreserving.ae compared)
  filter_upwards [sections] with root ordered
  apply lintegral_mono_ae
  filter_upwards [ordered] with paired order
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left order (associatedIntegralEpsilonFactor_pos positive).le)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryComparison
