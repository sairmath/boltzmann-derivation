module

public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperSum
public import Boltzmann.HardSphere.Section5ActualFullErrorPaperPriorSum
public import Boltzmann.HardSphere.Section5ActualErrorPaperOrbitCollapse
public import Boltzmann.HardSphere.Section5ActualErrorSplit

/-!
# Corrected full prefixes at the original exceptional PAPER endpoint

The lower source is the corrected finite source, with its literal isolated
gain input and its genuine PAPER history. The exceptional molecule, native
weight, previous-label subset, residual and complete orbit average are the
original ones. Only a bounded previous-layer PAPER estimate is consumed.

The positive row below is the terminal geometric operator acting on the
lower PAPER history. It keeps all lower nonroot coordinates and every gain
factor. It is an input to the subsequent structural whole-Q readback, not
an assertion that the lower PAPER history is already geometric. Genuine
joint L1 and the integral interchange precede the geometric inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorPaperBound

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5InitialGainFullSourcePaperSum Section5InitialGainForestWeight
open Section5FullSourcePaperHistory (normalizedSections)
open Section5ActualFullErrorPaperPriorSum Section5ActualErrorPaperOrbitCollapse
open Section5ActualErrorSplit Section5GeometricCSourceWeight Definition317ActualGeometricDynamics
open Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L}

/-- The actual regular prefix of an exceptional layer at least two. -/
def prefixLayer (two : 2 ≤ ell.1) : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

section SourceHistory

variable {layer : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (source : FullSource parameters layer H) (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) source.1).Edge → InitialLinkBoundaryConvention)

private theorem paperHistory_nonnegative (n : ℕ) (bounded : n ≤ layer.1) :
    ∀ input, 0 ≤ paperHistoryKernel (ell := layer) source.1 source.2 positiveH
      hd positive tau fA boundary n bounded input := by
  induction n with
  | zero =>
      intro input
      change 0 ≤ (∏ label, |fA 0 (input.1 label)|) *
        initialGainForestWeight (forest (normalizedSections parameters) source.1)
          epsilon boundary input.1
      apply mul_nonneg
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      · unfold initialGainForestWeight
        exact mul_nonneg (pow_nonneg (initialLinkFarFactor_pos positive).le _)
          (Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le))
  | succ n ih =>
      intro input
      unfold paperHistoryKernel markedPaperStepKernel
      apply mul_nonneg (associatedIntegralEpsilonFactor_pos positive).le
      apply tsum_nonneg
      intro initial
      apply mul_nonneg
      · change 0 ≤ _ * _
        apply mul_nonneg
        · unfold clusterSupportIndicator
          apply Finset.prod_nonneg
          intro cluster _
          split_ifs <;> norm_num
        · unfold definition57PropositionIndicator
          split_ifs <;> norm_num
      · apply mul_nonneg
        · apply Finset.prod_nonneg
          intro line _
          split_ifs
          · exact zero_le_one
          · exact abs_nonneg _
        · exact ih ((Nat.le_succ n).trans bounded) _

/-- The corrected prefix PAPER history on its original literal H and all
of its original nonroot coordinates. The initial gain remains in this input. -/
def errorSourcePaperHistory
    (input : LabelConfiguration d H × History (ell := layer) source.1 d layer.1 le_rfl) : ℝ :=
  paperHistoryKernel (ell := layer) source.1 source.2 positiveH hd positive tau fA boundary
    layer.1 le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
      (sequence (ell := layer) (normalizedSections parameters) source.1) input.1, input.2)

end SourceHistory

section Endpoint

variable {N s d : ℕ} (two : 2 ≤ ell.1)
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
private abbrev factor := fun point : PhasePoint d => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|
private abbrev sourceHistory := History (ell := prefixLayer two) source.1 d (ell.1 - 1) le_rfl

/-- The SAME complete PAPER terminal weight, epsilon prefactor, and
corrected lower joint history, before any integral interchange. -/
def errorSourceJointPaperKernel (root : MoleculeRootConfiguration d (terminal retained).data)
    (paired : MoleculeNonrootConfiguration d (terminal retained).data ×
      sourceHistory (d := d) two H source) : ℝ :=
  associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
    phaseFiberSumReal
      (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
        Identity.equivFin hd positive tau initial tau.1)
      (fun initial => canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
          (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
          hd positive (parameters.definition57ParametersAt ell).Lambda
          (parameters.definition57ParametersAt ell).Gamma tau (fullErrorRetainedIndex retained) initial *
        sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
          (fun previous => errorSourcePaperHistory source positiveH hd positive tau fA boundary
            (previous, paired.2)) initial)
      (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))

/-- Terminal geometry with the unchanged corrected lower PAPER history.
No measurability, integrability or finiteness of this positive integral is
assumed. The subsequent structural reader consumes this exact row. -/
def errorSourceTerminalGeometricRow (root : MoleculeRootConfiguration d (terminal retained).data) : ℝ≥0∞ :=
  ∫⁻ paired : MoleculeNonrootConfiguration d (terminal retained).data ×
      sourceHistory (d := d) two H source,
    ENNReal.ofReal (associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (sourceInput (terminal retained) H included (factor (ell := ell) tau fA)
          (fun previous => errorSourcePaperHistory source positiveH hd positive tau fA boundary
            (previous, paired.2)))
        (assembleMoleculeConfiguration Identity.equivFin (root, paired.1)))

variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (terminalCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))

include small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
/-- Actual corrected source L1 is produced before Fubini and the positive
terminal comparison. This keeps the source PAPER value and original root. -/
theorem ae_errorSourcePaperHistory_integral_majorant :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      Integrable (errorSourceJointPaperKernel two retained H included positiveH source hd positive tau fA boundary root) ∧
      fullErrorPaperPriorIntegral retained H included hd positive tau (factor (ell := ell) tau fA)
          (fullSourcePaperValue source positiveH hd positive tau fA boundary) root =
        ∫ paired, errorSourceJointPaperKernel two retained H included positiveH source hd positive tau fA boundary root paired ∧
      ENNReal.ofReal (fullErrorPaperPriorIntegral retained H included hd positive tau
          (factor (ell := ell) tau fA) (fullSourcePaperValue source positiveH hd positive tau fA boundary) root) ≤
        errorSourceTerminalGeometricRow two retained H included positiveH source hd positive tau fA boundary root := by
  let prior := errorSourcePaperHistory source positiveH hd positive tau fA boundary
  have historyLaw := fullSourcePaperHistory_L1_and_ae_nestedIntegral (ell := prefixLayer two)
    source.1 source.2 positiveH hd positive tau fA boundary
    small prefixCap f0 finite initialL1 prefixFactorL1
  have priorL1 : Integrable prior := historyLaw.1
  have priorNonnegative (input : LabelConfiguration d H × sourceHistory (d := d) two H source) :
      0 ≤ prior input :=
    paperHistory_nonnegative source positiveH hd positive tau fA boundary (ell.1 - 1) le_rfl _
  have same : fullSourcePaperValue source positiveH hd positive tau fA boundary =ᵐ[volume]
      (fun root => ∫ history : sourceHistory (d := d) two H source, prior (root, history)) := historyLaw.2
  have read := ae_fullErrorPaperPriorIntegral_congr retained H included hd positive tau
    (factor (ell := ell) tau fA) _ _ same
  have law := ae_fullErrorMarkedHistory_integral_majorant
    (R := sourceHistory (d := d) two H source) retained H included hd positive tau
    terminalCap f0 finite (factor (ell := ell) tau fA) terminalFactorL1.abs (fun _ => abs_nonneg _)
    prior priorL1 priorNonnegative
  filter_upwards [read, law] with root equal bound
  refine ⟨bound.1, equal.trans bound.2.1, ?_⟩
  exact (congrArg ENNReal.ofReal (equal.trans bound.2.1)).le.trans bound.2.2

end Endpoint

section FiniteSources

variable {N s d : ℕ} (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (H : Finset ℕ)
  (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialGainForest H0), leaf.Edge → InitialLinkBoundaryConvention)

/-- Every corrected full prefix is retained once, on the same previous H. -/
def errorPrefixSourceRow (root : MoleculeRootConfiguration d (terminal retained).data) : ℝ≥0∞ :=
  ∑ source : FullSource parameters (prefixLayer two) H,
    errorSourceTerminalGeometricRow two retained H included positiveH source hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1)) root

private theorem ofReal_sum_le {I : Type*} [Fintype I] (term : I → ℝ) :
    ENNReal.ofReal (∑ i, term i) ≤ ∑ i, ENNReal.ofReal (term i) := by
  have step (indices : Finset I) :
      ENNReal.ofReal (∑ i ∈ indices, term i) ≤ ∑ i ∈ indices, ENNReal.ofReal (term i) := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero, le_refl]
    | @insert i indices absent ih =>
        rw [Finset.sum_insert absent, Finset.sum_insert absent]
        exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  exact step Finset.univ

variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (terminalCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))

include small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
/-- The only induction estimate here is the corrected finite PAPER prior
at the actual selected H. All source L1 comes from the original input L1. -/
theorem ae_fullErrorPaperPriorIntegral_le_prefixSourceRow
    (previous : LabelConfiguration d H → ℝ)
    (inductionBound : ∀ᵐ root : LabelConfiguration d H ∂volume,
      |previous root| ≤ fullSourcePaperSum parameters (prefixLayer two) hd positive tau fA
        boundaries H positiveH root) :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      ENNReal.ofReal (fullErrorPaperPriorIntegral retained H included hd positive tau
        (factor (ell := ell) tau fA) (fun point => |previous point|) root) ≤
      errorPrefixSourceRow two retained H included positiveH hd positive tau fA boundaries root := by
  let value := fun source : FullSource parameters (prefixLayer two) H =>
    fullSourcePaperValue source positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1))
  have eachL1 (source : FullSource parameters (prefixLayer two) H) : Integrable (value source) :=
    integrable_fullSourcePaperValue source positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1))
      small prefixCap f0 finite initialL1 prefixFactorL1
  have eachNonnegative (source : FullSource parameters (prefixLayer two) H) (root : LabelConfiguration d H) :
      0 ≤ value source root := fullSourcePaperValue_nonnegative source positiveH hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) source.1)) root
  have paper := ae_fullErrorPaperPriorIntegral_le_finiteSum retained H included hd positive tau
    (factor (ell := ell) tau fA) (fun _ => abs_nonneg _) terminalCap f0 finite terminalFactorL1.abs
    (fun point => |previous point|) (fun _ => abs_nonneg _) value eachL1 eachNonnegative inductionBound
  have each := ae_all_iff.mpr (fun source : FullSource parameters (prefixLayer two) H =>
    ae_errorSourcePaperHistory_integral_majorant two retained H included positiveH source hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1))
      small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1)
  filter_upwards [paper, each] with root bounded laws
  exact (ENNReal.ofReal_le_ofReal bounded).trans
    ((ofReal_sum_le _).trans (Finset.sum_le_sum (fun source _ => (laws source).2.2)))

end FiniteSources

section ActualClasses

variable {s d : ℕ}

private abbrev Anchor (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
  Definition537PhysicalErrorTailPlacementAnchor cls
    (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private abbrev identityRetained
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull) :=
  errorAnchorFullSectorClass cls le_rfl anchor full 1
    (definition537Definition511FErrorParticleCount cls - s) le_rfl

private theorem mark_positive
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (H : {H : Finset ℕ // H ∈ (terminal (identityRetained cls anchor full)).labels.labelSet.powerset}) :
    ∀ label ∈ H.1, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((terminal (identityRetained cls anchor full)).labels.mem_labelSet label).mp
    (Finset.mem_powerset.mp H.2 member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds (identityRetained cls anchor full) line)).1

private theorem pull_roots (M : LabeledMolecule)
    (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    {P : MoleculeRootConfiguration d M.data → Prop} (good : ∀ᵐ root ∂volume, P root) :
    ∀ᵐ head : Configuration d s ∂volume,
      P (remark513PaperConfigurationToMoleculeRoot M s roots
        ((paperConfigurationMeasurableEquiv d s).symm head)) := by
  let index := (remark513RootLineEquivPaperParticleLabel M s roots).trans (paperParticleLabelEquivFin s)
  have pulled := (volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d)
    index.symm).quasiMeasurePreserving.ae good
  filter_upwards [pulled] with head law
  have read : MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) index.symm head =
      remark513PaperConfigurationToMoleculeRoot M s roots ((paperConfigurationMeasurableEquiv d s).symm head) := by
    funext line
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply index.symm
      (β := fun _ : RootLine M.data.layers => PhasePoint d) head (index line)
    rw [Equiv.symm_apply_apply] at coordinate
    rw [coordinate, remark513PaperConfigurationToMoleculeRoot_apply, paperConfigurationMeasurableEquiv_symm_apply]
    rfl
  exact read ▸ law

variable (two : 2 ≤ ell.1) (hd : 2 ≤ d)
  {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialGainForest H0), leaf.Edge → InitialLinkBoundaryConvention)

/-- The original class, every previous subset and every corrected full
prefix. The existing complete sigma/q! identity justifies using this one
identity endpoint; absent and nonfull original classes remain zero. -/
def actualErrorClassPrefixSourceRow
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (head : Configuration d s) : ℝ≥0∞ :=
  if present : Nonempty (Anchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      let retained := identityRetained cls anchor full
      ∑ H : {H : Finset ℕ // H ∈ (terminal retained).labels.labelSet.powerset},
        errorPrefixSourceRow two retained H.1 (Finset.mem_powerset.mp H.2)
          (mark_positive cls anchor full H) hd positive tau fA boundaries
          (remark513PaperConfigurationToMoleculeRoot (terminal retained) s
            (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
            ((paperConfigurationMeasurableEquiv d s).symm head))
    else 0
  else 0

variable (compatible : parameters.DimensionCompatible d) (terminalRootCap : s ≤ parameters.A ell.1)

include hd compatible terminalRootCap in
private theorem identityPrevious_card_le
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (anchor : Anchor cls) (full : anchor.representative.1.data.IsFull)
    (H : {H : Finset ℕ // H ∈ (terminal (identityRetained cls anchor full)).labels.labelSet.powerset}) :
    H.1.card ≤ parameters.A (ell.1 - 1) := by
  let M := terminal (identityRetained cls anchor full)
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have bounds := Finset.mem_Icc.mp ell.2
  have ha : 1 ≤ parameters.A ell.1 := parameters.A_positive ell.1 bounds.2
  have hlambda : 1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    exact one_le_pow₀ ha
  have haLambda : parameters.A ell.1 ≤ parameters.Lambda ell.1 := by
    rw [parameters.Lambda_eq ell.1 bounds.2]
    calc
      parameters.A ell.1 = parameters.A ell.1 ^ 1 := by simp
      _ ≤ parameters.A ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' ha (by omega)
  have particles : M.data.incidence.particleLineNumber = definition537Definition511FErrorParticleCount cls :=
    M.data.incidence.particleLineNumber_eq_lineCount.trans
      (errorAnchorFullSectorClass_native cls le_rfl anchor full 1
        (definition537Definition511FErrorParticleCount cls - s) le_rfl).2
  have particleBound : M.data.incidence.particleLineNumber ≤
      s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := by
    rw [particles]
    exact definition537Definition511FErrorParticleCount_le cls
  calc
    H.1.card ≤ M.labels.labelSet.card := Finset.card_le_card (Finset.mem_powerset.mp H.2)
    _ = M.data.incidence.particleLineNumber := LineLabeling.card_labelSet _
    _ ≤ s * parameters.Lambda ell.1 * parameters.Lambda ell.1 := particleBound
    _ ≤ parameters.A ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ terminalRootCap)
    _ ≤ parameters.Lambda ell.1 * parameters.Lambda ell.1 * parameters.Lambda ell.1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haLambda)
    _ = parameters.Lambda ell.1 ^ 3 := by ring
    _ ≤ parameters.Lambda ell.1 ^ (10 * parameters.scaleDimension) := pow_le_pow_right' hlambda (by omega)
    _ = parameters.A (ell.1 - 1) := (parameters.A_previous_eq ell.1 bounds.1 bounds.2).symm

variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (terminalCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
  (cumulant : Definition514RelabelingCoherentCumulant d)
  (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A (ell.1 - 1) →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.value H root| ≤ fullSourcePaperSum parameters (prefixLayer two)
        hd positive tau fA boundaries H positiveH root)

include compatible terminalRootCap small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 inductionBound in
/-- The original complete PAPER class average consumes the corrected
prefix bound only for H below the actual previous-layer cutoff. -/
theorem ae_actualErrorClassPaperMarkedRow_le_prefixSourceRow
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualErrorClassPaperMarkedRow hd positive tau cls
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant head ≤
      actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls head := by
  by_cases present : Nonempty (Anchor cls)
  · let anchor := Classical.choice present
    by_cases full : anchor.representative.1.data.IsFull
    · let retained := identityRetained cls anchor full
      have each := ae_all_iff.mpr (fun H : {H : Finset ℕ // H ∈ (terminal retained).labels.labelSet.powerset} =>
        pull_roots (terminal retained) (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
          (ae_fullErrorPaperPriorIntegral_le_prefixSourceRow two retained H.1 (Finset.mem_powerset.mp H.2)
            (mark_positive cls anchor full H) hd positive tau fA boundaries
            small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1
            (cumulant.value H.1) (inductionBound H.1 (mark_positive cls anchor full H)
              (identityPrevious_card_le hd compatible terminalRootCap cls anchor full H))))
      have collapsed := ae_actualErrorClassPaperMarkedRow_eq_identity cls present full hd positive tau
        (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant
      filter_upwards [each, collapsed] with head bounded equal
      rw [equal, actualErrorClassPrefixSourceRow, dite_eq_left present, dite_eq_left full]
      exact Finset.sum_le_sum (fun H _ => bounded H)
    · filter_upwards [] with head
      have notFull : ¬(Classical.choice present).representative.1.data.IsFull := full
      rw [actualErrorClassPaperMarkedRow, dite_eq_left present, dite_eq_right notFull,
        actualErrorClassPrefixSourceRow, dite_eq_left present, dite_eq_right notFull]
  · filter_upwards [] with head
    rw [actualErrorClassPaperMarkedRow, dite_eq_right present,
      actualErrorClassPrefixSourceRow, dite_eq_right present]

end ActualClasses

open Section4ActualAE

/-- The actual Err1, with its SAME residual and previous expansion, reaches
the corrected finite prefix rows. The original orbit average is consumed
by its proved identity readback, not discarded or replaced by a new error. -/
theorem ae_actualNextErrorOne_le_prefixSourceRows
    {d s : ℕ} (two : 2 ≤ ell.1) (twoCap : 2 ≤ parameters.Lambda ell.1)
    (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
    (terminalRootCap : s ≤ parameters.A ell.1)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundaries : ∀ H0 (leaf : Equation571InitialGainForest H0), leaf.Edge → InitialLinkBoundaryConvention)
    (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
    (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (previousL1 : ∀ H, Integrable (cumulant.coherent.value H))
    (residual : ∀ N, Configuration d N → ℝ) (residualL1 : ∀ N, Integrable (residual N))
    (previousExpansion : ∀ N, ∀ᵐ initial : Configuration d N ∂volume,
      actualSignedCorrelation epsilon
          (actualTruncatedInitialSector hd positive parameters.Lambda parameters.Gamma tau.1
            (ell.1 - 1) f0) N initial =
        actualCoherentTensorDensity N (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) cumulant
          ((paperConfigurationMeasurableEquiv d N).symm initial) + residual N initial)
    (inductionBound : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
      H.card ≤ parameters.A (ell.1 - 1) →
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        |cumulant.coherent.value H root| ≤ fullSourcePaperSum parameters (prefixLayer two)
          hd positive tau fA boundaries H positiveH root) :
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualNextErrorOne
        (parameters := parameters.definition57ParametersAt ell) (ell := ell.1)
        twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual head| ≤
      ∑' cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
        actualErrorClassPrefixSourceRow two hd positive tau fA boundaries cls head := by
  letI : Finite (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :=
    definition511FError_finite
  letI : Fintype (Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) := Fintype.ofFinite _
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ ell.1 - 1 → 1 ≤ parameters.Lambda layer := by
    intro layer positive bounded
    exact prefixCap ⟨layer, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩
  have capNext : parameters.Lambda (ell.1 - 1 + 1) =
      (parameters.definition57ParametersAt ell).Lambda := by
    change parameters.Lambda (ell.1 - 1 + 1) = parameters.Lambda ell.1
    congr 1
    omega
  have first := ae_actualNextErrorOne_paperMarkedBound
    (parameters := parameters.definition57ParametersAt ell) (ell := ell.1) (s := s)
    twoCap hd positive tau parameters.Lambda (ell.1 - 1) f0 residual
    (Finset.mem_Icc.mp ell.2).1 capPositive capNext finite
    (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)) terminalFactorL1
    cumulant previousL1 residualL1 previousExpansion
  have each := ae_all_iff.mpr (fun cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s =>
    ae_actualErrorClassPaperMarkedRow_le_prefixSourceRow two hd positive tau fA boundaries
      compatible terminalRootCap small prefixCap (by omega : 1 ≤ parameters.Lambda ell.1)
      f0 finite initialL1 prefixFactorL1 terminalFactorL1 cumulant.coherent inductionBound cls)
  filter_upwards [first, each] with head firstBound classBounds
  simp only [tsum_fintype] at firstBound ⊢
  exact firstBound.trans (Finset.sum_le_sum (fun cls _ => classBounds cls))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorPaperBound

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorPaperBound
open Classical Boltzmann.Molecule

/-- Every previous subset of the identity PAPER endpoint lies below the
actual previous-layer cutoff, including when its full prefix family is empty. -/
theorem identityErrorPrevious_card_le
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
    (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
    (terminalRootCap : s ≤ parameters.A ell.1)
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount cls - s) cls le_rfl))
    (full : anchor.representative.1.data.IsFull)
    (H : {H : Finset ℕ // H ∈
      (fullErrorRetainedOneLayer (errorAnchorFullSectorClass cls le_rfl anchor full 1
        (definition537Definition511FErrorParticleCount cls - s) le_rfl)).molecule.labels.labelSet.powerset}) :
    H.1.card ≤ parameters.A (ell.1 - 1) :=
  identityPrevious_card_le hd compatible terminalRootCap cls anchor full H

end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorPaperBound
