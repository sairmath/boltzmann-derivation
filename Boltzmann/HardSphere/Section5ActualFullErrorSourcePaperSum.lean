module

public import Boltzmann.HardSphere.Section5ActualFullSourcePaperSum
public import Boltzmann.HardSphere.Section5ActualFullErrorPaperPriorSum
public import Boltzmann.HardSphere.Section5FullErrorSourceGeometricIntegral

/-!
# The actual exceptional endpoint consumes the complete lower PAPER sum

Keep every full normalized lower source and the original previous subset.
The genuine PAPER history theorem identifies each lower nested value with
its history integral almost everywhere. The existing exceptional prior
transport then reads the same whole-history majorant. Only after the
finite PAPER sum is justified are its terms bounded by the appended whole Q.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullErrorSourcePaperSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5ActualFullSourcePaperSum Section5FullSourcePaperHistory
open Section5ActualFullErrorPaperPriorSum Section5FullErrorSourceGeometricIntegral
open scoped BigOperators ENNReal NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
  (two : 2 ≤ ell.1)

private def prefixLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le ell.1 1).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private abbrev FullPrefix (H : Finset ℕ) :=
  {choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) H //
    ∀ piece, ((sequence (ell := prefixLayer two) (normalizedSections parameters) choice).pieces piece).1.data.IsFull}

private instance prefixFinite (H : Finset ℕ) : Finite (FullPrefix two H) := by
  letI := sourceChoice_finite (normalizedSections parameters) (ell.1 - 1) H
  infer_instance

private instance prefixFintype (H : Finset ℕ) : Fintype (FullPrefix two H) :=
  Fintype.ofFinite _

variable (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (H : Finset ℕ)
  (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0),
    leaf.Edge → InitialLinkBoundaryConvention)

private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule
private abbrev factor := fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|
private abbrev leafBoundary (source : FullPrefix two H) :=
  boundaries _ (forest (ell := prefixLayer two) (normalizedSections parameters) source.1)

private def sourceValue (source : FullPrefix two H) : LabelConfiguration d H → ℝ :=
  fullSourcePaperValue (layer := prefixLayer two) source positiveH hd positive tau fA
    (leafBoundary two H boundaries source)

/-- The complete original lower-source sum of appended whole-Q majorants.
The previous subset and each source's literal forest are retained. -/
def fullErrorSourceWholeSum (root : MoleculeRootConfiguration d (terminal retained).data) : ℝ≥0∞ :=
  ∑ source : FullPrefix two H,
    fullErrorSourceWholeGeometricMajorant two retained H included source.1 source.2
      hd positive tau fA (leafBoundary two H boundaries source) root

variable (small : epsilon ≤ 1)
  (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
  (terminalCap : 1 ≤ parameters.Lambda ell.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1)))

include small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
private theorem sourceValue_whole_bound (source : FullPrefix two H) :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      ENNReal.ofReal (fullErrorPaperPriorIntegral retained H included hd positive tau
        (factor (ell := ell) tau fA) (sourceValue two H positiveH hd positive tau fA boundaries source) root) ≤
      fullErrorSourceWholeGeometricMajorant two retained H included source.1 source.2
        hd positive tau fA (leafBoundary two H boundaries source) root := by
  let prior : LabelConfiguration d H → ℝ := fun root =>
    ∫ history, paperHistoryKernel (ell := prefixLayer two) source.1 source.2 positiveH
      hd positive tau fA (leafBoundary two H boundaries source) (ell.1 - 1) le_rfl
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
        (sequence (ell := prefixLayer two) (normalizedSections parameters) source.1) root, history)
  have law := fullSourcePaperHistory_L1_and_ae_nestedIntegral (ell := prefixLayer two)
    source.1 source.2 positiveH hd positive tau fA (leafBoundary two H boundaries source)
    small prefixCap f0 finite initialL1 prefixFactorL1
  have same : sourceValue two H positiveH hd positive tau fA boundaries source =ᵐ[volume] prior :=
    law.2
  have read := ae_fullErrorPaperPriorIntegral_congr retained H included hd positive tau
    (factor (ell := ell) tau fA) _ _ same
  have whole := ae_fullErrorSourcePaperHistory_whole_majorant two retained H included source.1 source.2
    hd positive tau fA (leafBoundary two H boundaries source) small prefixCap terminalCap
    f0 finite initialL1 prefixFactorL1 terminalFactorL1
  filter_upwards [read, whole] with root equal bounded
  rw [equal]
  exact bounded.2.2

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

include small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 in
/-- The actual exceptional PAPER endpoint is bounded by the complete
original lower-source whole-Q sum. The only cumulant bound supplied is the
previous layer's induction estimate on its actual finite PAPER source sum. -/
theorem ae_fullErrorPaperPriorIntegral_le_wholeSourceSum
    (previous : LabelConfiguration d H → ℝ)
    (inductionBound : ∀ᵐ root : LabelConfiguration d H ∂volume,
      |previous root| ≤ fullSourcePaperSum parameters (prefixLayer two) hd positive tau fA
        boundaries H positiveH root) :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      ENNReal.ofReal (fullErrorPaperPriorIntegral retained H included hd positive tau
        (factor (ell := ell) tau fA) (fun point => |previous point|) root) ≤
      fullErrorSourceWholeSum two retained H included hd positive tau fA boundaries root := by
  have eachL1 (source : FullPrefix two H) :
      Integrable (sourceValue two H positiveH hd positive tau fA boundaries source) :=
    integrable_fullSourcePaperValue (layer := prefixLayer two) source positiveH hd positive tau fA
      (leafBoundary two H boundaries source) small prefixCap f0 finite initialL1 prefixFactorL1
  have eachNonnegative (source : FullPrefix two H) (root : LabelConfiguration d H) :
      0 ≤ sourceValue two H positiveH hd positive tau fA boundaries source root :=
    fullSourcePaperValue_nonnegative (layer := prefixLayer two) source positiveH hd positive tau fA
      (leafBoundary two H boundaries source) root
  have paper := ae_fullErrorPaperPriorIntegral_le_finiteSum retained H included hd positive tau
    (factor (ell := ell) tau fA) (fun point => abs_nonneg _) terminalCap f0 finite
    terminalFactorL1.abs (fun point => |previous point|) (fun point => abs_nonneg _)
    (sourceValue two H positiveH hd positive tau fA boundaries) eachL1 eachNonnegative inductionBound
  have each := ae_all_iff.mpr (fun source : FullPrefix two H =>
    sourceValue_whole_bound two retained H included positiveH hd positive tau fA boundaries
      small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1 source)
  filter_upwards [paper, each] with root paperBound wholeBound
  exact (ENNReal.ofReal_le_ofReal paperBound).trans
    ((ofReal_sum_le _).trans (Finset.sum_le_sum (fun source _ => wholeBound source)))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullErrorSourcePaperSum
