module

public import Boltzmann.HardSphere.Section5ActualFullSourcePaperSum
public import Boltzmann.HardSphere.Section5FullSourceGeometricHistoryIntegral
public import Boltzmann.HardSphere.Equation588OriginalFullSourceEquiv
public import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite

/-!
# Actual PAPER histories in the original full target-class sum

Each actual full PAPER history is first bounded by its same whole geometric
Q. The existing original full-source/target equivalence then reindexes
these positive whole integrals with coefficient one. The chosen whole
representative is verified to belong to that original target class, with
the same literal root set. Nonfull original target classes contribute zero.
The older unweighted nested-source summation identity is not used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourceWholeSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation588OriginalFullSourceEquiv Equation588OriginalFullSourceInjectivity
open Section5FullSourcePaperHistory Section5FullSourceGeometricHistoryIntegral
open Section5ActualFullSourcePaperSum
open scoped NNReal ENNReal BigOperators

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private abbrev FullSource (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  {choice : SourceChoice (normalizedSections parameters) ell.1 H //
    ∀ piece, ((sequence (normalizedSections parameters) choice).pieces piece).1.data.IsFull}

private abbrev FullTarget (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  {target : Proposition325SourceExactFRootFiber parameters ell H // targetIsFull target}

private instance sourceFinite : Finite (FullSource parameters ell H) := by
  letI := sourceChoice_finite (normalizedSections parameters) ell.1 H
  infer_instance
private instance sourceFintype : Fintype (FullSource parameters ell H) := Fintype.ofFinite _
private instance targetFintype : Fintype (Proposition325SourceExactFRootFiber parameters ell H) :=
  Fintype.ofFinite _

variable (terminalCap : H.card ≤ parameters.A ell.1)

private def sourceForTarget (target : FullTarget parameters ell H) : FullSource parameters ell H :=
  (fullSourceEquivTarget (normalizedSections parameters) terminalCap).symm target

/-- An actual whole representative of the original target, obtained from
its unique original full source. Its data are exactly the geometric whole
data used by the source majorant. -/
def actualFullTargetRepresentative (target : FullTarget parameters ell H) :
    {M : LabeledMolecule // MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M} :=
  let choice := sourceForTarget terminalCap target
  ⟨Section5Equation588.candidate (sequence (normalizedSections parameters) choice.1),
    (consumedFreeInput (normalizedSections parameters) terminalCap choice.1 choice.2).candidate_qualifies⟩

/-- This is the same original target class and the same literal H, not a
new quotient or a permutation of the terminal labels. Fullness and the
actual whole data are also retained. -/
theorem actualFullTargetRepresentative_spec (target : FullTarget parameters ell H) :
    Quotient.mk _ (actualFullTargetRepresentative terminalCap target) = target.1.1 ∧
      (actualFullTargetRepresentative terminalCap target).1.labels.rootLabelSet
        (actualFullTargetRepresentative terminalCap target).1.data.layers = H ∧
      (actualFullTargetRepresentative terminalCap target).1.data.IsFull ∧
      (actualFullTargetRepresentative terminalCap target).1.data =
        Section15StructuralEngine.equation588CandidateMoleculeData
          (Section15StructuralSequence.ofRegular
            (sequence (normalizedSections parameters) (sourceForTarget terminalCap target).1)) := by
  let choice := sourceForTarget terminalCap target
  have glued : glued (normalizedSections parameters) terminalCap choice.1 = target.1 :=
    congrArg Subtype.val
      ((fullSourceEquivTarget (normalizedSections parameters) terminalCap).apply_symm_apply target)
  have represented := consumedFreeInput_glued (normalizedSections parameters) terminalCap choice.1 choice.2
  refine ⟨?_, Section5Equation588.candidate_rootLabelSet _,
    Section5Equation588.candidate_isFull _ choice.2, rfl⟩
  exact congrArg Subtype.val (represented.trans glued)

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialForestSummand H0),
    forest.Edge → InitialLinkBoundaryConvention)

private def sourceWholeValue (choice : FullSource parameters ell H) (root : LabelConfiguration d H) : ℝ≥0∞ :=
  fullSourceWholeGeometricMajorant choice.1 choice.2 hd positive tau fA
    (boundaries _ (forest (normalizedSections parameters) choice.1)) root

private def fullTargetWholeValue (target : FullTarget parameters ell H) (root : LabelConfiguration d H) : ℝ≥0∞ :=
  sourceWholeValue hd positive tau fA boundaries (sourceForTarget terminalCap target) root

/-- The whole geometric Q term on the original exact-F target index.
For a full class this uses its actual glued representative above and all
original literal-forest boundary factors. A nonfull target has weight zero. -/
def originalTargetWholeGeometricMajorant
    (target : Proposition325SourceExactFRootFiber parameters ell H)
    (root : LabelConfiguration d H) : ℝ≥0∞ :=
  if full : targetIsFull target then
    fullTargetWholeValue terminalCap hd positive tau fA boundaries ⟨target, full⟩ root
  else 0

private theorem whole_sum_reindex (root : LabelConfiguration d H) :
    (∑ choice : FullSource parameters ell H, sourceWholeValue hd positive tau fA boundaries choice root) =
      ∑ target : Proposition325SourceExactFRootFiber parameters ell H,
        originalTargetWholeGeometricMajorant terminalCap hd positive tau fA boundaries target root := by
  have original : (∑ choice : FullSource parameters ell H,
      sourceWholeValue hd positive tau fA boundaries choice root) =
      ∑ target : FullTarget parameters ell H,
        fullTargetWholeValue terminalCap hd positive tau fA boundaries target root := by
    symm
    exact (fullSourceEquivTarget (normalizedSections parameters) terminalCap).symm.sum_comp
      (fun choice => sourceWholeValue hd positive tau fA boundaries choice root)
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun target : Proposition325SourceExactFRootFiber parameters ell H => targetIsFull target)
    (fun target => originalTargetWholeGeometricMajorant terminalCap hd positive tau fA boundaries target root)
  have present : (∑ target : FullTarget parameters ell H,
      originalTargetWholeGeometricMajorant terminalCap hd positive tau fA boundaries target.1 root) =
      ∑ target : FullTarget parameters ell H,
        fullTargetWholeValue terminalCap hd positive tau fA boundaries target root := by
    apply Finset.sum_congr rfl
    intro target _
    exact dif_pos target.2
  have absent : (∑ target : {target : Proposition325SourceExactFRootFiber parameters ell H //
      ¬targetIsFull target},
      originalTargetWholeGeometricMajorant terminalCap hd positive tau fA boundaries target.1 root) = 0 := by
    apply Finset.sum_eq_zero
    intro target _
    exact dif_neg target.2
  rw [present, absent, add_zero] at split
  exact original.trans split

variable (positiveH : ∀ label ∈ H, 1 ≤ label)
  (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1, 1 ≤ parameters.Lambda piece.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 → Integrable (fA ((n : ℝ≥0) * tau.1)))

include small capPositive f0 finite initialL1 factorL1 in
/-- Sum the genuine PAPER histories only after their original L1/Fubini
and whole-Q comparisons, then use the original full-source bijection.
No target estimate, geometric measurability, or geometric L1 is assumed. -/
theorem ae_fullSourcePaperSum_le_originalTargetWholeSum :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      ENNReal.ofReal (fullSourcePaperSum parameters ell hd positive tau fA boundaries H positiveH root) ≤
        ∑ target : Proposition325SourceExactFRootFiber parameters ell H,
          originalTargetWholeGeometricMajorant terminalCap hd positive tau fA boundaries target root := by
  have each := ae_all_iff.mpr (fun choice : FullSource parameters ell H =>
    ae_fullSourcePaperHistory_whole_majorant choice.1 choice.2 positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) choice.1))
      small capPositive f0 finite initialL1 factorL1)
  filter_upwards [each] with root good
  change ENNReal.ofReal (∑ choice : FullSource parameters ell H,
    fullSourcePaperValue choice positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) choice.1)) root) ≤ _
  rw [ENNReal.ofReal_sum_of_nonneg (fun choice _ =>
    fullSourcePaperValue_nonnegative choice positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) choice.1)) root)]
  apply le_trans (Finset.sum_le_sum (fun choice _ => (good choice).2))
  exact (whole_sum_reindex terminalCap hd positive tau fA boundaries root).le

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualFullSourceWholeSum
