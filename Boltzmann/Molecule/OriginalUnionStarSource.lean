module

public import Boltzmann.Molecule.OriginalUnionClassMeasure
public import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder

/-!
# The original star source for two selections' union of O-classes

The duplicate-free union-class carrier supplies exactly one original
bond-chain block per maximal class. Every other ORIGINAL nonfixed edge
is a native untouched coordinate, including inherited free and empty
ends even when their maximal class is affected. Original fixed phases
are glued unchanged and are not integrated as new chain coordinates.

The star carrier partition and its measurable phase chart are proved
from actual maximal edge-class uniqueness, not assumed from cardinality.
Native untouched volume times the genuine union chain product defines
the source. Its own diagonal theorem then supplies BOTH original masks'
consumed equations on one common block-AE set, simultaneously for every
original fixed tuple, real epsilon and signed atom-clock tuple.

This is the original union VECTOR source. Actual nested-output source
comparison, radial/flux factors and a common profile limit are separate.
No equality of measures is inferred from the support equations.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalUnionStarSource

open Classical MeasureTheory OriginalUnionClassMeasure
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.OriginalChainBranchResidual
open ActualMaskedBranchRemainder

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (first second : Finset M.Atom)
variable (hacyclic : M.ParentAcyclic) (d : ℕ)

/-- Only bonds in the actual union of affected original maximal classes
enter the chain blocks. Nonbond end coordinates are never consumed. -/
def IsUnionBond (edge : M.Edge) : Prop :=
  M.edgeForm edge = .bond ∧
    (OriginalClassAffected hpath first (M.maximalOvSegmentOf edge) ∨
      OriginalClassAffected hpath second (M.maximalOvSegmentOf edge))

/-- Literal original nonfixed edges outside all union-class bond blocks. -/
abbrev UnionUntouchedStar :=
  {edge : Definition73StarEdge M // ¬ IsUnionBond hpath first second edge.val}

/-- The exact original star partition, with each union class occurring once. -/
abbrev UnionStarBlocks :=
  UnionUntouchedStar hpath first second ⊕
    (Σ edgeClass : UnionClass hpath first second,
      OriginalBond (canonicalOriginalSegment hpath edgeClass.val))

private theorem canonicalBond_class (edgeClass : M.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass)) :
    M.maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges hpath edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment hpath edgeClass) bond.val).mp bond.property)
  exact (M.existsUnique_maximalOvSegment bond.val.val).unique
    (M.mem_maximalOvSegmentOf bond.val.val) member

private def canonicalUnionBond (edge : M.Edge) (affected : IsUnionBond hpath first second edge) :
    OriginalBond (canonicalOriginalSegment hpath (M.maximalOvSegmentOf edge)) := by
  let bond : M.BondEdge := ⟨edge, affected.1⟩
  refine ⟨bond, ?_⟩
  apply (mem_bondsInSegment _ bond).mpr
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact M.mem_maximalOvSegmentOf edge

private def blockDecode : UnionStarBlocks hpath first second → Definition73StarEdge M
  | Sum.inl edge => edge.val
  | Sum.inr block =>
      ⟨block.2.val.val, (M.mem_starEdges _).mpr (Or.inl block.2.val.property)⟩

private def blockEncode (edge : Definition73StarEdge M) : UnionStarBlocks hpath first second :=
  if affected : IsUnionBond hpath first second edge.val then
    Sum.inr ⟨⟨M.maximalOvSegmentOf edge.val, affected.2⟩,
      canonicalUnionBond hpath first second edge.val affected⟩
  else Sum.inl ⟨edge, affected⟩

private theorem blockDecode_encode (edge : Definition73StarEdge M) :
    blockDecode hpath first second (blockEncode hpath first second edge) = edge := by
  unfold blockEncode
  split_ifs <;> apply Subtype.ext <;> rfl

private theorem blockEncode_decode (block : UnionStarBlocks hpath first second) :
    blockEncode hpath first second (blockDecode hpath first second block) = block := by
  rcases block with untouched | ⟨⟨edgeClass, classAffected⟩, ⟨⟨edge, isBond⟩, member⟩⟩
  · unfold blockDecode blockEncode
    rw [dite_eq_right untouched.property]
  · have classEq : M.maximalOvSegmentOf edge = edgeClass :=
      canonicalBond_class hpath edgeClass ⟨⟨edge, isBond⟩, member⟩
    have affected : IsUnionBond hpath first second edge := by
      refine ⟨isBond, ?_⟩
      rw [classEq]
      exact classAffected
    change blockEncode hpath first second
      ⟨edge, (M.mem_starEdges _).mpr (Or.inl isBond)⟩ = _
    rw [blockEncode, dite_eq_left affected]
    subst edgeClass
    rfl

/-- Actual original-star bijection, proved by literal original edge
readback and maximal-class uniqueness. It includes every empty edge. -/
def starBlockEquiv : UnionStarBlocks hpath first second ≃ Definition73StarEdge M where
  toFun := blockDecode hpath first second
  invFun := blockEncode hpath first second
  left_inv := blockEncode_decode hpath first second
  right_inv := blockDecode_encode hpath first second

/-- Native untouched phases and the duplicate-free original chain blocks. -/
abbrev UnionPhaseBlocks :=
  (UnionUntouchedStar hpath first second → PhasePoint d) ×
    UnionBondPhases hpath first second d

def starReader (block : UnionPhaseBlocks hpath first second d) :
    Definition73StarPhaseConfiguration d M :=
  fun edge => Sum.elim block.1 (fun entry => block.2 entry.1 entry.2)
    ((starBlockEquiv hpath first second).symm edge)

theorem starReader_block (block : UnionPhaseBlocks hpath first second d)
    (entry : UnionStarBlocks hpath first second) :
    starReader hpath first second d block (starBlockEquiv hpath first second entry) =
      Sum.elim block.1 (fun entry => block.2 entry.1 entry.2) entry := by
  unfold starReader
  rw [Equiv.symm_apply_apply]

/-- Both directions preserve the exact original edge readers and are
measurable. This is a coordinate chart, not a native-volume source claim. -/
def starPhaseEquiv :
    UnionPhaseBlocks hpath first second d ≃ᵐ Definition73StarPhaseConfiguration d M where
  toFun := starReader hpath first second d
  invFun source :=
    (fun edge => source (starBlockEquiv hpath first second (Sum.inl edge)),
      fun edgeClass bond => source (starBlockEquiv hpath first second (Sum.inr ⟨edgeClass, bond⟩)))
  left_inv block := by
    apply Prod.ext
    · funext edge
      exact starReader_block hpath first second d block (Sum.inl edge)
    · funext edgeClass bond
      exact starReader_block hpath first second d block (Sum.inr ⟨edgeClass, bond⟩)
  right_inv source := by
    funext edge
    obtain ⟨entry, rfl⟩ := (starBlockEquiv hpath first second).surjective edge
    cases entry with
    | inl untouched => exact starReader_block hpath first second d _ (Sum.inl untouched)
    | inr affected => exact starReader_block hpath first second d _ (Sum.inr affected)
  measurable_toFun := by
    change Measurable (starReader hpath first second d)
    refine measurable_pi_iff.mpr fun edge => ?_
    unfold starReader
    cases (starBlockEquiv hpath first second).symm edge with
    | inl untouched =>
        change Measurable (fun block : UnionPhaseBlocks hpath first second d => block.1 untouched)
        exact (measurable_pi_apply untouched).comp measurable_fst
    | inr affected =>
        change Measurable (fun block : UnionPhaseBlocks hpath first second d =>
          block.2 affected.1 affected.2)
        exact (measurable_pi_apply affected.2).comp
          ((measurable_pi_apply affected.1).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

/-- Glue the original fixed tuple unchanged onto the exact original-star
reader. Fixed ends do not acquire independent chain coordinates. -/
def allEdgeReader (fixed : Definition73FixedPhaseConfiguration d M)
    (block : UnionPhaseBlocks hpath first second d) : Definition73AllEdgePhaseConfiguration d M :=
  definition73GlueFixedPhase d M fixed (starReader hpath first second d block)

theorem measurable_allEdgeReader (fixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (allEdgeReader hpath first second d fixed) :=
  (measurable_definition73GlueFixedPhase d M fixed).comp
    (starPhaseEquiv hpath first second d).measurable

theorem allEdgeReader_bond (fixed : Definition73FixedPhaseConfiguration d M)
    (block : UnionPhaseBlocks hpath first second d)
    (edgeClass : UnionClass hpath first second)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) :
    allEdgeReader hpath first second d fixed block bond.val.val = block.2 edgeClass bond := by
  have evaluate := definition73GlueFixedPhase_apply_star d M fixed
    (starReader hpath first second d block)
    (starBlockEquiv hpath first second (Sum.inr ⟨edgeClass, bond⟩))
  rw [starReader_block] at evaluate
  exact evaluate

theorem allEdgeReader_untouched (fixed : Definition73FixedPhaseConfiguration d M)
    (block : UnionPhaseBlocks hpath first second d) (edge : UnionUntouchedStar hpath first second) :
    allEdgeReader hpath first second d fixed block edge.val.val = block.1 edge := by
  have evaluate := definition73GlueFixedPhase_apply_star d M fixed
    (starReader hpath first second d block)
    (starBlockEquiv hpath first second (Sum.inl edge))
  rw [starReader_block] at evaluate
  exact evaluate

theorem allEdgeReader_fixed (fixed : Definition73FixedPhaseConfiguration d M)
    (block : UnionPhaseBlocks hpath first second d) (edge : Definition73FixedEdge M) :
    allEdgeReader hpath first second d fixed block edge.val = fixed edge :=
  definition73GlueFixedPhase_apply_fixed d M fixed (starReader hpath first second d block) edge

/-- The OWN original union-vector source: untouched native volume and
one genuine ordered residual chain per union class, not per selection. -/
def blockMeasure : Measure (UnionPhaseBlocks hpath first second d) :=
  (volume : Measure (UnionUntouchedStar hpath first second → PhasePoint d)).prod
    (chainProduct hpath first second hacyclic d)

/-- One source-AE set supplies both actual original consumed masks for
ALL fixed inputs, real diameters and signed clocks simultaneously. No
source-support or diagonal assumption is passed by the caller. -/
theorem ae_blockMeasure_consumedEquations
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ block ∂blockMeasure hpath first second hacyclic d,
      ∀ fixed : Definition73FixedPhaseConfiguration d M, ∀ epsilon : ℝ,
        ∀ times : M.Atom → ℝ,
          (∀ coordinate ∈ actualConsumedMask hpath presentations first,
            branchPrintedResidual presentations epsilon
              (allEdgeReader hpath first second d fixed block, times) coordinate = 0) ∧
          (∀ coordinate ∈ actualConsumedMask hpath presentations second,
            branchPrintedResidual presentations epsilon
              (allEdgeReader hpath first second d fixed block, times) coordinate = 0) := by
  have simultaneous : ∀ᵐ block ∂blockMeasure hpath first second hacyclic d,
      ∀ edgeClass left right, block.2 edgeClass left = block.2 edgeClass right :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_chainProduct_diagonal hpath first second hacyclic d)
  filter_upwards [simultaneous] with block same
  intro fixed epsilon times
  have firstDiagonal : OriginalAffectedBondDiagonal hpath first d
      (allEdgeReader hpath first second d fixed block) := by
    intro edgeClass left right
    rw [allEdgeReader_bond hpath first second d fixed block
      (firstClass hpath first second edgeClass) left,
      allEdgeReader_bond hpath first second d fixed block
      (firstClass hpath first second edgeClass) right]
    exact same (firstClass hpath first second edgeClass) left right
  have secondDiagonal : OriginalAffectedBondDiagonal hpath second d
      (allEdgeReader hpath first second d fixed block) := by
    intro edgeClass left right
    rw [allEdgeReader_bond hpath first second d fixed block
      (secondClass hpath first second edgeClass) left,
      allEdgeReader_bond hpath first second d fixed block
      (secondClass hpath first second edgeClass) right]
    exact same (secondClass hpath first second edgeClass) left right
  exact ⟨(actualConsumedEquations_iff_originalAffectedBondDiagonal hpath presentations first
      epsilon (allEdgeReader hpath first second d fixed block, times)).mpr firstDiagonal,
    (actualConsumedEquations_iff_originalAffectedBondDiagonal hpath presentations second
      epsilon (allEdgeReader hpath first second d fixed block, times)).mpr secondDiagonal⟩

end

end Boltzmann.Molecule.OriginalUnionStarSource
