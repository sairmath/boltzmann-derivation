module

public import Boltzmann.Molecule.ActualNestedNativeRootTransport

/-!
# Pointwise consumed equations of the actual native root reader

Every native nested root block reconstructs a constant phase on each
original union bond class. This is a literal coordinate identity: the
selected coordinates and the first-fixed copies both read the SAME
class root, including the FX root of an empty-FF class.

The actual original branch masks therefore vanish pointwise for BOTH
selections, for every supplied original fixed tuple, every real epsilon,
and every signed atom-clock tuple. No vector-volume AE statement is
restricted to a contact measure. Inherited fixed and untouched end
coordinates remain exactly those of the existing original reader.

This removes the consumed-equations premise at the native reader. It
does not assert a contact-fiber disintegration, a mixed-fixed kernel
join, a TOP/BOTTOM identification, or Proposition 8.14 itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativePointwiseConsumed

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.OriginalChainBranchResidual
open ActualMaskedBranchRemainder OriginalUnionClassMeasure OriginalUnionStarSource
open ActualNestedUnionClassAllocation ActualUnionFirstSourceSplit
open ActualNestedRootOutputReadback ActualSecondUnionChainProduct
open ActualNestedNativeRootTransport
open MoleculeData.GeneralCutComponents

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)
  (d : ℕ)

/-- Every literal original bond reads its own native class root. The
rootJoin retains an empty-FF class in the FX root group; no such class
is discarded and no nonemptiness premise is added. -/
theorem blockReader_bond
    (native : NativeBlock data wf first child d)
    (edgeClass : UnionClass wf.linePathWellFormed first
      (originalChildSelection data wf first child))
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)) :
    (blockReader data wf first child d native).2 edgeClass bond =
      rootJoin data wf first child d (native.1.1.2, native.1.2.2) edgeClass := by
  classical
  change (if _ : bond ∈ firstFreeBonds data wf first child edgeClass
    then rootJoin data wf first child d (native.1.1.2, native.1.2.2) edgeClass
    else rootJoin data wf first child d (native.1.1.2, native.1.2.2) edgeClass) = _
  split_ifs <;> rfl

/-- The entire reconstructed original union bond block is pointwise
diagonal within each original maximal class, with no measure premise. -/
theorem blockReader_diagonal
    (native : NativeBlock data wf first child d)
    (edgeClass : UnionClass wf.linePathWellFormed first
      (originalChildSelection data wf first child))
    (left right : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)) :
    (blockReader data wf first child d native).2 edgeClass left =
      (blockReader data wf first child d native).2 edgeClass right := by
  rw [blockReader_bond data wf first child d native edgeClass left,
    blockReader_bond data wf first child d native edgeClass right]

/-- BOTH actual original consumed masks vanish at every native block,
for ALL original fixed phases, real diameters and signed clocks. This
is pointwise and can therefore be evaluated on a genuine contact fiber
without transferring any ambient/vector-only AE assertion. -/
theorem blockReader_consumedEquations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (native : NativeBlock data wf first child d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (times : data.incidence.Atom → ℝ) :
    (∀ coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations first,
      branchPrintedResidual presentations epsilon
        (allEdgeReader wf.linePathWellFormed first
          (originalChildSelection data wf first child) d fixed
          (blockReader data wf first child d native), times) coordinate = 0) ∧
    (∀ coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations
        (originalChildSelection data wf first child),
      branchPrintedResidual presentations epsilon
        (allEdgeReader wf.linePathWellFormed first
          (originalChildSelection data wf first child) d fixed
          (blockReader data wf first child d native), times) coordinate = 0) := by
  have firstDiagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed first d
      (allEdgeReader wf.linePathWellFormed first
        (originalChildSelection data wf first child) d fixed
        (blockReader data wf first child d native)) := by
    intro edgeClass left right
    rw [allEdgeReader_bond wf.linePathWellFormed first
      (originalChildSelection data wf first child) d fixed
      (blockReader data wf first child d native)
      (firstClass wf.linePathWellFormed first
        (originalChildSelection data wf first child) edgeClass) left,
      allEdgeReader_bond wf.linePathWellFormed first
      (originalChildSelection data wf first child) d fixed
      (blockReader data wf first child d native)
      (firstClass wf.linePathWellFormed first
        (originalChildSelection data wf first child) edgeClass) right]
    exact blockReader_diagonal data wf first child d native
      (firstClass wf.linePathWellFormed first
        (originalChildSelection data wf first child) edgeClass) left right
  have secondDiagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed
      (originalChildSelection data wf first child) d
      (allEdgeReader wf.linePathWellFormed first
        (originalChildSelection data wf first child) d fixed
        (blockReader data wf first child d native)) := by
    intro edgeClass left right
    rw [allEdgeReader_bond wf.linePathWellFormed first
      (originalChildSelection data wf first child) d fixed
      (blockReader data wf first child d native)
      (secondClass wf.linePathWellFormed first
        (originalChildSelection data wf first child) edgeClass) left,
      allEdgeReader_bond wf.linePathWellFormed first
      (originalChildSelection data wf first child) d fixed
      (blockReader data wf first child d native)
      (secondClass wf.linePathWellFormed first
        (originalChildSelection data wf first child) edgeClass) right]
    exact blockReader_diagonal data wf first child d native
      (secondClass wf.linePathWellFormed first
        (originalChildSelection data wf first child) edgeClass) left right
  exact ⟨(actualConsumedEquations_iff_originalAffectedBondDiagonal
      wf.linePathWellFormed presentations first epsilon
      (allEdgeReader wf.linePathWellFormed first
        (originalChildSelection data wf first child) d fixed
        (blockReader data wf first child d native), times)).mpr firstDiagonal,
    (actualConsumedEquations_iff_originalAffectedBondDiagonal
      wf.linePathWellFormed presentations (originalChildSelection data wf first child) epsilon
      (allEdgeReader wf.linePathWellFormed first
        (originalChildSelection data wf first child) d fixed
        (blockReader data wf first child d native), times)).mpr secondDiagonal⟩

/-- Direct native joint-state consumer. Original fixed inputs and every
signed clock are the SAME components of the supplied NativeInput. -/
theorem stateReader_consumedEquations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (native : NativeInput data wf first child d) :
    (∀ coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations first,
      branchPrintedResidual presentations epsilon
        (stateReader data wf first child d native) coordinate = 0) ∧
    (∀ coordinate ∈ actualConsumedMask wf.linePathWellFormed presentations
        (originalChildSelection data wf first child),
      branchPrintedResidual presentations epsilon
        (stateReader data wf first child d native) coordinate = 0) :=
  blockReader_consumedEquations data wf first child d presentations native.1.1 native.1.2
    epsilon native.2

end

end Boltzmann.Molecule.ActualNativePointwiseConsumed
