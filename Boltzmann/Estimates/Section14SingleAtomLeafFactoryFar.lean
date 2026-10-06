module

public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarOuter

/-!
# The far `{33A}` pair bound on sided leaves (node B5r, H1)

Locked arXiv:2408.07818v3, Proposition 9.3(1), (9.22) and (9.25)--(9.29) (printed pp. 78--79),
Proposition 9.1(1) (printed p. 75), Section 14.3 Points 3 and 5 (printed pp. 176--177).

A far `{33A}` pair of a sided spine is integrated as two consecutive single-atom leaves (the
`pairBound` of the Section 14.3 word fold): first the `{3}` leaf `first` with its one-sided kernel
at the boundary `fixed₁`, then, at the boundary `boundary y` built from the first leaf's state
`y` (the copy of its bond edge `bondEdge` and the pair's other fixed end `own`), the `{2}` leaf
`second` with its one-sided kernel (`section14_far_thirtyThreeA_pair_bound`) or with B4's pinned
O kernel (`section14_far_thirtyThreeA_pinned_pair_bound`). Each step carries its localized
supported terminal factor `section14LeafFactor` and its own normalization. In the FAR case
(`nearThreshold d ε < dist x₁ x_own`) and for every `ε ≤ tubeThreshold d T`, a threshold
depending only on `d` and the clock bound `T`:

`a₁ ∫⁻ E₁ y · (a₂ ∫⁻ E₂ dK₂(boundary y)) dK₁(fixed₁) ≤ ε^υ |log ε|^((d+1) max 0 Cv + 4)`,
`υ = initialLinkUpsilon d`.

The `{2}` step is at most the indicator of its contact support (`..._two_leaf_contact_bound`), and
the `{3}` step against that indicator pays the tube bound (`section14_far_pair_outer_bound`, with
exponent `+ 3`; one more logarithm absorbs nothing and gives the requested `+ 4`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MixedFixedRootComposition ActualNativeFreeSpine Section14FixedTopCutStepLaw
open Section14SingleAtomLeafFactory
open Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport
open Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
open scoped ENNReal

noncomputable section

/-- One more logarithm below the tube threshold. -/
private theorem tube_log_succ {d : ℕ} {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T) (Cv : ℝ) :
    ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  obtain ⟨logBound, _⟩ := log_bound_of_le_tubeThreshold he hsmall
  have hL : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans logBound
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg he.le _)
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- **The far `{33A}` pair bound, one-sided `{2}` leaf.** -/
theorem section14_far_thirtyThreeA_pair_bound
    {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T) {beta : ℝ} (hbeta : 0 ≤ beta)
    (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    -- the `{3}` leaf (outer step)
    (first : MoleculeData) (fwf : first.WellFormed)
    (firstNoEmpty : ∀ edge : first.incidence.Edge, first.incidence.edgeForm edge ≠ .emptyEnd)
    (firstShape : first.incidence.PieceIsThree Finset.univ Finset.univ)
    (firstSide : Side) (firstSided : FixedEndsOnSide first firstSide)
    (firstWindow : max 1 (first.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (fixedEnd bondEdge : first.incidence.Edge)
    (fixedEndMem : fixedEnd ∈ first.incidence.fixedEndEdges) (bondNotFixed : bondEdge ≠ fixedEnd)
    (legal : ∀ atom : first.incidence.Atom, first.incidence.atomKind atom = .O →
      first.incidence.lineOfEdge bondEdge ≠ first.incidence.lineOfEdge fixedEnd)
    (family₁ : first.incidence.Definition73AtomBranchPresentationFamily)
    (centers₁ : first.incidence.Edge → Position d) (radius₁ : ℝ)
    -- the `{2}` leaf (inner step), one-sided
    (second : MoleculeData) (swf : second.WellFormed)
    (secondNoEmpty : ∀ edge : second.incidence.Edge, second.incidence.edgeForm edge ≠ .emptyEnd)
    (secondShape : second.incidence.PieceIsTwo Finset.univ Finset.univ)
    (secondSide : Side) (secondSided : FixedEndsOnSide second secondSide)
    (secondWindow : max 1 (second.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (copyEdge ownEdge : second.incidence.Edge)
    (copyMem : copyEdge ∈ second.incidence.fixedEndEdges)
    (ownMem : ownEdge ∈ second.incidence.fixedEndEdges) (distinct : copyEdge ≠ ownEdge)
    (family₂ : second.incidence.Definition73AtomBranchPresentationFamily)
    (centers₂ : second.incidence.Edge → Position d) (radius₂ : ℝ)
    -- the boundary: the first leaf's fixed tuple, the copy of its bond, the own fixed end
    (fixed₁ : Definition73FixedPhaseConfiguration d first.incidence) (own : PhasePoint d)
    (boundary : Definition73AllEdgeRealAssociatedVariables d first.incidence →
      Definition73FixedPhaseConfiguration d second.incidence)
    (copyRead : ∀ y, boundary y ⟨copyEdge, copyMem⟩ = y.1 bondEdge)
    (ownRead : ∀ y, boundary y ⟨ownEdge, ownMem⟩ = own)
    (far : RawIncidence.nearThreshold d epsilon < dist (fixed₁ ⟨fixedEnd, fixedEndMem⟩).1 own.1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d first.incidence epsilon) *
        (∫⁻ y, section14LeafFactor first family₁ tau epsilon beta centers₁ radius₁ speed y *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
              ∫⁻ y', section14LeafFactor second family₂ tau epsilon beta centers₂ radius₂ speed y'
                ∂fixedSideKernel second swf (canonicalFamily swf) secondSide d epsilon (boundary y))
          ∂fixedSideKernel first fwf (canonicalFamily fwf) firstSide d epsilon fixed₁) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  have innerContact (y : Definition73AllEdgeRealAssociatedVariables d first.incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
          (∫⁻ y', section14LeafFactor second family₂ tau epsilon beta centers₂ radius₂ speed y'
            ∂fixedSideKernel second swf (canonicalFamily swf) secondSide d epsilon (boundary y)) ≤
        (lineContactPairs epsilon (-T) T ∩
            {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
          (y.1 bondEdge, own) := by
    have contact := section14_two_leaf_contact_bound (by omega : 0 < d) tau he beta speed second swf
      secondNoEmpty secondShape secondSide secondSided secondWindow copyEdge ownEdge copyMem
      ownMem distinct family₂ centers₂ radius₂ (boundary y)
    rw [copyRead y, ownRead y] at contact
    exact contact
  exact (section14_far_pair_outer_bound hd tau he hsmall hbeta Cv speed speedCap first fwf
    firstNoEmpty firstShape firstSide firstSided firstWindow fixedEnd bondEdge fixedEndMem
    bondNotFixed legal family₁ centers₁ radius₁ fixed₁ own _ innerContact far).trans
    (tube_log_succ he hsmall Cv)

/-- **The far `{33A}` pair bound, pinned O `{2}` leaf** (B4's O-site leaf with a fixed top end). -/
theorem section14_far_thirtyThreeA_pinned_pair_bound
    {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T) {beta : ℝ} (hbeta : 0 ≤ beta)
    (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    -- the `{3}` leaf (outer step)
    (first : MoleculeData) (fwf : first.WellFormed)
    (firstNoEmpty : ∀ edge : first.incidence.Edge, first.incidence.edgeForm edge ≠ .emptyEnd)
    (firstShape : first.incidence.PieceIsThree Finset.univ Finset.univ)
    (firstSide : Side) (firstSided : FixedEndsOnSide first firstSide)
    (firstWindow : max 1 (first.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (fixedEnd bondEdge : first.incidence.Edge)
    (fixedEndMem : fixedEnd ∈ first.incidence.fixedEndEdges) (bondNotFixed : bondEdge ≠ fixedEnd)
    (legal : ∀ atom : first.incidence.Atom, first.incidence.atomKind atom = .O →
      first.incidence.lineOfEdge bondEdge ≠ first.incidence.lineOfEdge fixedEnd)
    (family₁ : first.incidence.Definition73AtomBranchPresentationFamily)
    (centers₁ : first.incidence.Edge → Position d) (radius₁ : ℝ)
    -- the `{2}` leaf (inner step), pinned O
    (second : MoleculeData) (swf : second.WellFormed)
    (secondNoEmpty : ∀ edge : second.incidence.Edge, second.incidence.edgeForm edge ≠ .emptyEnd)
    (secondShape : second.incidence.PieceIsTwo Finset.univ Finset.univ)
    (hasTop : ∃ edge : second.incidence.Edge,
      edge ∈ second.incidence.fixedEndEdges ∧ second.incidence.IsTopEnd edge)
    (hasBottom : ∃ edge : second.incidence.Edge,
      edge ∈ second.incidence.fixedEndEdges ∧ second.incidence.IsBottomEnd edge)
    (secondWindow : max 1 (second.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (copyEdge ownEdge : second.incidence.Edge)
    (copyMem : copyEdge ∈ second.incidence.fixedEndEdges)
    (ownMem : ownEdge ∈ second.incidence.fixedEndEdges) (distinct : copyEdge ≠ ownEdge)
    (family₂ : second.incidence.Definition73AtomBranchPresentationFamily)
    (centers₂ : second.incidence.Edge → Position d) (radius₂ : ℝ)
    -- the boundary: the first leaf's fixed tuple, the copy of its bond, the own fixed end
    (fixed₁ : Definition73FixedPhaseConfiguration d first.incidence) (own : PhasePoint d)
    (boundary : Definition73AllEdgeRealAssociatedVariables d first.incidence →
      Definition73FixedPhaseConfiguration d second.incidence)
    (copyRead : ∀ y, boundary y ⟨copyEdge, copyMem⟩ = y.1 bondEdge)
    (ownRead : ∀ y, boundary y ⟨ownEdge, ownMem⟩ = own)
    (far : RawIncidence.nearThreshold d epsilon < dist (fixed₁ ⟨fixedEnd, fixedEndMem⟩).1 own.1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d first.incidence epsilon) *
        (∫⁻ y, section14LeafFactor first family₁ tau epsilon beta centers₁ radius₁ speed y *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
              ∫⁻ y', section14LeafFactor second family₂ tau epsilon beta centers₂ radius₂ speed y'
                ∂pinnedOKernel second swf d epsilon (boundary y))
          ∂fixedSideKernel first fwf (canonicalFamily fwf) firstSide d epsilon fixed₁) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  have innerContact (y : Definition73AllEdgeRealAssociatedVariables d first.incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
          (∫⁻ y', section14LeafFactor second family₂ tau epsilon beta centers₂ radius₂ speed y'
            ∂pinnedOKernel second swf d epsilon (boundary y)) ≤
        (lineContactPairs epsilon (-T) T ∩
            {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
          (y.1 bondEdge, own) := by
    have contact := section14_pinned_two_leaf_contact_bound (by omega : 0 < d) tau he beta speed
      second swf secondNoEmpty secondShape hasTop hasBottom secondWindow copyEdge ownEdge copyMem
      ownMem distinct family₂ centers₂ radius₂ (boundary y)
    rw [copyRead y, ownRead y] at contact
    exact contact
  exact (section14_far_pair_outer_bound hd tau he hsmall hbeta Cv speed speedCap first fwf
    firstNoEmpty firstShape firstSide firstSided firstWindow fixedEnd bondEdge fixedEndMem
    bondNotFixed legal family₁ centers₁ radius₁ fixed₁ own _ innerContact far).trans
    (tube_log_succ he hsmall Cv)

end

end Boltzmann.HardSphere
