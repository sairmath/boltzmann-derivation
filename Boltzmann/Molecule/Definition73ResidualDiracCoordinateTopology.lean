module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates
public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates
public import Mathlib.Topology.Algebra.Support

/-!
# Topological transport of the exact residual-Dirac coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. The established history and full-real measurable
charts are finite coordinate permutations. Their continuity in both
directions is proved here from the literal coordinate formulas. The
resulting homeomorphisms retain exactly the existing chart functions.

Consequently continuous compactly supported tests pull back to continuous
compactly supported tests in the original history coordinates. This is a
topological assertion, not a consequence of measurable equivalence alone.
The history chart needs no fullness. Fullness is used only for the existing
identification of the original star-edge carrier with all literal edges.
All dimensions and empty carriers are retained, and no diameter restriction
or additional measure assumption occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The existing history reader is continuous for the original product
and function-space topologies; it only reads literal coordinates. -/
theorem continuous_definition73AtomOutputHistoryMeasurableEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Continuous (definition73AtomOutputHistoryMeasurableEquiv (d := d)
      hpath presentations) := by
  change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
    (definition73BottomEndPhaseRestriction state.1,
      fun atom ↦ (presentations atom).kernelOutputCoordinates state))
  unfold definition73BottomEndPhaseRestriction
    RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair
  fun_prop

/-- Reconstruction from the exact bottom and top-output address is also
continuous, including for empty edge, bottom or atom carriers. -/
theorem continuous_definition73AtomOutputHistoryMeasurableEquiv_symm
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Continuous (definition73AtomOutputHistoryMeasurableEquiv (d := d)
      hpath presentations).symm := by
  change Continuous (fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
    (fun edge ↦
      match (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
          hpath presentations).symm edge with
      | .inl bottom => history.1 bottom
      | .inr atomSlot =>
        if atomSlot.2 = 0 then (history.2 atomSlot.1).1.1
        else (history.2 atomSlot.1).1.2,
      fun atom ↦ (history.2 atom).2))
  apply Continuous.prodMk
  · apply continuous_pi
    intro edge
    cases (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
        hpath presentations).symm edge with
    | inl bottom => fun_prop
    | inr atomSlot =>
      by_cases hslot : atomSlot.2 = 0
      · simp only [ite_eq_left hslot]
        fun_prop
      · simp only [ite_eq_right hslot]
        fun_prop
  · fun_prop

/-- The history homeomorphism has exactly the already verified measurable
chart as its underlying equivalence, with no replacement coordinates. -/
def definition73AtomOutputHistoryHomeomorph
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ₜ
      Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) where
  toEquiv := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).toEquiv
  continuous_toFun := continuous_definition73AtomOutputHistoryMeasurableEquiv
    hpath presentations
  continuous_invFun := continuous_definition73AtomOutputHistoryMeasurableEquiv_symm
    hpath presentations

/-- Replacing the full molecule's star-edge carrier by literal edges and
retaining every real time is continuous in the original topologies. -/
theorem continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (hfull : M.IsFull) :
    Continuous (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) hfull) := by
  change Continuous (fun input : Definition73RealAssociatedVariables d M ↦
    ((fun edge ↦ input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)), input.2))
  fun_prop

/-- The inverse full-real chart is the continuous literal star-edge
restriction together with the unchanged complete real-time function. -/
theorem continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_symm
    (hfull : M.IsFull) :
    Continuous (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) hfull).symm := by
  change Continuous (fun input : Definition73AllEdgeRealAssociatedVariables d M ↦
    ((fun edge : Definition73StarEdge M ↦ input.1 edge.1), input.2))
  fun_prop

/-- The exact existing full-real chart is a homeomorphism, so its inverse
preserves the compact-support property under pullback. -/
def definition73FullRealAssociatedVariablesAllEdgeHomeomorph
    (hfull : M.IsFull) :
    Definition73RealAssociatedVariables d M ≃ₜ
      Definition73AllEdgeRealAssociatedVariables d M where
  toEquiv :=
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).toEquiv
  continuous_toFun :=
    continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull
  continuous_invFun :=
    continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_symm hfull

/-- A continuous all-edge test has a continuous pullback to the exact
bottom and atom-output history coordinates. -/
theorem continuous_definition73HistoryPullback
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {test : Definition73AllEdgeRealAssociatedVariables d M → ℝ}
    (htest : Continuous test) :
    Continuous (fun history ↦ test
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)) :=
  htest.comp (continuous_definition73AtomOutputHistoryMeasurableEquiv_symm
    hpath presentations)

/-- Compact support of an all-edge test is transferred using continuity
of both chart directions, not just measurability of the chart. -/
theorem hasCompactSupport_definition73HistoryPullback
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {test : Definition73AllEdgeRealAssociatedVariables d M → ℝ}
    (htest : HasCompactSupport test) :
    HasCompactSupport (fun history ↦ test
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)) :=
  htest.comp_homeomorph (definition73AtomOutputHistoryHomeomorph hpath presentations).symm

/-- Continuous original full-real tests pull back through the literal
all-edge chart and the exact history reconstruction continuously. -/
theorem continuous_definition73FullRealHistoryPullback
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {test : Definition73RealAssociatedVariables d M → ℝ}
    (htest : Continuous test) :
    Continuous (fun history ↦ test
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history))) :=
  (htest.comp
    (continuous_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv_symm hfull)).comp
      (continuous_definition73AtomOutputHistoryMeasurableEquiv_symm hpath presentations)

/-- Original compact support survives the two exact inverse charts because
their composition is a homeomorphism of the genuine finite product spaces. -/
theorem hasCompactSupport_definition73FullRealHistoryPullback
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {test : Definition73RealAssociatedVariables d M → ℝ}
    (htest : HasCompactSupport test) :
    HasCompactSupport (fun history ↦ test
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history))) :=
  (htest.comp_homeomorph
    (definition73FullRealAssociatedVariablesAllEdgeHomeomorph hfull).symm).comp_homeomorph
      (definition73AtomOutputHistoryHomeomorph hpath presentations).symm

end

end Boltzmann.Molecule
