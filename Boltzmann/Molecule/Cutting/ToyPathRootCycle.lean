module

public import Boltzmann.Molecule.Cutting.ToyPathCandidate
public import Boltzmann.Molecule.Cutting.ToyPathCompressionExists
public import Boltzmann.Molecule.Cutting.ToyPathCoreEnds
public import Boltzmann.Molecule.Cutting.ToyLineCycleOwner
public import Boltzmann.HardSphere.Equation588CandidateLayerIncidenceEquiv

/-!
# The original main root meets a cycle in the closed path prefix

The rank-zero compression bond is closed by the actual rank-one line.
Both its endpoints retain their original source atoms. The different
original line labels ensure that the rank-one traversal avoids this
rank-zero bond. The resulting conclusion is the existing line-cycle
predicate on the unchanged closed prefix `[1,2]`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open RawIncidence

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "S" => sequence parameters hL m hcap₁ hcap₂
local notation "M" => candidate parameters hL m hcap₁ hcap₂
local notation "firstPiece" => equation588FirstPositiveLayer (terminalLayer parameters hL)
local notation "lastPiece" => equation587TerminalPositiveLayer (terminalLayer parameters hL)
local notation "coreL" => ToyPathCore.reroot m 1 (Finset.Icc 1 (2 * m + 2))
local notation "extraL" => ToyPathIsolated.singleLayerMolecule 1 (2 * m + 2)
local notation "coreU" => ToyPathCore.reroot m 2 {1}
local notation "extraU₁" => equation588RootedEmptyLineMolecule 2 (2 * m + 3)
local notation "extraU₂" => equation588RootedEmptyLineMolecule 2 (2 * m + 4)
local notation "innerU" => ToyPathLocal.upperFirst m 2 {1}
set_option quotPrecheck false in
local notation "lowerLine" => inlLine (coreL).data.incidence (extraL).data.incidence
set_option quotPrecheck false in
local notation "lowerAtom" => inlAtom (coreL).data.incidence (extraL).data.incidence
set_option quotPrecheck false in
local notation "upperLine" => (fun line : (ToyPathCore.raw m).Line =>
  inlLine (innerU).data.incidence (extraU₂).data.incidence
    (inlLine (coreU).data.incidence (extraU₁).data.incidence line))
set_option quotPrecheck false in
local notation "upperAtom" => (fun atom : (ToyPathCore.raw m).Atom =>
  inlAtom (innerU).data.incidence (extraU₂).data.incidence
    (inlAtom (coreU).data.incidence (extraU₁).data.incidence atom))
local notation "candidateLine" => (fun line : (ToyPathCore.raw m).Line =>
  equation588PieceLineToCandidateRaw S firstPiece (lowerLine line))

private theorem onLine_inl (left right : RawIncidence)
    {a : left.Atom} {line : left.Line} (h : left.AtomOnLine a line) :
    (disjointUnion left right).AtomOnLine (inlAtom left right a) (inlLine left right line) := by
  obtain ⟨p, ha, hl⟩ := h
  refine ⟨inlPort left right p, ?_, ?_⟩
  · rw [disjointUnion_portAtom_inl, ha]
  · rw [disjointUnion_portEdge_inl, disjointUnion_lineOfEdge_inl, hl]

private theorem lower_line_label (line : (ToyPathCore.raw m).Line) :
    (M).labels (candidateLine line) = line.val.val + 1 :=
  (equation588CandidateLineLabeling_mk S
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂) ⟨firstPiece, lowerLine line⟩).trans
      (ToyPathLocal.lower_label_core m 1 (Finset.Icc 1 (2 * m + 2)) line)

private theorem upper_line_eq_lower (line : (ToyPathCore.raw m).Line) :
    equation588PieceLineToCandidateRaw S lastPiece (upperLine line) = candidateLine line := by
  apply (M).labels.injective
  calc
    (M).labels (equation588PieceLineToCandidateRaw S lastPiece (upperLine line)) =
        (ToyPathLocal.upper m 2 {1}).labels (upperLine line) :=
      equation588CandidateLineLabeling_mk S
        (inheritedLabelKernel parameters hL m hcap₁ hcap₂) ⟨lastPiece, upperLine line⟩
    _ = line.val.val + 1 := ToyPathLocal.upper_label_core m 2 {1} line
    _ = (M).labels (candidateLine line) :=
      (lower_line_label parameters hL m hcap₁ hcap₂ line).symm

private theorem lower_core_on_line {a : (ToyPathCore.raw m).Atom}
    {line : (ToyPathCore.raw m).Line} (h : (ToyPathCore.raw m).AtomOnLine a line) :
    (M).data.incidence.AtomOnLine (equation588CandidateRawAtom (sequence := S)
      firstPiece (lowerAtom a)) (candidateLine line) :=
  (equation588CandidateRaw_atomOnLine_encoded_iff S firstPiece
    (lowerAtom a) (lowerLine line)).mpr
      (onLine_inl (coreL).data.incidence (extraL).data.incidence h)

private theorem upper_core_on_line {a : (ToyPathCore.raw m).Atom}
    {line : (ToyPathCore.raw m).Line} (h : (ToyPathCore.raw m).AtomOnLine a line) :
    (M).data.incidence.AtomOnLine (equation588CandidateRawAtom (sequence := S)
      lastPiece (upperAtom a)) (candidateLine line) := by
  have hon := (equation588CandidateRaw_atomOnLine_encoded_iff S lastPiece
    (upperAtom a) (upperLine line)).mpr
      (onLine_inl (innerU).data.incidence (extraU₂).data.incidence
        (onLine_inl (coreU).data.incidence (extraU₁).data.incidence h))
  rw [upper_line_eq_lower parameters hL m hcap₁ hcap₂ line] at hon
  exact hon


/-- The actual rank-zero root line meets a cycle in the original closed
prefix. The witnessing erased edge is its native compression bond; the
retained alternate path lies on the distinct original rank-one line. -/
theorem candidate_main_root_cycle (hm : 1 ≤ m)
    (orientation : (M).data.incidence.BondOrientationWellFormed) :
    (M).data.incidence.LineConnectedToCycleWithin orientation
      ((M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom
        (M).data.layers.bounds.top)
      (candidateLine (ToyPathCore.line m 0)) := by
  classical
  let A := (M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom
    (M).data.layers.bounds.top
  have hall (a : (M).data.incidence.Atom) : a ∈ A := by
    exact ((M).data.layers.mem_toySelectedAtoms _ _ a).mpr
      (Finset.mem_Icc.mp ((M).data.layers.atomLayer a).property)
  let bond := coreCompressionBond parameters hL m hcap₁ hcap₂ (ToyPathCore.line m 0)
  have hvia := equation588CandidateRawCompressionBond_parentVia bond
  let edge : (M).data.incidence.BondEdge :=
    ⟨equation588CandidateRawCompressionBondEdge bond, hvia.1⟩
  let selected : (M).data.incidence.BondIn orientation A :=
    ⟨edge, ((M).data.incidence.mem_bondsWithin orientation A edge).mpr ⟨hall _, hall _⟩⟩
  let parent : (M).data.incidence.AtomIn A := ⟨orientation.parentAtom edge, hall _⟩
  let child : (M).data.incidence.AtomIn A := ⟨orientation.childAtom edge, hall _⟩
  have hends := coreCompressionBond_endpoints parameters hL m hcap₁ hcap₂
    (ToyPathCore.line m 0)
    ((ToyPathCore.bottomEndOf_left_at_iff m _).mpr rfl)
    ((ToyPathCore.topEndOf_left_at_iff m _).mpr rfl)
  have hp : parent.1 = equation588CandidateRawAtom (sequence := S) lastPiece
      (upperAtom (ToyPathCore.atom m 0)) :=
    ((M).wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      (orientation.parentVia_endpoints edge).2.1 hvia.2.1).trans hends.1
  have hc : child.1 = equation588CandidateRawAtom (sequence := S) firstPiece
      (lowerAtom (ToyPathCore.atom m 0)) :=
    ((M).wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      (orientation.parentVia_endpoints edge).2.2 hvia.2.2).trans hends.2
  let other := candidateLine (ToyPathCore.line m ⟨1, by omega⟩)
  have howner : (M).data.incidence.lineOfEdge selected.1.1 ≠ other := by
    intro heq
    have h := congrArg (M).labels heq
    have hzero := coreCompressionBond_label parameters hL m hcap₁ hcap₂
      (ToyPathCore.line m 0)
    have hone := lower_line_label parameters hL m hcap₁ hcap₂
      (ToyPathCore.line m ⟨1, by omega⟩)
    change (M).labels ((M).data.incidence.lineOfEdge selected.1.1) = 1 at hzero
    change (M).labels other = 2 at hone
    omega
  have hpOther : (M).data.incidence.AtomOnLine parent.1 other := by
    rw [hp]
    exact upper_core_on_line parameters hL m hcap₁ hcap₂ (ToyPathCore.atom_on_right m 0)
  have hcOther : (M).data.incidence.AtomOnLine child.1 other := by
    rw [hc]
    exact lower_core_on_line parameters hL m hcap₁ hcap₂ (ToyPathCore.atom_on_right m 0)
  have hpRoot : (M).data.incidence.AtomOnLine parent.1
      (candidateLine (ToyPathCore.line m 0)) := by
    rw [hp]
    exact upper_core_on_line parameters hL m hcap₁ hcap₂ (ToyPathCore.atom_on_left m 0)
  exact (M).data.layers.toy_lineConnectedToCycleWithin_of_other_owner
    (M).wellFormed.layerWellFormed (M).wellFormed.linePathWellFormed
    orientation A (fun _ _ middle _ _ _ _ => hall middle) selected parent child rfl
    other (candidateLine (ToyPathCore.line m 0)) howner hpOther hcOther hpRoot

/-- Any actual candidate line whose original natural label is `1` is the
same main root line, and therefore satisfies the original cycle alternative
in the same closed prefix. -/
theorem candidate_label_one_line_cycle (hm : 1 ≤ m)
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    (line : (M).data.incidence.Line) (hlabel : (M).labels line = 1) :
    (M).data.incidence.LineConnectedToCycleWithin orientation
      ((M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom
        (M).data.layers.bounds.top) line := by
  have hroot : (M).labels (candidateLine (ToyPathCore.line m 0)) = 1 :=
    lower_line_label parameters hL m hcap₁ hcap₂ (ToyPathCore.line m 0)
  have heq := (M).labels.injective (hlabel.trans hroot.symm)
  subst line
  exact candidate_main_root_cycle parameters hL m hcap₁ hcap₂ hm orientation

end
end Boltzmann.Molecule.ToyPathSequence
