module

public import Boltzmann.Molecule.Cutting.ToyPathCompressionEndpoints
public import Boltzmann.Molecule.Cutting.ToyPathCoreEnds

/-!
# Actual compression bonds for the two path pieces

Every original core line has nonempty occurrences in both selected source
pieces. Their existing adjacent interface identifies their pushout owner.
The literal two-occurrence maximal empty run therefore constructs an actual
native global compression bond. Its endpoints and label retain the original
source injections; no bond is inferred from a count or a label alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere RawIncidence

noncomputable section

private theorem inl_bottom_form (left right : LabeledMolecule)
    (line : left.data.incidence.Line) :
    (left.data.incidence.disjointUnion right.data.incidence).edgeForm
      ((disjointUnionLineEndWellFormed _ _ left.wellFormed.lineEndWellFormed
        right.wellFormed.lineEndWellFormed).bottomEndOf
          (inlLine left.data.incidence right.data.incidence line)).1 =
    left.data.incidence.edgeForm (left.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
  rw [disjointUnion_bottomEndOf_inl _ _ left.wellFormed.lineEndWellFormed
    right.wellFormed.lineEndWellFormed]
  exact disjointUnion_edgeForm_inl _ _ _

private theorem inl_bottom_incidence (left right : LabeledMolecule)
    {line : left.data.incidence.Line} {atom : left.data.incidence.Atom}
    (h : left.data.incidence.EdgeAtAtomOnSide atom .bottom
      (left.wellFormed.lineEndWellFormed.bottomEndOf line).1) :
    (left.data.incidence.disjointUnion right.data.incidence).EdgeAtAtomOnSide
      (inlAtom left.data.incidence right.data.incidence atom) .bottom
      ((disjointUnionLineEndWellFormed _ _ left.wellFormed.lineEndWellFormed
        right.wellFormed.lineEndWellFormed).bottomEndOf
          (inlLine left.data.incidence right.data.incidence line)).1 := by
  have he := congrArg Subtype.val (disjointUnion_bottomEndOf_inl _ _
    left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed line)
  exact he.symm ▸ disjointUnion_edgeAtAtomOnSide_inl _ _ h

private theorem inl_top_incidence (left right : LabeledMolecule)
    {line : left.data.incidence.Line} {atom : left.data.incidence.Atom}
    (h : left.data.incidence.EdgeAtAtomOnSide atom .top
      (left.wellFormed.lineEndWellFormed.topEndOf line).1) :
    (left.data.incidence.disjointUnion right.data.incidence).EdgeAtAtomOnSide
      (inlAtom left.data.incidence right.data.incidence atom) .top
      ((disjointUnionLineEndWellFormed _ _ left.wellFormed.lineEndWellFormed
        right.wellFormed.lineEndWellFormed).topEndOf
          (inlLine left.data.incidence right.data.incidence line)).1 := by
  have he := congrArg Subtype.val (disjointUnion_topEndOf_inl _ _
    left.wellFormed.lineEndWellFormed right.wellFormed.lineEndWellFormed line)
  exact he.symm ▸ disjointUnion_edgeAtAtomOnSide_inl _ _ h

private theorem core_bottom_nonempty (m k : ℕ) (R : Finset ℕ)
    (line : (ToyPathCore.reroot m k R).data.incidence.Line) :
    (ToyPathCore.reroot m k R).data.incidence.edgeForm
      ((ToyPathCore.reroot m k R).wellFormed.lineEndWellFormed.bottomEndOf line).1 ≠
        .emptyEnd := by
  change (if _ then EdgeForm.bond else .nonemptyEnd .free) ≠ .emptyEnd
  split <;> simp

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "seq" => sequence parameters hL m hcap₁ hcap₂
local notation "first" => equation588FirstPositiveLayer (terminalLayer parameters hL)
local notation "last" => equation587TerminalPositiveLayer (terminalLayer parameters hL)
local notation "lowerM" => ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))
local notation "upperM" => ToyPathLocal.upper m 2 {1}
local notation "coreL" => ToyPathCore.reroot m 1 (Finset.Icc 1 (2 * m + 2))
local notation "coreU" => ToyPathCore.reroot m 2 {1}
local notation "iso" => ToyPathIsolated.singleLayerMolecule 1 (2 * m + 2)
local notation "empty₁" => equation588RootedEmptyLineMolecule 2 (2 * m + 3)
local notation "empty₂" => equation588RootedEmptyLineMolecule 2 (2 * m + 4)
local notation "inner" => ToyPathLocal.upperFirst m 2 {1}
set_option quotPrecheck false in
local notation "lowerLine" => inlLine (ToyPathCore.reroot m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence
  (ToyPathIsolated.singleLayerMolecule 1 (2 * m + 2)).data.incidence
set_option quotPrecheck false in
local notation "upperLine" => fun l => inlLine (ToyPathLocal.upperFirst m 2 {1}).data.incidence
  (equation588RootedEmptyLineMolecule 2 (2 * m + 4)).data.incidence
  (inlLine (ToyPathCore.reroot m 2 {1}).data.incidence
    (equation588RootedEmptyLineMolecule 2 (2 * m + 3)).data.incidence l)
set_option quotPrecheck false in
local notation "lowerAtom" => inlAtom (ToyPathCore.reroot m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence
  (ToyPathIsolated.singleLayerMolecule 1 (2 * m + 2)).data.incidence
set_option quotPrecheck false in
local notation "upperAtom" => fun a => inlAtom (ToyPathLocal.upperFirst m 2 {1}).data.incidence
  (equation588RootedEmptyLineMolecule 2 (2 * m + 4)).data.incidence
  (inlAtom (ToyPathCore.reroot m 2 {1}).data.incidence
    (equation588RootedEmptyLineMolecule 2 (2 * m + 3)).data.incidence a)

private theorem core_interface (line : (ToyPathCore.raw m).Line) :
    ((seq).interfaceLineEquiv first last (by rfl)
      ⟨lowerLine line, ToyPathLocal.lower_all_roots m 1 _⟩).1 = upperLine line := by
  apply (upperM).labels.injective
  exact ((seq).interfaceLineEquiv_label first last (by rfl)
    ⟨lowerLine line, ToyPathLocal.lower_all_roots m 1 _⟩).trans
      ((ToyPathLocal.lower_label_core m 1 _ line).trans
        (ToyPathLocal.upper_label_core m 2 {1} line).symm)

private theorem core_owner (line : (ToyPathCore.raw m).Line) :
    equation588PushoutLineMk seq ⟨last, upperLine line⟩ =
      equation588PushoutLineMk seq ⟨first, lowerLine line⟩ := by
  have h := equation588PushoutLineMk_interface_eq seq first last (by rfl)
    ⟨lowerLine line, ToyPathLocal.lower_all_roots m 1 _⟩
  rw [core_interface parameters hL m hcap₁ hcap₂ line] at h
  exact h.symm

private def coreCompressionRun (line : (ToyPathCore.raw m).Line) :
    Equation588MaximalEmptyRunCompression seq
      (equation588PushoutLineMk seq ⟨first, lowerLine line⟩) where
  lower := ⟨⟨first, lowerLine line⟩, rfl⟩
  upper := ⟨⟨last, upperLine line⟩, core_owner parameters hL m hcap₁ hcap₂ line⟩
  lower_lt_upper := by change 1 < 2; decide
  lower_nonempty := by
    change (lowerM).data.incidence.edgeForm
      ((lowerM).wellFormed.lineEndWellFormed.bottomEndOf (lowerLine line)).1 ≠ .emptyEnd
    intro he
    exact core_bottom_nonempty m 1 _ line
      ((inl_bottom_form (coreL) (iso) line).symm.trans he)
  upper_nonempty := by
    change (upperM).data.incidence.edgeForm
      ((upperM).wellFormed.lineEndWellFormed.bottomEndOf (upperLine line)).1 ≠ .emptyEnd
    intro he
    exact core_bottom_nonempty m 2 {1} line
      ((inl_bottom_form (coreU) (empty₁) line).symm.trans
        ((inl_bottom_form (inner) (empty₂) _).symm.trans he))
  interior_empty := by
    intro middle hlo hhi
    change 1 < middle.1.1.1 at hlo
    change middle.1.1.1 < 2 at hhi
    omega

/-- The existing global compression carrier applied to the literal adjacent
nonempty occurrences of an original core line. -/
def coreCompressionBond (line : (ToyPathCore.raw m).Line) :
    Equation588GlobalCompressionBond seq :=
  (equation588GlobalCompressionBondEquivLocal seq).symm
    ⟨_, coreCompressionRun parameters hL m hcap₁ hcap₂ line⟩

private theorem coreCompressionBond_run (line : (ToyPathCore.raw m).Line) :
    equation588GlobalCompressionBondRun
      (coreCompressionBond parameters hL m hcap₁ hcap₂ line) =
        coreCompressionRun parameters hL m hcap₁ hcap₂ line :=
  (equation588MaximalEmptyGapEquivCompression seq _).right_inv _

/-- Both occurrences are the actual native injections of this same original
core line in pieces 1 and 2. -/
theorem coreCompressionBond_lines (line : (ToyPathCore.raw m).Line) :
    (equation588GlobalCompressionBondRun
      (coreCompressionBond parameters hL m hcap₁ hcap₂ line)).lower.1 =
        ⟨first, lowerLine line⟩ ∧
    (equation588GlobalCompressionBondRun
      (coreCompressionBond parameters hL m hcap₁ hcap₂ line)).upper.1 =
        ⟨last, upperLine line⟩ := by
  rw [coreCompressionBond_run]
  exact ⟨rfl, rfl⟩

/-- The actual global compression edge is owned by the original lower-piece
core line after the native candidate line map. -/
theorem coreCompressionBond_owner (line : (ToyPathCore.raw m).Line) :
    (equation588CandidateRawIncidence seq).lineOfEdge
      (equation588CandidateRawCompressionBondEdge
        (coreCompressionBond parameters hL m hcap₁ hcap₂ line)) =
      equation588PieceLineToCandidateRaw seq first (lowerLine line) := by
  rw [equation588CandidateRawCompressionBondEdge,
    Section15StructuralEngine.equation588CandidateRawCompressionBondEdge,
    Section15StructuralEngine.equation588CandidateRawIncidence_lineOfEdge_naming]
  rfl

/-- The source label is retained on this actual compression edge's owner. -/
theorem coreCompressionBond_label (line : (ToyPathCore.raw m).Line) :
    (candidate parameters hL m hcap₁ hcap₂).labels
      ((equation588CandidateRawIncidence seq).lineOfEdge
        (equation588CandidateRawCompressionBondEdge
          (coreCompressionBond parameters hL m hcap₁ hcap₂ line))) =
      line.val.val + 1 := by
  rw [coreCompressionBond_owner]
  change equation588CandidateLineLabeling seq _
    (equation588PushoutLineEquivIdentity seq
      (equation588PushoutLineMk seq ⟨first, lowerLine line⟩)) = _
  rw [equation588CandidateLineLabeling_mk]
  exact ToyPathLocal.lower_label_core m 1 _ line

/-- The selected upper bottom port and lower top port have exactly the
original core end atoms supplied by their actual end-edge incidences.
The native candidate parent is upstairs and its child downstairs. -/
theorem coreCompressionBond_endpoints (line : (ToyPathCore.raw m).Line)
    {bottom top : (ToyPathCore.raw m).Atom}
    (hbottom : (ToyPathCore.raw m).EdgeAtAtomOnSide bottom .bottom
      ((ToyPathCore.linePathWellFormed m).lineEnds.bottomEndOf line).1)
    (htop : (ToyPathCore.raw m).EdgeAtAtomOnSide top .top
      ((ToyPathCore.linePathWellFormed m).lineEnds.topEndOf line).1) :
    equation588CandidateRawCompressionBondParentAtom
      (coreCompressionBond parameters hL m hcap₁ hcap₂ line) =
        equation588CandidateRawAtom (sequence := seq) last (upperAtom bottom) ∧
    equation588CandidateRawCompressionBondChildAtom
      (coreCompressionBond parameters hL m hcap₁ hcap₂ line) =
        equation588CandidateRawAtom (sequence := seq) first (lowerAtom top) := by
  obtain ⟨l, u, p, q, hl, hu, _hpl, _hpu, _hlabel, hchild, hparent, hc, hp⟩ :=
    candidate_compression_endpoints parameters hL m hcap₁ hcap₂
      (coreCompressionBond parameters hL m hcap₁ hcap₂ line)
  have hlines := coreCompressionBond_lines parameters hL m hcap₁ hcap₂ line
  have hleq : l = lowerLine line := eq_of_heq (Sigma.mk.inj (hl.symm.trans hlines.1)).2
  have hueq : u = upperLine line := eq_of_heq (Sigma.mk.inj (hu.symm.trans hlines.2)).2
  have hchild' : (lowerM).data.incidence.EdgeAtAtomOnSide
      ((lowerM).data.incidence.portAtom p) .top
      ((lowerM).wellFormed.lineEndWellFormed.topEndOf (lowerLine line)).1 :=
    hleq ▸ hchild
  have hparent' : (upperM).data.incidence.EdgeAtAtomOnSide
      ((upperM).data.incidence.portAtom q) .bottom
      ((upperM).wellFormed.lineEndWellFormed.bottomEndOf (upperLine line)).1 :=
    hueq ▸ hparent
  have hcAtom : (lowerM).data.incidence.portAtom p = lowerAtom top :=
    (lowerM).wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hchild'
      (inl_top_incidence (coreL) (iso) htop)
  have hpAtom : (upperM).data.incidence.portAtom q = upperAtom bottom :=
    (upperM).wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hparent'
      (inl_bottom_incidence (inner) (empty₂)
        (inl_bottom_incidence (coreU) (empty₁) hbottom))
  exact ⟨hp.trans (congrArg (equation588CandidateRawAtom (sequence := seq) last) hpAtom),
    hc.trans (congrArg (equation588CandidateRawAtom (sequence := seq) first) hcAtom)⟩

end
end Boltzmann.Molecule.ToyPathSequence
