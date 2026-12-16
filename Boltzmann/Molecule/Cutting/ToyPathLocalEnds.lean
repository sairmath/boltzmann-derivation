module

public import Boltzmann.Molecule.Cutting.ToyPathLocalIncidence
public import Boltzmann.Molecule.Cutting.ToyPathCoreEnds

/-!
# Matched original end atoms of the two native path pieces

The upper empty summands contain no atoms. Every matched nonempty upper
end therefore belongs to its original core line. Its retained label
identifies that same core rank in the lower native union. The original
core first/last-end theorem then distinguishes two matched lines from
their ordered pair of actual source atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathLocal

open Boltzmann.HardSphere
open RawIncidence

private theorem inl_incidence_source (left right : RawIncidence)
    {a : (disjointUnion left right).Atom} {side : Side} {e : left.Edge}
    (h : (disjointUnion left right).EdgeAtAtomOnSide a side (inlEdge left right e)) :
    ∃ source : left.Atom, a = inlAtom left right source ∧
      left.EdgeAtAtomOnSide source side e := by
  obtain ⟨p, hpa, hps, hpe⟩ :=
    ((disjointUnion left right).edgeAtAtomOnSide_iff _ _ _).mp h
  obtain ⟨q, rfl, hqe⟩ := exists_eq_inlPort_of_portEdge_eq_inl left right hpe
  refine ⟨left.portAtom q, ?_, ?_⟩
  · simpa [inlPort, inlAtom] using hpa.symm
  · exact (left.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨q, rfl, by simpa [inlPort] using hps, hqe⟩

private theorem inl_bottom_source (left right : RawIncidence)
    (hleft : left.LineEndWellFormed) (hright : right.LineEndWellFormed)
    {a : (disjointUnion left right).Atom} (l : left.Line)
    (h : (disjointUnion left right).EdgeAtAtomOnSide a .bottom
      ((disjointUnionLineEndWellFormed left right hleft hright).bottomEndOf
        (inlLine left right l)).1) :
    ∃ source : left.Atom, a = inlAtom left right source ∧
      left.EdgeAtAtomOnSide source .bottom (hleft.bottomEndOf l).1 := by
  have he := congrArg Subtype.val (disjointUnion_bottomEndOf_inl left right hleft hright l)
  change _ = inlEdge left right (hleft.bottomEndOf l).1 at he
  rw [he] at h
  exact inl_incidence_source left right h

private theorem inl_top_source (left right : RawIncidence)
    (hleft : left.LineEndWellFormed) (hright : right.LineEndWellFormed)
    {a : (disjointUnion left right).Atom} (l : left.Line)
    (h : (disjointUnion left right).EdgeAtAtomOnSide a .top
      ((disjointUnionLineEndWellFormed left right hleft hright).topEndOf
        (inlLine left right l)).1) :
    ∃ source : left.Atom, a = inlAtom left right source ∧
      left.EdgeAtAtomOnSide source .top (hleft.topEndOf l).1 := by
  have he := congrArg Subtype.val (disjointUnion_topEndOf_inl left right hleft hright l)
  change _ = inlEdge left right (hleft.topEndOf l).1 at he
  rw [he] at h
  exact inl_incidence_source left right h

private theorem upper_bottom_core (m k : ℕ) (R : Finset ℕ)
    (l : (upper m k R).data.incidence.Line)
    (a : (upper m k R).data.incidence.Atom)
    (h : (upper m k R).data.incidence.EdgeAtAtomOnSide a .bottom
      ((upper m k R).wellFormed.lineEndWellFormed.bottomEndOf l).1) :
    ∃ (sourceLine : (ToyPathCore.raw m).Line) (sourceAtom : (ToyPathCore.raw m).Atom),
      l = inlLine (upperFirst m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
        (inlLine (ToyPathCore.reroot m k R).data.incidence
          (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence sourceLine) ∧
      a = inlAtom (upperFirst m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
        (inlAtom (ToyPathCore.reroot m k R).data.incidence
          (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence sourceAtom) ∧
      (ToyPathCore.raw m).EdgeAtAtomOnSide sourceAtom .bottom
        ((ToyPathCore.linePathWellFormed m).lineEnds.bottomEndOf sourceLine).1 := by
  have hon : (upper m k R).data.incidence.AtomOnLine a l := by
    obtain ⟨p, hpa, _, hpe⟩ :=
      ((upper m k R).data.incidence.edgeAtAtomOnSide_iff _ _ _).mp h
    exact ⟨p, hpa, hpe ▸ (upper m k R).wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf l⟩
  rcases atomOnLine_disjointUnion_cases (upperFirst m k R).data.incidence
      (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence hon with
    ⟨innerAtom, innerLine, _ha, hl, hinner⟩ | ⟨emptyAtom, _⟩
  · rcases atomOnLine_disjointUnion_cases (ToyPathCore.reroot m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence hinner with
      ⟨coreAtom, coreLine, _hai, hli, _hcore⟩ | ⟨emptyAtom, _⟩
    · rw [hl] at h
      obtain ⟨aInner, haInner, hInner⟩ := inl_bottom_source
        (upperFirst m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
        (upperFirst m k R).wellFormed.lineEndWellFormed
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).wellFormed.lineEndWellFormed
        innerLine h
      rw [hli] at hInner
      obtain ⟨aCore, haCore, hCore⟩ := inl_bottom_source
        (ToyPathCore.reroot m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence
        (ToyPathCore.reroot m k R).wellFormed.lineEndWellFormed
        (equation588RootedEmptyLineMolecule k (2 * m + 3)).wellFormed.lineEndWellFormed
        coreLine hInner
      exact ⟨coreLine, aCore, hl.trans (congrArg _ hli),
        haInner.trans (congrArg _ haCore), hCore⟩
    · exact Fin.elim0 emptyAtom.val
  · exact Fin.elim0 emptyAtom.val

private theorem matched_end_core (m kL kU : ℕ) (RL RU : Finset ℕ)
    (l : (lower m kL RL).data.incidence.Line)
    (u : (upper m kU RU).data.incidence.Line)
    (child : (lower m kL RL).data.incidence.Atom)
    (parent : (upper m kU RU).data.incidence.Atom)
    (hlabel : (lower m kL RL).labels l = (upper m kU RU).labels u)
    (hchild : (lower m kL RL).data.incidence.EdgeAtAtomOnSide child .top
      ((lower m kL RL).wellFormed.lineEndWellFormed.topEndOf l).1)
    (hparent : (upper m kU RU).data.incidence.EdgeAtAtomOnSide parent .bottom
      ((upper m kU RU).wellFormed.lineEndWellFormed.bottomEndOf u).1) :
    ∃ (coreLine : (ToyPathCore.raw m).Line) (first last : (ToyPathCore.raw m).Atom),
      l = inlLine (ToyPathCore.reroot m kL RL).data.incidence
        (ToyPathIsolated.singleLayerMolecule kL (2 * m + 2)).data.incidence coreLine ∧
      child = inlAtom (ToyPathCore.reroot m kL RL).data.incidence
        (ToyPathIsolated.singleLayerMolecule kL (2 * m + 2)).data.incidence last ∧
      parent = inlAtom (upperFirst m kU RU).data.incidence
        (equation588RootedEmptyLineMolecule kU (2 * m + 4)).data.incidence
        (inlAtom (ToyPathCore.reroot m kU RU).data.incidence
          (equation588RootedEmptyLineMolecule kU (2 * m + 3)).data.incidence first) ∧
      (ToyPathCore.raw m).EdgeAtAtomOnSide first .bottom
        ((ToyPathCore.linePathWellFormed m).lineEnds.bottomEndOf coreLine).1 ∧
      (ToyPathCore.raw m).EdgeAtAtomOnSide last .top
        ((ToyPathCore.linePathWellFormed m).lineEnds.topEndOf coreLine).1 := by
  obtain ⟨coreLine, first, hu, hp, hfirst⟩ := upper_bottom_core m kU RU u parent hparent
  have hl : l = inlLine (ToyPathCore.reroot m kL RL).data.incidence
      (ToyPathIsolated.singleLayerMolecule kL (2 * m + 2)).data.incidence coreLine := by
    apply (lower m kL RL).labels.injective
    rw [hlabel, hu, upper_label_core, lower_label_core]
  rw [hl] at hchild
  obtain ⟨last, hc, hlast⟩ := inl_top_source
    (ToyPathCore.reroot m kL RL).data.incidence
    (ToyPathIsolated.singleLayerMolecule kL (2 * m + 2)).data.incidence
    (ToyPathCore.reroot m kL RL).wellFormed.lineEndWellFormed
    (ToyPathIsolated.singleLayerMolecule kL (2 * m + 2)).wellFormed.lineEndWellFormed
    coreLine hchild
  exact ⟨coreLine, first, last, hl, hc, hp, hfirst, hlast⟩

/-- The equal-label matching of original source ends is injective in its
ordered source-atom pair. Both source-side incidences are explicit. -/
theorem matched_end_pair_unique (m : ℕ) (hm : 1 ≤ m) (kL kU : ℕ)
    (RL RU : Finset ℕ)
    {l₁ l₂ : (lower m kL RL).data.incidence.Line}
    {u₁ u₂ : (upper m kU RU).data.incidence.Line}
    {child : (lower m kL RL).data.incidence.Atom}
    {parent : (upper m kU RU).data.incidence.Atom}
    (hlabel₁ : (lower m kL RL).labels l₁ = (upper m kU RU).labels u₁)
    (hlabel₂ : (lower m kL RL).labels l₂ = (upper m kU RU).labels u₂)
    (hchild₁ : (lower m kL RL).data.incidence.EdgeAtAtomOnSide child .top
      ((lower m kL RL).wellFormed.lineEndWellFormed.topEndOf l₁).1)
    (hchild₂ : (lower m kL RL).data.incidence.EdgeAtAtomOnSide child .top
      ((lower m kL RL).wellFormed.lineEndWellFormed.topEndOf l₂).1)
    (hparent₁ : (upper m kU RU).data.incidence.EdgeAtAtomOnSide parent .bottom
      ((upper m kU RU).wellFormed.lineEndWellFormed.bottomEndOf u₁).1)
    (hparent₂ : (upper m kU RU).data.incidence.EdgeAtAtomOnSide parent .bottom
      ((upper m kU RU).wellFormed.lineEndWellFormed.bottomEndOf u₂).1) :
    l₁ = l₂ ∧ u₁ = u₂ := by
  obtain ⟨c₁, first₁, last₁, hl₁, hc₁, hp₁, hf₁, he₁⟩ :=
    matched_end_core m kL kU RL RU l₁ u₁ child parent hlabel₁ hchild₁ hparent₁
  obtain ⟨c₂, first₂, last₂, hl₂, hc₂, hp₂, hf₂, he₂⟩ :=
    matched_end_core m kL kU RL RU l₂ u₂ child parent hlabel₂ hchild₂ hparent₂
  have hlast : last₁ = last₂ := (inlAtom _ _).injective (hc₁.symm.trans hc₂)
  have hfirst : first₁ = first₂ :=
    (inlAtom _ _).injective ((inlAtom _ _).injective (hp₁.symm.trans hp₂))
  have hcore : c₁ = c₂ := ToyPathCore.line_eq_of_end_atoms m hm hf₁ he₁
    (hfirst.symm ▸ hf₂) (hlast.symm ▸ he₂)
  have hl : l₁ = l₂ := hl₁.trans ((congrArg _ hcore).trans hl₂.symm)
  refine ⟨hl, (upper m kU RU).labels.injective ?_⟩
  exact hlabel₁.symm.trans ((congrArg (lower m kL RL).labels hl).trans hlabel₂)

end Boltzmann.Molecule.ToyPathLocal
