module

public import Boltzmann.Molecule.Cutting.ToyPathDisjointRoots
public import Boltzmann.Molecule.RootDescentLabels

/-!
# Native disjoint-union transport of literal root descent

Each connection lifts its original atoms, ports and parent bonds. The
Definition-5.14 witnesses then transport summand by summand, retaining the
distinct-root alternative and the equality alternative for empty lines.
The target labels are the union of the two original target sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace RawIncidence

private theorem full_connection_map (source target : RawIncidence)
    (atom : source.Atom → target.Atom) (line : source.Line → target.Line)
    (hon : ∀ a p, source.AtomOnLine a p → target.AtomOnLine (atom a) (line p))
    (hparent : ∀ a b, source.Parent a b → target.Parent (atom a) (atom b))
    {first second : source.Line}
    (h : source.LinesConnectedVia source.atomFinset first second) :
    target.LinesConnectedVia target.atomFinset (line first) (line second) := by
  have hmap {a b : source.AtomIn source.atomFinset}
      (hpath : source.SameBondComponentWithin source.atomFinset a b) :
      target.SameBondComponentWithin target.atomFinset
        ⟨atom a.1, Finset.mem_univ _⟩ ⟨atom b.1, Finset.mem_univ _⟩ := by
    induction hpath with
    | rel a b hab =>
      apply Relation.EqvGen.rel
      rcases hab with hab | hba
      · exact Or.inl (hparent _ _ hab)
      · exact Or.inr (hparent _ _ hba)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ hab hbc => exact Relation.EqvGen.trans _ _ _ hab hbc
  obtain ⟨a, b, ha, hb, haf, hbs, hab⟩ := h
  exact ⟨atom a, atom b, Finset.mem_univ _, Finset.mem_univ _,
    hon _ _ haf, hon _ _ hbs, hmap hab⟩

/-- Connection through the complete original left atom set lifts along
the actual left atom, port, edge and particle-line injections. -/
theorem toy_disjointUnion_linesConnectedVia_inl
    (left right : RawIncidence) {first second : left.Line}
    (h : left.LinesConnectedVia left.atomFinset first second) :
    (disjointUnion left right).LinesConnectedVia (disjointUnion left right).atomFinset
      (inlLine left right first) (inlLine left right second) := by
  apply full_connection_map left (disjointUnion left right)
    (inlAtom left right) (inlLine left right) ?_ ?_ h
  · rintro a p ⟨port, hatom, hline⟩
    refine ⟨inlPort left right port, ?_, ?_⟩
    · rw [disjointUnion_portAtom_inl, hatom]
    · rw [disjointUnion_portEdge_inl, disjointUnion_lineOfEdge_inl, hline]
  · rintro a b ⟨edge, hbond⟩
    exact ⟨inlEdge left right edge, disjointUnion_parentVia_inl left right hbond⟩

/-- Connection through the complete original right atom set lifts along
the actual right atom, port, edge and particle-line injections. -/
theorem toy_disjointUnion_linesConnectedVia_inr
    (left right : RawIncidence) {first second : right.Line}
    (h : right.LinesConnectedVia right.atomFinset first second) :
    (disjointUnion left right).LinesConnectedVia (disjointUnion left right).atomFinset
      (inrLine left right first) (inrLine left right second) := by
  apply full_connection_map right (disjointUnion left right)
    (inrAtom left right) (inrLine left right) ?_ ?_ h
  · rintro a p ⟨port, hatom, hline⟩
    refine ⟨inrPort left right port, ?_, ?_⟩
    · rw [disjointUnion_portAtom_inr, hatom]
    · rw [disjointUnion_portEdge_inr, disjointUnion_lineOfEdge_inr, hline]
  · rintro a b ⟨edge, hbond⟩
    exact ⟨inrEdge left right edge, disjointUnion_parentVia_inr left right hbond⟩

end RawIncidence

/-- Original label-level root descent is preserved by the native labeled
disjoint union. Both input target-subset premises and both kinds of root
witness are retained; neither target must belong to the other summand. -/
theorem toy_disjointUnion_rootDescendsIntoLabels
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (HL HR : Finset ℕ)
    (hleft : Definition514RootDescendsIntoLabels left HL)
    (hright : Definition514RootDescendsIntoLabels right HR) :
    Definition514RootDescendsIntoLabels
      (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint) (HL ∪ HR) := by
  constructor
  · rw [LabeledMolecule.disjointUnion_labelSet]
    exact Finset.union_subset_union hleft.1 hright.1
  · intro root
    obtain ⟨source, rfl⟩ :=
      (RawIncidence.disjointUnionLineEquiv left.data.incidence right.data.incidence).surjective root
    cases source with
    | inl source =>
      intro hroot
      have hsource : source ∈ left.data.layers.rootLines := by
        apply (left.data.layers.mem_rootLines source).mpr
        exact (toy_disjointUnion_isRootLine_inl_iff left right boundsEq labelDisjoint source).mp
          (((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint).data.layers.mem_rootLines
            _).mp hroot)
      rcases hleft.2 source hsource with ⟨other, hother, hne, hconnected⟩ |
        ⟨line, hline, hshared⟩
      · left
        refine ⟨RawIncidence.inlLine left.data.incidence right.data.incidence other, ?_,
          fun heq => hne ((RawIncidence.inlLine _ _).injective heq),
          RawIncidence.toy_disjointUnion_linesConnectedVia_inl _ _ hconnected⟩
        apply ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint).data.layers.mem_rootLines
          _).mpr
        exact (toy_disjointUnion_isRootLine_inl_iff left right boundsEq labelDisjoint other).mpr
          ((left.data.layers.mem_rootLines other).mp hother)
      · right
        refine ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line, ?_, ?_⟩
        · rw [LineLabeling.mem_linesLabeledBy, LabeledMolecule.disjointUnion_label_inl]
          exact Finset.mem_union_left _ ((left.labels.mem_linesLabeledBy HL line).mp hline)
        · rcases hshared with heq | hconnected
          · exact Or.inl (congrArg (RawIncidence.inlLine _ _) heq)
          · exact Or.inr (RawIncidence.toy_disjointUnion_linesConnectedVia_inl _ _ hconnected)
    | inr source =>
      intro hroot
      have hsource : source ∈ right.data.layers.rootLines := by
        apply (right.data.layers.mem_rootLines source).mpr
        exact (toy_disjointUnion_isRootLine_inr_iff left right boundsEq labelDisjoint source).mp
          (((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint).data.layers.mem_rootLines
            _).mp hroot)
      rcases hright.2 source hsource with ⟨other, hother, hne, hconnected⟩ |
        ⟨line, hline, hshared⟩
      · left
        refine ⟨RawIncidence.inrLine left.data.incidence right.data.incidence other, ?_,
          fun heq => hne ((RawIncidence.inrLine _ _).injective heq),
          RawIncidence.toy_disjointUnion_linesConnectedVia_inr _ _ hconnected⟩
        apply ((LabeledMolecule.disjointUnion left right boundsEq labelDisjoint).data.layers.mem_rootLines
          _).mpr
        exact (toy_disjointUnion_isRootLine_inr_iff left right boundsEq labelDisjoint other).mpr
          ((right.data.layers.mem_rootLines other).mp hother)
      · right
        refine ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line, ?_, ?_⟩
        · rw [LineLabeling.mem_linesLabeledBy, LabeledMolecule.disjointUnion_label_inr]
          exact Finset.mem_union_right _ ((right.labels.mem_linesLabeledBy HR line).mp hline)
        · rcases hshared with heq | hconnected
          · exact Or.inl (congrArg (RawIncidence.inrLine _ _) heq)
          · exact Or.inr (RawIncidence.toy_disjointUnion_linesConnectedVia_inr _ _ hconnected)

end

end Boltzmann.Molecule
