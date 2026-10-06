module

public import Boltzmann.Molecule.Cutting.ToyLayerConnections
public import Boltzmann.Molecule.Cutting.ToyComponents
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Section 11.6: attaching middle trees to the top forest

This file proves the forest step of Proposition 11.24 using the actual
induced bond multigraph. Internal edges use their original forest accounting;
each joining bond uses a distinct middle-component root. The construction
therefore preserves all atom and bond identities, including multiplicities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section

variable {M : RawIncidence}

/-- A top forest together with a middle forest is a forest when every joining
bond attaches a different middle component. Unattached middle trees are retained as components.
The hypotheses are local attachment properties; the forest
of the union is constructed and is not a supplied certificate. -/
theorem toy_forest_union_of_unique_middle_attachment
    (orientation : M.BondOrientationWellFormed) (A B : Finset M.Atom)
    (hdisjoint : Disjoint A B)
    (hA : (M.inducedBondMultigraph orientation A).IsForest)
    (hB : (M.inducedBondMultigraph orientation B).IsForest)
    (hdirection : ∀ bond : M.BondIn orientation (A ∪ B),
      bond.1 ∉ M.bondsWithin orientation A →
      bond.1 ∉ M.bondsWithin orientation B →
        orientation.parentAtom bond.1 ∈ A ∧ orientation.childAtom bond.1 ∈ B)
    (hunique : ∀ first second : M.BondIn orientation (A ∪ B),
      orientation.parentAtom first.1 ∈ A → orientation.parentAtom second.1 ∈ A →
      ∀ hfirst : orientation.childAtom first.1 ∈ B,
      ∀ hsecond : orientation.childAtom second.1 ∈ B,
      M.SameBondComponentWithin B
        ⟨orientation.childAtom first.1, hfirst⟩
        ⟨orientation.childAtom second.1, hsecond⟩ → first = second) :
    (M.inducedBondMultigraph orientation (A ∪ B)).IsForest := by
  classical
  let GA := M.inducedBondMultigraph orientation A
  let GB := M.inducedBondMultigraph orientation B
  let GU := M.inducedBondMultigraph orientation (A ∪ B)
  let certA := (GA.rankedForestCertificateOfForest hA).toAccountingCertificate
  let certB := (GB.rankedForestCertificateOfForest hB).toAccountingCertificate
  let inA : M.AtomIn A → M.AtomIn (A ∪ B) :=
    fun atom => ⟨atom.1, Finset.mem_union_left B atom.2⟩
  let inB : M.AtomIn B → M.AtomIn (A ∪ B) :=
    fun atom => ⟨atom.1, Finset.mem_union_right A atom.2⟩
  have inA_inj : Function.Injective inA := fun _ _ heq => Subtype.ext (congrArg (fun x : M.AtomIn (A ∪ B) => x.1) heq)
  have inB_inj : Function.Injective inB := fun _ _ heq => Subtype.ext (congrArg (fun x : M.AtomIn (A ∪ B) => x.1) heq)
  have inA_ne_inB (a : M.AtomIn A) (b : M.AtomIn B) : inA a ≠ inB b := by
    intro heq
    exact Finset.disjoint_left.mp hdisjoint a.2 ((congrArg Subtype.val heq).symm ▸ b.2)
  let edgeVertex : M.BondIn orientation (A ∪ B) → M.AtomIn (A ∪ B) := fun bond =>
    if ha : bond.1 ∈ M.bondsWithin orientation A then
      inA (certA.edgeVertex ⟨bond.1, ha⟩)
    else if hb : bond.1 ∈ M.bondsWithin orientation B then
      inB (certB.edgeVertex ⟨bond.1, hb⟩)
    else inB (certB.componentRoot (GB.componentOf
      ⟨orientation.childAtom bond.1, (hdirection bond ha hb).2⟩))
  have edgeVertex_inj : Function.Injective edgeVertex := by
    intro first second heq
    dsimp only [edgeVertex] at heq
    split_ifs at heq
    · exact Subtype.ext (congrArg (fun x : M.BondIn orientation A => x.1) (certA.edgeVertex_injective (inA_inj heq)))
    · exact False.elim (inA_ne_inB _ _ heq)
    · exact False.elim (inA_ne_inB _ _ heq)
    · exact False.elim (inA_ne_inB _ _ heq.symm)
    · exact Subtype.ext (congrArg (fun x : M.BondIn orientation B => x.1) (certB.edgeVertex_injective (inB_inj heq)))
    · exact False.elim (certB.edgeVertex_ne_componentRoot _ _ (inB_inj heq))
    · exact False.elim (inA_ne_inB _ _ heq.symm)
    · exact False.elim (certB.edgeVertex_ne_componentRoot _ _ (inB_inj heq).symm)
    · apply hunique first second (hdirection first (by assumption) (by assumption)).1
        (hdirection second (by assumption) (by assumption)).1
      exact (M.inducedBondMultigraph_sameComponent_iff orientation B _ _).mp
        ((GB.componentOf_eq_iff _ _).mp (certB.componentRoot_injective (inB_inj heq)))
  have componentA (a : M.AtomIn A) :
      GU.componentOf (inA (certA.componentRoot (GA.componentOf a))) = GU.componentOf (inA a) := by
    have hs := (GA.componentOf_eq_iff _ _).mp (certA.componentRoot_component (GA.componentOf a))
    exact (GU.componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr
        (toy_sameBondComponent_mono Finset.subset_union_left
          ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mp hs)))
  have componentB (b : M.AtomIn B) :
      GU.componentOf (inB (certB.componentRoot (GB.componentOf b))) = GU.componentOf (inB b) := by
    have hs := (GB.componentOf_eq_iff _ _).mp (certB.componentRoot_component (GB.componentOf b))
    exact (GU.componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr
        (toy_sameBondComponent_mono Finset.subset_union_right
          ((M.inducedBondMultigraph_sameComponent_iff orientation B _ _).mp hs)))
  let hasTop : GU.Component → Prop := fun component =>
    ∃ top : M.AtomIn A, GU.componentOf (inA top) = component
  have representativeB (component : GU.Component) (hn : ¬ hasTop component) :
      (GU.componentRepresentative component).1 ∈ B := by
    rcases Finset.mem_union.mp (GU.componentRepresentative component).2 with ha | hb
    · exact False.elim (hn ⟨⟨_, ha⟩, Quotient.out_eq component⟩)
    · exact hb
  let bottomOf := fun component (hn : ¬ hasTop component) =>
    (⟨(GU.componentRepresentative component).1, representativeB component hn⟩ : M.AtomIn B)
  let componentRoot : GU.Component → M.AtomIn (A ∪ B) := fun component =>
    if ht : hasTop component then
      inA (certA.componentRoot (GA.componentOf (Classical.choose ht)))
    else inB (certB.componentRoot (GB.componentOf (bottomOf component ht)))
  have componentRoot_component (component : GU.Component) :
      GU.componentOf (componentRoot component) = component := by
    dsimp only [componentRoot]
    split_ifs with ht
    · exact (componentA (Classical.choose ht)).trans (Classical.choose_spec ht)
    · exact (componentB (bottomOf component ht)).trans (Quotient.out_eq component)
  apply GU.isForest_of_accountingCertificate
  exact {
    edgeVertex := edgeVertex
    componentRoot := componentRoot
    edgeVertex_injective := edgeVertex_inj
    componentRoot_component := componentRoot_component
    edgeVertex_ne_componentRoot := by
      intro edge component heq
      by_cases ht : hasTop component
      · simp only [componentRoot, dite_eq_left ht] at heq
        dsimp only [edgeVertex] at heq
        split_ifs at heq
        · exact certA.edgeVertex_ne_componentRoot _ _ (inA_inj heq)
        · exact inA_ne_inB _ _ heq.symm
        · exact inA_ne_inB _ _ heq.symm
      · simp only [componentRoot, dite_eq_right ht] at heq
        dsimp only [edgeVertex] at heq
        split_ifs at heq with ha hb
        · exact inA_ne_inB _ _ heq
        · exact certB.edgeVertex_ne_componentRoot _ _ (inB_inj heq)
        · have hsame : GB.componentOf
              ⟨orientation.childAtom edge.1, (hdirection edge ha hb).2⟩ =
                GB.componentOf (bottomOf component ht) :=
            certB.componentRoot_injective (inB_inj heq)
          have hs := toy_sameBondComponent_mono (B := A ∪ B) Finset.subset_union_right
            ((M.inducedBondMultigraph_sameComponent_iff orientation B _ _).mp
              ((GB.componentOf_eq_iff _ _).mp hsame))
          have hchild : GU.componentOf
              (inB ⟨orientation.childAtom edge.1, (hdirection edge ha hb).2⟩) = component :=
            ((GU.componentOf_eq_iff _ _).mpr
              ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hs)).trans
              (Quotient.out_eq component)
          apply ht
          refine ⟨⟨orientation.parentAtom edge.1, (hdirection edge ha hb).1⟩, ?_⟩
          have hparent : GU.componentOf
              (inA ⟨orientation.parentAtom edge.1, (hdirection edge ha hb).1⟩) =
                GU.componentOf (inB ⟨orientation.childAtom edge.1, (hdirection edge ha hb).2⟩) :=
            (GU.componentOf_eq_iff _ _).mpr
            (Relation.EqvGen.rel _ _ ⟨edge,
              (M.inducedBondMultigraph_connects_iff orientation _ edge _ _).mpr
                (Or.inl ⟨rfl, rfl⟩)⟩)
          exact hparent.trans hchild }

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.LayerData

open Boltzmann.Combinatorics

noncomputable section

variable {M : RawIncidence}

/-- The upper selection carrier splits literally into its top layer and its
open middle layers. -/
theorem toyUpperAtoms_eq_top_union_middle (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 < upper.1) :
    data.toyUpperAtoms lower upper =
      data.atomsAt upper ∪ data.toyMiddleAtoms lower upper := by
  ext atom
  simp only [mem_toyUpperAtoms, Finset.mem_union, mem_atomsAt, mem_toyMiddleAtoms]
  constructor
  · intro h
    rcases lt_or_eq_of_le h.2 with hlt | heq
    · exact Or.inr ⟨h.1, hlt⟩
    · exact Or.inl (Subtype.ext heq)
  · rintro (h | h)
    · rw [h]
      exact ⟨horder, le_rfl⟩
    · exact ⟨h.1, le_of_lt h.2⟩

/-- A bond entering the top layer from below lies on the actual crossing-line
carrier at the preceding physical layer. -/
theorem toy_top_attachment_line_crosses (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (previous upper : AtomLayer data.bounds) (hprevious : upper.1 = previous.1 + 1)
    (bond : M.BondEdge)
    (hparent : orientation.parentAtom bond ∈ data.atomsAt upper)
    (hchild : (data.atomLayer (orientation.childAtom bond)).1 < upper.1) :
    M.lineOfEdge bond.1 ∈ data.linesCrossingAt previous := by
  have honline := M.parentVia_atomsOnLine (orientation.parentVia_endpoints bond)
  have hparentSpan := hdata.atomsWithinLifespans honline.1
  have hchildSpan := hdata.atomsWithinLifespans honline.2
  have hparentLayer := (data.mem_atomsAt upper _).mp hparent
  rw [hparentLayer] at hparentSpan
  apply (data.mem_linesCrossingAt previous _).mpr
  rw [data.lineCrossesAt_iff_endpointIndex]
  rw [FinishLayer.contains_iff_le_endpointIndex] at hparentSpan
  constructor
  · have hstart := hchildSpan.1
    omega
  · omega

/-- The `MU` forest conclusion of Proposition 11.24. Zero exceptional
components supplies the middle forest and uniqueness of crossing-line
identities. The remaining hypotheses state exact local upstream facts:
line boundary uniqueness, with no assumed forest
or component-count conclusion for `MU`. -/
theorem toyUpper_forest_of_no_exceptional (data : LayerData M)
    (hdata : data.WellFormed) (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds)
    (horder : lower.1 < upper.1) (hprevious : upper.1 = previous.1 + 1)
    (htopForest : (M.inducedBondMultigraph orientation (data.atomsAt upper)).IsForest)
    (hzero : data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous) = ∅)
    (hlineBoundary : ∀ first second : M.BondEdge,
      orientation.parentAtom first ∈ data.atomsAt upper →
      orientation.parentAtom second ∈ data.atomsAt upper →
      (data.atomLayer (orientation.childAtom first)).1 < upper.1 →
      (data.atomLayer (orientation.childAtom second)).1 < upper.1 →
      M.lineOfEdge first.1 = M.lineOfEdge second.1 → first = second) :
    (M.inducedBondMultigraph orientation (data.toyUpperAtoms lower upper)).IsForest := by
  rw [data.toyUpperAtoms_eq_top_union_middle lower upper horder]
  apply M.toy_forest_union_of_unique_middle_attachment orientation
    (data.atomsAt upper) (data.toyMiddleAtoms lower upper)
  · apply Finset.disjoint_left.mpr
    intro atom hatop hamiddle
    have htop := (data.mem_atomsAt upper atom).mp hatop
    have hmiddle := (data.mem_toyMiddleAtoms lower upper atom).mp hamiddle
    rw [htop] at hmiddle
    exact (lt_irrefl upper.1) hmiddle.2
  · exact htopForest
  · exact data.forest_of_no_toyExceptionalComponents orientation _ _ hzero
  · intro bond hnA hnB
    have hmem := (M.mem_bondsWithin orientation _ bond.1).mp bond.2
    have hnotA := (M.mem_bondsWithin orientation (data.atomsAt upper) bond.1).not.mp hnA
    have hnotB := (M.mem_bondsWithin orientation (data.toyMiddleAtoms lower upper) bond.1).not.mp hnB
    rcases Finset.mem_union.mp hmem.1 with hpA | hpB
    · refine ⟨hpA, ?_⟩
      rcases Finset.mem_union.mp hmem.2 with hcA | hcB
      · exact False.elim (hnotA ⟨hpA, hcA⟩)
      · exact hcB
    · rcases Finset.mem_union.mp hmem.2 with hcA | hcB
      · have hpLayer := ((data.mem_toyMiddleAtoms lower upper _).mp hpB).2
        have hcLayer := (data.mem_atomsAt upper _).mp hcA
        have hmonotone := hdata.parentLayersMonotone
          ⟨bond.1.1, orientation.parentVia_endpoints bond.1⟩
        rw [hcLayer] at hmonotone
        exact False.elim ((not_lt_of_ge hmonotone) hpLayer)
      · exact False.elim (hnotB ⟨hpB, hcB⟩)
  · intro first second hpFirst hpSecond hcFirst hcSecond hsame
    have hfBelow := ((data.mem_toyMiddleAtoms lower upper _).mp hcFirst).2
    have hsBelow := ((data.mem_toyMiddleAtoms lower upper _).mp hcSecond).2
    have hfCross := data.toy_top_attachment_line_crosses hdata orientation previous upper
      hprevious first.1 hpFirst hfBelow
    have hsCross := data.toy_top_attachment_line_crosses hdata orientation previous upper
      hprevious second.1 hpSecond hsBelow
    let graph := M.inducedBondMultigraph orientation (data.toyMiddleAtoms lower upper)
    let firstAtom : M.AtomIn (data.toyMiddleAtoms lower upper) := ⟨_, hcFirst⟩
    let secondAtom : M.AtomIn (data.toyMiddleAtoms lower upper) := ⟨_, hcSecond⟩
    have hcomponent : graph.componentOf firstAtom = graph.componentOf secondAtom :=
      (graph.componentOf_eq_iff _ _).mpr
        ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hsame)
    have hline := data.crossing_unique_of_no_toyExceptionalComponents orientation _ _ hzero
      hfCross hsCross
      (show data.LineMeetsToyComponent orientation _ (graph.componentOf firstAtom)
        (M.lineOfEdge first.1.1) from ⟨firstAtom, rfl,
          (M.parentVia_atomsOnLine (orientation.parentVia_endpoints first.1)).2⟩)
      (show data.LineMeetsToyComponent orientation _ (graph.componentOf firstAtom)
        (M.lineOfEdge second.1.1) from ⟨secondAtom, hcomponent.symm,
          (M.parentVia_atomsOnLine (orientation.parentVia_endpoints second.1)).2⟩)
    exact Subtype.ext (hlineBoundary first.1 second.1 hpFirst hpSecond hfBelow hsBelow hline)

end
end Boltzmann.Molecule.LayerData
