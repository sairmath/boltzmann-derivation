module

public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedSets

/-!
# A current zero-attachment component supplies its own DOWN mark

Source: Definition 12.14(iii) and Proposition 12.15(3b), printed pp.145--148.
The component uses bonds intact in the same terminal state. If it were full,
Remark 10.6 would let it absorb every step of its original thin-layer bond
component. The original bandV attachment would then survive in this current
component, contradicting its zero attachment. The terminal degree and
fixed-end facts force a degree-three atom instead.

This supplies the mark consumed by component-local DOWN. It does not execute
the remaining component cleanup or assert the final lower-component alternative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2573_no_current_boundary
    (hbond : M.BondOrientationWellFormed) {S X W : Finset M.Atom}
    (zero : (M.udIntactBondsBetween hbond S X W).card = 0)
    {x y : M.Atom} (hx : x ∈ X) (hy : y ∈ W)
    (adjacent : M.PostCutBondAdjacent S x y) : False := by
  classical
  obtain ⟨e, intact, forward | backward⟩ := adjacent
  · let bond : M.BondEdge := ⟨e, forward.1⟩
    have parent : hbond.parentAtom bond ∈ X :=
      (hbond.eq_parentAtom_of_parentVia forward) ▸ hx
    have child : hbond.childAtom bond ∈ W :=
      (hbond.eq_childAtom_of_parentVia forward) ▸ hy
    have member := (M.ud_mem_udIntactBondsBetween hbond S X W bond).mpr
      ⟨Or.inl ⟨parent, child⟩, intact⟩
    have positive := Finset.card_pos.mpr ⟨bond, member⟩
    omega
  · let bond : M.BondEdge := ⟨e, backward.1⟩
    have parent : hbond.parentAtom bond ∈ W :=
      (hbond.eq_parentAtom_of_parentVia backward) ▸ hy
    have child : hbond.childAtom bond ∈ X :=
      (hbond.eq_childAtom_of_parentVia backward) ▸ hx
    have member := (M.ud_mem_udIntactBondsBetween hbond S X W bond).mpr
      ⟨Or.inr ⟨parent, child⟩, intact⟩
    have positive := Finset.card_pos.mpr ⟨bond, member⟩
    omega

private theorem c2573_full_current_component_absorbs
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    {S L W : Finset M.Atom} {a : M.Atom} (partition : W ∪ L = S)
    (zero : (M.udIntactBondsBetween hbond S
      (M.proposition1218StageTwoLowerComponent S L a) W).card = 0)
    (full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S L a))
    {x y : M.Atom} (hx : x ∈ M.proposition1218StageTwoLowerComponent S L a)
    (adjacent : M.BondAdjacent x y) :
    y ∈ M.proposition1218StageTwoLowerComponent S L a := by
  have live := (M.postCutBondAdjacent_iff_bondAdjacent_of_isFullIn
    hpath htop hbottom full hx y).mpr adjacent
  have survives := (M.mem_of_postCutBondAdjacent live).2
  have parts : y ∈ W ∪ L := partition.symm ▸ survives
  rcases Finset.mem_union.mp parts with upper | lower
  · exact (c2573_no_current_boundary hbond zero hx upper live).elim
  · obtain ⟨ha, hxL, path⟩ := (p1218_mem_lowerComponent S L a x).mp hx
    refine (p1218_mem_lowerComponent S L a y).mpr ⟨ha, lower, ?_⟩
    exact M.postCutSameComponentWithin_trans
      (M.postCutSameComponentWithin_rel ⟨y, lower⟩ ⟨x, hxL⟩
        (M.postCutBondAdjacent_symm live)) path

/-- A zero-attachment actual component of the same finished Option 1 state
contains the degree-three mark required by actual component-local DOWN.
The local zero test does not replace the global terminal cleanup. -/
theorem q1215_currentZeroComponent_has_degreeThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (finished : st.stage = .finished) {a : M.Atom}
    (ha : a ∈ C.downSet st.remaining)
    (zero : (M.udIntactBondsBetween C.hbond st.remaining
      (M.proposition1218StageTwoLowerComponent st.remaining
        (C.downSet st.remaining) a) (C.upSet st.remaining)).card = 0) :
    ∃ n ∈ M.proposition1218StageTwoLowerComponent st.remaining
      (C.downSet st.remaining) a, M.degreeIn st.remaining n = 3 := by
  classical
  let K := M.proposition1218StageTwoLowerComponent st.remaining
    (C.downSet st.remaining) a
  change (M.udIntactBondsBetween C.hbond st.remaining K
    (C.upSet st.remaining)).card = 0 at zero
  have inDown : K ⊆ C.downSet st.remaining := p1218_lowerComponent_subset _ _ _
  have notFull : ¬ M.r106IsFullIn st.remaining K := by
    intro full
    have absorb {x y : M.Atom} (hx : x ∈ K) (adjacent : M.BondAdjacent x y) :
        y ∈ K :=
      c2573_full_current_component_absorbs hpath htop hbottom C.hbond
        (opt1_upSet_union_downSet C st.remaining) zero full hx adjacent
    have along {A : Finset M.Atom} {x y : M.AtomIn A}
        (path : M.SameBondComponentWithin A x y) : x.1 ∈ K ↔ y.1 ∈ K := by
      induction path with
      | rel x y adjacent =>
          exact ⟨fun hx => absorb hx adjacent,
            fun hy => absorb hy (M.bondAdjacent_symm adjacent)⟩
      | refl x => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨hthin, e, originalBond⟩ :=
      opt1_downSet_bond_to_upTarget C hgeom hinv finished ha
    have originalSubset :
        M.componentOfAtomIn (C.refinement.atomsAtThin C.zetaD) ⟨a, hthin⟩ ⊆ K := by
      intro b member
      obtain ⟨_, path⟩ := (M.mem_componentOfAtomIn _ ⟨a, hthin⟩ b).mp member
      exact (along path).mpr (p1218_lowerComponent_self ha)
    have ends := (M.ud_mem_udBondsBetween C.hbond K C.upTarget e).mp
      (M.ud_udBondsBetween_subset C.hbond originalSubset (Finset.Subset.refl _)
        originalBond)
    have incident : C.hbond.parentAtom e ∈ K ∨ C.hbond.childAtom e ∈ K :=
      ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have intact := M.segmentIntact_of_bondEdge_of_isFullIn C.hbond
      hpath htop hbottom full incident
    have segmentEnds := M.r106_mem_segmentAtoms_of_parentVia
      (C.hbond.parentVia_endpoints e)
    have upper {x : M.Atom} (survives : x ∈ st.remaining) (target : x ∈ C.upTarget) :
        x ∈ C.upSet st.remaining := by
      rw [opt1_upSet_eq]
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨survives, target⟩)
    have currentBond : e ∈ M.udIntactBondsBetween C.hbond st.remaining K
        (C.upSet st.remaining) := by
      refine (M.ud_mem_udIntactBondsBetween C.hbond _ _ _ e).mpr ⟨?_, intact⟩
      rcases ends with ⟨parent, child⟩ | ⟨parent, child⟩
      · exact Or.inl ⟨parent, upper (intact segmentEnds.2) child⟩
      · exact Or.inr ⟨upper (intact segmentEnds.1) parent, child⟩
    have positive := Finset.card_pos.mpr ⟨e, currentBond⟩
    omega
  have notAll : ¬ ∀ n ∈ K, M.degreeIn st.remaining n = 4 := notFull
  push Not at notAll
  obtain ⟨n, member, notFour⟩ := notAll
  have zone := opt1_downSet_subset_downZone C hgeom hinv finished (inDown member)
  have survives := (Finset.mem_inter.mp zone).1
  have minimum := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
    survives zone hmono.noBottom
  have notTwo := hinv.noDegTwo finished n survives
  have maximum := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining n
  exact ⟨n, member, by omega⟩

end Boltzmann.Molecule.RawIncidence
