module

public import Boltzmann.Estimates.Prop1215ActualLowerSourceComponents
public import Boltzmann.Molecule.Cutting.Prop1215CurrentZeroComponentMark

/-!
# Actual zero-attachment components supply their DOWN marks

Use the exact source attachment of the literal terminal lower partition.
A hypothetical full zero-attachment current component absorbs its original
thin component and preserves its original upper-or-Y bond, a contradiction.
Actual terminal degrees and the lower endpoint guard then supply a degree-three
atom. No Opt1Geometry or assumed output component nonfullness is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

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
theorem q1215_actual_zero_component_has_degreeThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (middle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    {S : Finset M.Atom} (inside : S ⊆ C.band \ C.isolated)
    (terminal : ∀ n ∈ S, M.degreeIn S n ≠ 2)
    (noBottom : M.NoCBottomFixedEndIn S (C.downSet S)) {a : M.Atom}
    (ha : a ∈ C.downSet S)
    (zero : (M.udIntactBondsBetween C.hbond S
      (M.proposition1218StageTwoLowerComponent S
        (C.downSet S) a) (C.upSet S)).card = 0) :
    ∃ n ∈ M.proposition1218StageTwoLowerComponent S
      (C.downSet S) a, M.degreeIn S n = 3 := by
  classical
  let K := M.proposition1218StageTwoLowerComponent S
    (C.downSet S) a
  change (M.udIntactBondsBetween C.hbond S K
    (C.upSet S)).card = 0 at zero
  have inDown : K ⊆ C.downSet S := p1218_lowerComponent_subset _ _ _
  have notFull : ¬ M.r106IsFullIn S K := by
    intro full
    have absorb {x y : M.Atom} (hx : x ∈ K) (adjacent : M.BondAdjacent x y) :
        y ∈ K :=
      c2573_full_current_component_absorbs hpath htop hbottom C.hbond
        (opt1_upSet_union_downSet C S) zero full hx adjacent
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
      q1215_actual_lower_source_attachment C zetaOrdered middle inside ha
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
    have upper {x : M.Atom} (survives : x ∈ S) (target : x ∈ C.upTarget) :
        x ∈ C.upSet S := by
      rw [opt1_upSet_eq]
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨survives, target⟩)
    have currentBond : e ∈ M.udIntactBondsBetween C.hbond S K
        (C.upSet S) := by
      refine (M.ud_mem_udIntactBondsBetween C.hbond _ _ _ e).mpr ⟨?_, intact⟩
      rcases ends with ⟨parent, child⟩ | ⟨parent, child⟩
      · exact Or.inl ⟨parent, upper (intact segmentEnds.2) child⟩
      · exact Or.inr ⟨upper (intact segmentEnds.1) parent, child⟩
    have positive := Finset.card_pos.mpr ⟨e, currentBond⟩
    omega
  have notAll : ¬ ∀ n ∈ K, M.degreeIn S n = 4 := notFull
  push Not at notAll
  obtain ⟨n, member, notFour⟩ := notAll
  have survives : n ∈ S := Finset.sdiff_subset (inDown member)
  have minimum := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
    survives (inDown member) noBottom
  have notTwo := terminal n survives
  have maximum := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
  exact ⟨n, member, by omega⟩

end Boltzmann.HardSphere
