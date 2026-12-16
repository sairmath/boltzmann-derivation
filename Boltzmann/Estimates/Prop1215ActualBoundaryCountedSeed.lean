module

public import Boltzmann.Estimates.Prop1215ActualBoundaryBondSurvival
public import Boltzmann.Estimates.Prop1215ActualPartitionOrder
public import Boltzmann.Molecule.Cutting.Prop1218FullComponents

/-!
# Original counted components supply lower seeds after actual boundary traces

The exact two inner traces preserve each specified upper-to-lower bond.
A lower endpoint in an original component counted by G cannot enter the
one-bond upper classification: fullness would identify its component with
the original one, contradicting its two original boundary bonds. Upper
retention and exact forms then carry that same endpoint through the same
cleanup. No reachability, surviving-seed or component-count input is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem counted_not_added
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    {S : Finset M.Atom} (band : S ⊆ C.band)
    (c : M.BondComponent (C.refinement.atomsAtThin C.zetaD))
    (counted : 2 ≤ (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU)).card)
    {a : M.Atom}
    (member : a ∈ M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c) :
    a ∉ C.addedPart S := by
  classical
  intro added
  obtain ⟨ha, full, one⟩ :=
    (M.opt1_mem_udFullOneBondPart C.hbond (C.downPart S) C.upTarget S a).mp added
  obtain ⟨haD, hclass⟩ :=
    (M.mem_componentOfClass (C.refinement.atomsAtThin C.zetaD) c a).mp member
  have keep : C.downPart S = C.refinement.atomsAtThin C.zetaD ∩ S :=
    Finset.inter_comm _ _
  have component : M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c =
      M.componentOfAtomIn (C.downPart S) ⟨a, ha⟩ := by
    have eq := p1218_full_layer_component_eq hpath htop hbottom keep full
    simpa only [componentOfAtomIn, hclass] using eq
  have originalFull : M.r106IsFullIn S
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c) := by
    rw [component]
    exact full
  have toTarget {x : M.Atom} (survives : x ∈ S)
      (boundary : x ∈ C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU) : x ∈ C.upTarget := by
    rcases Finset.mem_union.mp boundary with upper | middle
    · exact Finset.mem_union_left _ upper
    · have zone := band survives
      rw [Opt1Setup.band, Finset.mem_union, Finset.mem_union] at zone
      rcases zone with (upper | lower) | y
      · exact Finset.mem_union_left _ upper
      · rw [C.refinement.mem_atomsAtThin] at lower
        rw [C.refinement.mem_atomsThinIoo, lower.2] at middle
        exact (ThinLayer.lt_irrefl _ middle.2.1).elim
      · exact Finset.mem_union_right _ y
  have inclusion : M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU) ⊆
      M.udIntactBondsBetween C.hbond S
        (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c) C.upTarget := by
    intro e he
    have ends := M.r106_mem_segmentAtoms_of_parentVia (C.hbond.parentVia_endpoints e)
    rw [M.ud_mem_udBondsBetween] at he
    have intact : M.SegmentIntact S e.1 := by
      rcases he with h | h
      · exact M.r106_segmentIntact_of_isFullIn hpath htop hbottom
          originalFull h.1 ends.1
      · exact M.r106_segmentIntact_of_isFullIn hpath htop hbottom
          originalFull h.2 ends.2
    rw [M.ud_mem_udIntactBondsBetween]
    refine ⟨?_, intact⟩
    rcases he with ⟨parent, child⟩ | ⟨parent, child⟩
    · exact Or.inl ⟨parent, toTarget (intact ends.2) child⟩
    · exact Or.inr ⟨toTarget (intact ends.1) parent, child⟩
  have bound := Finset.card_le_card inclusion
  have oneOriginal : (M.udIntactBondsBetween C.hbond S
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c) C.upTarget).card = 1 := by
    rw [component]
    exact one
  rw [oneOriginal] at bound
  omega

/-- A specified original upper bond into a G-counted component supplies
a lower endpoint after the exact inner traces and the same cleanup. -/
theorem q1215_actual_boundary_counted_bond_cleanup_seed
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (closed : ∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.BondAdjacent a b → b ∈ C.Ycomp)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T)
    (R : M.proposition1217Run) (keep : C.upSet T ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining → M.portForm R.remaining p = M.portForm T p)
    (e : M.BondEdge)
    (c : M.BondComponent (C.refinement.atomsAtThin C.zetaD))
    (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
    (counted : 2 ≤ (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU)).card) :
    M.SegmentIntact R.remaining e.1 ∧ C.hbond.parentAtom e ∈ C.upSet T ∧
      C.hbond.childAtom e ∈ C.downSet T ∩ R.remaining := by
  have childThin := M.componentOfClass_subset (C.refinement.atomsAtThin C.zetaD) c child
  have band : T ⊆ C.band :=
    last.remaining_subset.trans (Finset.sdiff_subset.trans
      (first.remaining_subset.trans (q1215_after_middle_subset_option1_band M C whole)))
  have oldIntact := q1215_actual_boundary_upper_bond_survives path acyclic regular top bottom full
    C ordered zetaOrdered whole inMiddle closed first last e parent childThin
  obtain ⟨intact, oldParent⟩ := q1215_actual_boundary_upper_bond_cleanup_survives
    path acyclic regular top bottom full C ordered zetaOrdered whole inMiddle closed first last R keep forms e parent childThin
  refine ⟨intact, oldParent, Finset.mem_inter.mpr ⟨?_, intact (tc15_childAtom_mem_segmentAtoms C.hbond e)⟩⟩
  rw [q1215_actual_downSet_eq C zetaOrdered inMiddle band]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
    ⟨oldIntact (tc15_childAtom_mem_segmentAtoms C.hbond e), childThin⟩,
    counted_not_added path top bottom band c counted child⟩

/-- Every original G-counted thin-D component supplies a surviving lower
seed on the same supplied cleanup of the actual inner trace terminal. -/
theorem q1215_actual_boundary_counted_component_cleanup_seed
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    (closed : ∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.BondAdjacent a b → b ∈ C.Ycomp)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T)
    (R : M.proposition1217Run) (keep : C.upSet T ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining → M.portForm R.remaining p = M.portForm T p)
    (c : M.BondComponent (C.refinement.atomsAtThin C.zetaD))
    (attached : (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c) C.upTarget).Nonempty)
    (counted : 2 ≤ (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU)).card) :
    ∃ e : M.BondEdge, M.SegmentIntact R.remaining e.1 ∧
      C.hbond.parentAtom e ∈ C.upSet T ∧ C.hbond.childAtom e ∈ C.downSet T ∩ R.remaining ∧
      C.hbond.childAtom e ∈ M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
  obtain ⟨e, member⟩ := attached
  have oriented : C.hbond.parentAtom e ∈ C.upTarget ∧
      C.hbond.childAtom e ∈ M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
    rw [M.ud_mem_udBondsBetween] at member
    rcases member with ⟨parent, child⟩ | oriented
    · have lower := M.componentOfClass_subset (C.refinement.atomsAtThin C.zetaD) c parent
      rw [C.refinement.mem_atomsAtThin] at lower
      have order := ordered _ _ ⟨e.1, C.hbond.parentVia_endpoints e⟩
      rw [lower.2] at order
      rcases Finset.mem_union.mp child with upper | y
      · rw [C.refinement.mem_atomsAtThin] at upper
        rw [upper.2] at order
        exact (ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le zetaOrdered order)).elim
      · have middle := inMiddle y
        rw [C.refinement.mem_atomsThinIoo] at middle
        exact (ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le middle.2.1 order)).elim
    · exact oriented
  obtain ⟨intact, parent, child⟩ := q1215_actual_boundary_counted_bond_cleanup_seed
    path acyclic regular top bottom full C ordered zetaOrdered inMiddle closed whole first last R keep forms e c oriented.1 oriented.2 counted
  exact ⟨e, intact, parent, child, oriented.2⟩

end Boltzmann.HardSphere
