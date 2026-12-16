module

public import Boltzmann.Molecule.Cutting.UpSigma
public import Boltzmann.Molecule.Cutting.Prop1215ThreeC
public import Boltzmann.Molecule.Cutting.Prop1218FullComponents

/-!
# An original counted component supplies an old-state lower seed

Definition 12.14 and Proposition 12.15(3b), printed pp.145--149. An original
thin-D component counted by G has a bond to thin-U or Y. Its entire maximal
ov-segment survives the actual Option 1 execution. Its lower endpoint cannot
be reclassified into the upper set: hypothetical whole-state fullness would
absorb the original component, and its at-least-two original boundary bonds
would contradict the exact-one condition of that upper classification.

This stops at the SAME old finished state. Cleanup transport, current lower
component counting, and the selected-line rhoThird/4 bound remain consumers.
No affected/stays, output seed, current/ambient equality or mark is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2584_originalUpperBond_intact
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C)
    (hinit : M.Opt1MonoInvariant C (opt1Start C)) {st : Opt1State M}
    (reaches : M.Opt1Reaches C (opt1Start C) st) {e : M.BondEdge}
    (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact st.remaining e.1 := by
  classical
  rcases Finset.mem_union.mp parent with upper | y
  · exact M.usv_segmentIntact_of_reaches hpath hacyclic hreg htop hbottom
      hgeom hinit upper child reaches
  · exact ord_segmentSurvives_of_reaches hpath hacyclic hreg htop hbottom
      hgeom hinit reaches e y child

private theorem c2584_countedComponent_not_added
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

/-- Every ORIGINAL thin-D component counted in Definition 12.14 has an
intact upper-to-lower bond in the actual OLD finished Option 1 state. -/
theorem q1215_originalCountedComponent_has_survivingLowerBond
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished)
    (c : M.BondComponent (C.refinement.atomsAtThin C.zetaD))
    (attached : (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      C.upTarget).Nonempty)
    (counted : 2 ≤ (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU)).card) :
    ∃ e : M.BondEdge,
      M.SegmentIntact st.remaining e.1 ∧
      C.hbond.parentAtom e ∈ C.upSet st.remaining ∧
      C.hbond.childAtom e ∈ C.downSet st.remaining ∧
      C.hbond.childAtom e ∈
        M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
  classical
  have hinit : M.Opt1MonoInvariant C (opt1Start C) :=
    ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
      M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
  have hinv := opt1_invariant_of_reaches reaches (opt1_invariant_start C)
  have band := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr finished)))
  obtain ⟨e, he⟩ := attached
  have oriented : C.hbond.parentAtom e ∈ C.upTarget ∧
      C.hbond.childAtom e ∈
        M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
    rw [M.ud_mem_udBondsBetween] at he
    rcases he with ⟨parent, child⟩ | oriented
    · have lower := M.componentOfClass_subset
        (C.refinement.atomsAtThin C.zetaD) c parent
      rw [C.refinement.mem_atomsAtThin] at lower
      have order := hgeom.parentThin _ _ ⟨e.1, C.hbond.parentVia_endpoints e⟩
      rw [lower.2] at order
      rcases Finset.mem_union.mp child with upper | y
      · rw [C.refinement.mem_atomsAtThin] at upper
        rw [upper.2] at order
        exact (ThinLayer.lt_irrefl _
          (ThinLayer.lt_of_lt_of_le hgeom.zeta_lt order)).elim
      · have middle := hgeom.ycomp_subset y
        rw [C.refinement.mem_atomsThinIoo] at middle
        exact (ThinLayer.lt_irrefl _
          (ThinLayer.lt_of_lt_of_le middle.2.1 order)).elim
    · exact oriented
  have child := M.componentOfClass_subset
    (C.refinement.atomsAtThin C.zetaD) c oriented.2
  have intact := c2584_originalUpperBond_intact hpath hacyclic hreg htop hbottom
    hgeom hinit reaches oriented.1 child
  have ends := M.r106_mem_segmentAtoms_of_parentVia (C.hbond.parentVia_endpoints e)
  refine ⟨e, intact, ?_, ?_, oriented.2⟩
  · rw [opt1_upSet_eq]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨intact ends.1, oriented.1⟩)
  · rw [opt1_downSet_eq C hgeom band]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨intact ends.2, child⟩,
      c2584_countedComponent_not_added hpath htop hbottom band c counted oriented.2⟩

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A specified original upper bond into a counted thin-D component remains
intact in the SAME supplied cleanup run. The upper and lower sets remain
the OLD finished Option 1 partition; only the lower set is restricted to
the cleanup remainder. The supplied bond is never replaced by a witness. -/
theorem q1215_originalCountedBond_cleanupSurvives
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) (R : M.proposition1217Run)
    (keep : C.upSet st.remaining ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining →
      M.portForm R.remaining p = M.portForm st.remaining p)
    (e : M.BondEdge)
    (c : M.BondComponent (C.refinement.atomsAtThin C.zetaD))
    (parent : C.hbond.parentAtom e ∈ C.upTarget)
    (child : C.hbond.childAtom e ∈
      M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
    (counted : 2 ≤ (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU)).card) :
    M.SegmentIntact R.remaining e.1 ∧
      C.hbond.parentAtom e ∈ C.upSet st.remaining ∧
      C.hbond.childAtom e ∈ C.downSet st.remaining ∩ R.remaining := by
  classical
  have hinit : M.Opt1MonoInvariant C (opt1Start C) :=
    ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
      M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
  have hinv := opt1_invariant_of_reaches reaches (opt1_invariant_start C)
  have band := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr finished)))
  have childThin := M.componentOfClass_subset
    (C.refinement.atomsAtThin C.zetaD) c child
  have intact := c2584_originalUpperBond_intact hpath hacyclic hreg htop hbottom
    hgeom hinit reaches parent childThin
  have ends := M.r106_mem_segmentAtoms_of_parentVia (C.hbond.parentVia_endpoints e)
  have oldParent : C.hbond.parentAtom e ∈ C.upSet st.remaining := by
    rw [opt1_upSet_eq]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨intact ends.1, parent⟩)
  have oldChild : C.hbond.childAtom e ∈ C.downSet st.remaining := by
    rw [opt1_downSet_eq C hgeom band]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨intact ends.2, childThin⟩,
      c2584_countedComponent_not_added hpath htop hbottom band c counted child⟩
  have oldPortIntact : M.SegmentIntact st.remaining
      (M.portEdge (C.hbond.portOnSide e .bottom)) := by
    simpa only [C.hbond.portEdge_portOnSide] using intact
  have oldForm : M.portForm st.remaining (C.hbond.portOnSide e .bottom) = .bond := by
    rw [M.portForm_of_intact oldPortIntact, C.hbond.portEdge_portOnSide]
    exact e.2
  have currentForm : M.portForm R.remaining (C.hbond.portOnSide e .bottom) = .bond :=
    (forms _ (keep oldParent)).trans oldForm
  have currentIntact : M.SegmentIntact R.remaining e.1 := by
    have bond := (M.portForm_eq_bond_iff R.remaining
      (C.hbond.portOnSide e .bottom)).mp currentForm
    simpa only [C.hbond.portEdge_portOnSide] using bond.1
  exact ⟨currentIntact, oldParent, Finset.mem_inter.mpr ⟨oldChild, currentIntact ends.2⟩⟩

end Boltzmann.Molecule.RawIncidence
