module

public import Boltzmann.Molecule.Cutting.Prop1215OriginalCountedLowerSeed
public import Boltzmann.Molecule.Cutting.EntryExitSimpleWalk
public import Boltzmann.Molecule.Cutting.Prop1215IndexedPartner

/-!
# Original separated partner endpoints supply an attached cleanup bond

For the ordinary partner branch of Proposition 12.15(3c), printed p.149,
start with the original endpoints, carrier and separation outside thin-D.
Choose a vertex-simple walk with those same endpoints and use separation
to force that walk through thin-D. One indexed crossing output supplies
the attached entry bond and a distinct exit bond in the same original
thin-D component. These two ORIGINAL bonds give its required count.

The specified entry bond then survives the SAME supplied actual cleanup.
No crossing pair, counted component, surviving exit bond, affected/stays
certificate or new cleanup run is supplied. Original S3 endpoint/selection
production, direct-thin-U and cycle/stem branches, and the final good-
connection/injection/rhoThird bound remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The original separated partner endpoints produce an attached surviving
entry bond in the SAME cleanup. The walk, its visit to thin-D, the distinct
crossing pair and the original component's two-bond count are all derived. -/
theorem q1215_originalPartner_cleanupBond
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) (R : M.proposition1217Run)
    (keep : C.upSet st.remaining ⊆ R.remaining)
    (forms : ∀ port : M.Port, M.portAtom port ∈ R.remaining →
      M.portForm R.remaining port = M.portForm st.remaining port)
    {zetaZero : ThinLayer C.layers.bounds} {p : M.Line} {a b : M.Atom}
    (hZU : zetaZero.Lt C.zetaU)
    (hcapture : ∀ atom ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
      M.AtomOnLine atom p → atom ∈ C.Ycomp)
    (hYclosed : tc15YComponentClosed M C.refinement C.zetaD C.zetaU C.Ycomp)
    (ha : a ∈ C.refinement.atomsThinIcc C.zetaD zetaZero)
    (hb : b ∈ C.refinement.atomsThinIcc C.zetaD zetaZero)
    (hap : M.AtomOnLine a p)
    (hsame : M.SameBondComponentWithin
      (C.refinement.atomsThinIcc C.zetaD zetaZero) ⟨a, ha⟩ ⟨b, hb⟩)
    (haD : a ∉ C.refinement.atomsAtThin C.zetaD)
    (hbD : b ∉ C.refinement.atomsAtThin C.zetaD)
    (hsep : ∀ (hx : a ∈ C.refinement.atomsThinIcc C.zetaD zetaZero \
        C.refinement.atomsAtThin C.zetaD)
      (hy : b ∈ C.refinement.atomsThinIcc C.zetaD zetaZero \
        C.refinement.atomsAtThin C.zetaD),
      ¬ M.SameBondComponentWithin
        (C.refinement.atomsThinIcc C.zetaD zetaZero \
          C.refinement.atomsAtThin C.zetaD) ⟨a, hx⟩ ⟨b, hy⟩) :
    ∃ e : M.BondEdge,
      tc15AttachedTo M C.hbond C.Ycomp e p ∧
      M.SegmentIntact R.remaining e.1 ∧
      C.hbond.parentAtom e ∈ C.upSet st.remaining ∧
      C.hbond.childAtom e ∈ C.downSet st.remaining ∩ R.remaining := by
  classical
  obtain ⟨steps, hwalk, hsub, hlast, hnodup⟩ :=
    ee_reachable_nodup_walk_within C.hbond hsame
  have hlast' : M.eeAtomAt a steps steps.length = b := hlast
  have hend : M.eeAtomAt a steps steps.length ∉
      C.refinement.atomsAtThin C.zetaD := by
    rw [hlast']
    exact hbD
  have hmeet : ∃ k : ℕ, k ≤ steps.length ∧
      M.eeAtomAt a steps k ∈ C.refinement.atomsAtThin C.zetaD := by
    refine tc15_meets_of_not_sameComponent hwalk
      (fun k hk => M.ee_atomAt_mem_of_subset hsub k hk) haD hend ?_
    intro hx hy
    have hy' : b ∈ C.refinement.atomsThinIcc C.zetaD zetaZero \
        C.refinement.atomsAtThin C.zetaD := hlast' ▸ hy
    have hcast : (⟨M.eeAtomAt a steps steps.length, hy⟩ :
        M.AtomIn (C.refinement.atomsThinIcc C.zetaD zetaZero \
          C.refinement.atomsAtThin C.zetaD)) = ⟨b, hy'⟩ := Subtype.ext hlast'
    rw [hcast]
    exact hsep hx hy'
  obtain ⟨i, j, entryBond, exitBond, n, n', indexed, distinct, _, parentY,
    attached⟩ := tc15_exists_indexed_attached_crossing_of_nodup C.hbond
      hZU hcapture hYclosed hgeom.parentThin hwalk hnodup hsub hap haD hend hmeet
  obtain ⟨hipos, hij, hjlt, _, _, _, _, hentry, hexit, sameD, _, _⟩ := indexed
  have entryOutside : M.eeAtomAt a steps (i - 1) ∈
      C.refinement.atomsThinIcc C.zetaD zetaZero \
        C.refinement.atomsAtThin C.zetaD :=
    (ee_crossesAt_mem_sdiff hentry
      (M.ee_atomAt_mem_of_subset hsub (i - 1) (by omega))).2
  have exitOutside : M.eeAtomAt a steps (j + 1) ∈
      C.refinement.atomsThinIcc C.zetaD zetaZero \
        C.refinement.atomsAtThin C.zetaD :=
    (ee_crossesAt_mem_sdiff hexit
      (M.ee_atomAt_mem_of_subset hsub (j + 1) (by omega))).2
  have middle := tc15_sdiff_subset_atomsThinIoo C.refinement
    (zetaD := C.zetaD) (zetaU := C.zetaU) hZU
  have entryMiddle := middle entryOutside
  have exitMiddle := middle exitOutside
  obtain ⟨entryParent, entryChild⟩ := tc15_parentAtom_eq_of_crossesAt
    C.hbond C.refinement hgeom.parentThin hentry entryMiddle
  obtain ⟨exitParent, exitChild⟩ := tc15_parentAtom_eq_of_crossesAt
    C.hbond C.refinement hgeom.parentThin hexit exitMiddle
  let c : M.BondComponent (C.refinement.atomsAtThin C.zetaD) :=
    M.atomBondComponent (C.refinement.atomsAtThin C.zetaD) n
  have entryComponent : n.1 ∈
      M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c :=
    (M.mem_componentOfClass (C.refinement.atomsAtThin C.zetaD) c n.1).mpr
      ⟨n.2, rfl⟩
  have exitComponent : n'.1 ∈
      M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
    refine (M.mem_componentOfClass (C.refinement.atomsAtThin C.zetaD) c n'.1).mpr
      ⟨n'.2, ?_⟩
    change M.atomBondComponent (C.refinement.atomsAtThin C.zetaD) n' =
      M.atomBondComponent (C.refinement.atomsAtThin C.zetaD) n
    exact ((M.bondComponentMk_eq_iff
      (C.refinement.atomsAtThin C.zetaD) n n').mpr sameD).symm
  have entryChildComponent : C.hbond.childAtom entryBond ∈
      M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
    rw [entryChild]
    exact entryComponent
  have exitChildComponent : C.hbond.childAtom exitBond ∈
      M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
    rw [exitChild]
    exact exitComponent
  have entryMember : entryBond ∈ M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU) := by
    rw [M.ud_mem_udBondsBetween]
    refine Or.inr ⟨?_, entryChildComponent⟩
    rw [entryParent]
    exact Finset.mem_union_right _ entryMiddle
  have exitMember : exitBond ∈ M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU) := by
    rw [M.ud_mem_udBondsBetween]
    refine Or.inr ⟨?_, exitChildComponent⟩
    rw [exitParent]
    exact Finset.mem_union_right _ exitMiddle
  have counted := srv_two_le_card_of_two_mem entryMember exitMember distinct
  have parentTarget : C.hbond.parentAtom entryBond ∈ C.upTarget := by
    rw [Opt1Setup.upTarget]
    exact Finset.mem_union_right _ parentY
  obtain ⟨intact, upper, lower⟩ := q1215_originalCountedBond_cleanupSurvives
    hpath hacyclic hreg htop hbottom hfull hgeom reaches finished R keep forms
    entryBond c parentTarget entryChildComponent counted
  exact ⟨entryBond, attached, intact, upper, lower⟩

end Boltzmann.Molecule.RawIncidence
