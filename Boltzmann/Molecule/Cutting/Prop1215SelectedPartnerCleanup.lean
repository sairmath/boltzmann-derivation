module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedS2Capture
public import Boltzmann.Molecule.Cutting.Prop1215OriginalYLine
public import Boltzmann.Molecule.Cutting.Prop1215OriginalPartnerCleanup

/-!
# The original selected partner supplies a bond in the same cleanup

In the ordinary partner branch, the selected line meets the middle and the
SAME original line-relation witness has its q endpoint outside thin-D.
Original S2 selection supplies capture, Y closure and separation. The
Y-anchored line transport moves the p endpoint to an actual middle atom,
and the existing original partner theorem supplies its cleanup bond.

Neither branch fact is inferred from arbitrary S3 membership. Exceptional
q-side endpoint transport, direct-thin-U and cycle/stem branches remain
separate. No new cleanup, crossing, count or survival premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Original selected-source data discharge capture, closure, separation
and the choice of the outside-D p endpoint in the ordinary partner branch.
The original q endpoint and the supplied actual cleanup R are unchanged. -/
theorem q1215_selectedPartner_of_middle_cleanupBond
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) (R : M.proposition1217Run)
    (keep : C.upSet st.remaining ⊆ R.remaining)
    (forms : ∀ port : M.Port, M.portAtom port ∈ R.remaining →
      M.portForm R.remaining port = M.portForm st.remaining port)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212 C.layers C.hbond C.refinement gamma K)
    (hwf : C.refinement.WellFormed C.hbond gamma)
    (lower : sel.zetaD = some C.zetaD)
    (upper : C.zetaU = sel.upper.zetaU)
    (selectedY : C.Ycomp = proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      (some C.zetaD) sel.upper.zetaU)
    {p q : M.Line} (hp : p ∈ c1215S2 sel.upper C.zetaD)
    (hq : q ∈ C.layers.linesCrossingAt sel.upper.layerBelow)
    (distinct : q ≠ p)
    (middle : M.LineIntersectsAtomSet
      (C.refinement.atomsThinIoo C.zetaD C.zetaU) p)
    (partner : ∃ (a0 b0 : M.Atom)
      (ha0 : a0 ∈ C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero)
      (hb0 : b0 ∈ C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero),
      M.AtomOnLine a0 p ∧ M.AtomOnLine b0 q ∧
      M.SameBondComponentWithin
        (C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero)
        ⟨a0, ha0⟩ ⟨b0, hb0⟩ ∧
      b0 ∉ C.refinement.atomsAtThin C.zetaD) :
    ∃ e : M.BondEdge,
      tc15AttachedTo M C.hbond C.Ycomp e p ∧
      M.SegmentIntact R.remaining e.1 ∧
      C.hbond.parentAtom e ∈ C.upSet st.remaining ∧
      C.hbond.childAtom e ∈ C.downSet st.remaining ∩ R.remaining := by
  classical
  obtain ⟨capture, closed, separated⟩ :=
    q1215_selectedS2_capture_and_separation sel hwf lower upper selectedY hp
  obtain ⟨a, inMiddle, onLine⟩ := middle
  have inY := capture a inMiddle onLine
  have bounds :=
    (C.refinement.mem_atomsThinIoo C.zetaD C.zetaU a).mp inMiddle
  have belowUpper : (C.refinement.thinLayer a).Lt sel.upper.zetaU := by
    rw [← upper]
    exact bounds.2.2
  have belowZero : (C.refinement.thinLayer a).Le sel.upper.zetaZero :=
    layerSelection_le_zetaZero_of_lt sel.upper.layerBelow_succ
      (b1213ThinLayer_index_lt hwf a) belowUpper
  have inInterval : a ∈ C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero :=
    (C.refinement.mem_atomsThinIcc C.zetaD sel.upper.zetaZero a).mpr
      ⟨bounds.1, ThinLayer.le_of_lt bounds.2.1, belowZero⟩
  have outsideD : a ∉ C.refinement.atomsAtThin C.zetaD := by
    intro inD
    have layerEqual := (C.refinement.mem_atomsAtThin C.zetaD a).mp inD
    have strict := bounds.2.1
    rw [layerEqual.2] at strict
    exact ThinLayer.lt_irrefl C.zetaD strict
  obtain ⟨a0, b0, ha0, hb0, onLine0, onLineQ, original, outsideD0⟩ := partner
  have relocated := q1215_originalY_sameLine_connected hpath hgeom
    inY inInterval ha0 onLine onLine0
  have connected : M.SameBondComponentWithin
      (C.refinement.atomsThinIcc C.zetaD sel.upper.zetaZero)
      ⟨a, inInterval⟩ ⟨b0, hb0⟩ :=
    Relation.EqvGen.trans _ _ _ relocated original
  have zeroBelow : sel.upper.zetaZero.Lt C.zetaU := by
    rw [upper]
    exact sel.upper.zetaZero_lt
  refine q1215_originalPartner_cleanupBond hpath hacyclic hreg htop hbottom
    hfull hgeom reaches finished R keep forms zeroBelow capture closed
    inInterval hb0 onLine connected outsideD outsideD0 ?_
  intro hx hy connection
  exact separated q hq distinct ⟨a, b0, hx, hy, onLine, onLineQ, connection⟩

end Boltzmann.Molecule.RawIncidence
