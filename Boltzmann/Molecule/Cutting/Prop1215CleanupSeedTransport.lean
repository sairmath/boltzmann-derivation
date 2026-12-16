module

public import Boltzmann.Molecule.Cutting.Prop1215OriginalCountedLowerSeed
public import Boltzmann.Molecule.Cutting.UpSigma

/-!
# Original counted lower seeds survive the same cleanup

Definition 12.14 and Proposition 12.15(3b), printed pp.145--149. Retain the
upper endpoint of the old-state seed and use its exact surviving port form.
A port is a bond only when its whole original maximal ov-segment is intact,
so this transports the SAME bond and its lower endpoint to the SAME cleanup
remainder. Membership of the lower endpoint is derived, not assumed.

The supplied keep/forms facts are outputs of the actual cleanup run. No new
run is chosen here. The finite injection giving the component bound G, and
the separate selected-line rhoThird/4 bound, remain downstream work.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An original component counted by G supplies a surviving lower seed in
the SAME given cleanup run, using only its actual upper retention and port
form preservation. No lower survival or component equality is supplied. -/
theorem q1215_countedComponent_cleanupSeed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) (R : M.proposition1217Run)
    (keep : C.upSet st.remaining ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining →
      M.portForm R.remaining p = M.portForm st.remaining p)
    (c : M.BondComponent (C.refinement.atomsAtThin C.zetaD))
    (attached : (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      C.upTarget).Nonempty)
    (counted : 2 ≤ (M.udBondsBetween C.hbond
      (M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
      (C.refinement.atomsAtThin C.zetaU ∪
        C.refinement.atomsThinIoo C.zetaD C.zetaU)).card) :
    ∃ e : M.BondEdge,
      M.SegmentIntact R.remaining e.1 ∧
      C.hbond.parentAtom e ∈ C.upSet st.remaining ∧
      C.hbond.childAtom e ∈ C.downSet st.remaining ∩ R.remaining ∧
      C.hbond.childAtom e ∈
        M.componentOfClass (C.refinement.atomsAtThin C.zetaD) c := by
  classical
  obtain ⟨e, intact, parent, child, component⟩ :=
    q1215_originalCountedComponent_has_survivingLowerBond
      hpath hacyclic hreg htop hbottom hfull hgeom reaches finished c attached counted
  have oldPortIntact : M.SegmentIntact st.remaining
      (M.portEdge (C.hbond.portOnSide e .bottom)) := by
    simpa only [C.hbond.portEdge_portOnSide] using intact
  have oldForm : M.portForm st.remaining (C.hbond.portOnSide e .bottom) = .bond := by
    rw [M.portForm_of_intact oldPortIntact, C.hbond.portEdge_portOnSide]
    exact e.2
  have currentForm : M.portForm R.remaining (C.hbond.portOnSide e .bottom) = .bond :=
    (forms _ (keep parent)).trans oldForm
  have currentIntact : M.SegmentIntact R.remaining e.1 := by
    have bond := (M.portForm_eq_bond_iff R.remaining
      (C.hbond.portOnSide e .bottom)).mp currentForm
    simpa only [C.hbond.portEdge_portOnSide] using bond.1
  refine ⟨e, currentIntact, parent, Finset.mem_inter.mpr ⟨child, ?_⟩, component⟩
  exact currentIntact (tc15_childAtom_mem_segmentAtoms C.hbond e)

end Boltzmann.Molecule.RawIncidence
