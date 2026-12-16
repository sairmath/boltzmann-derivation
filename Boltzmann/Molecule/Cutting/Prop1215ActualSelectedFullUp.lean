module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFullUpComponents
public import Boltzmann.Molecule.Cutting.Prop1215ActualYAttachment
public import Boltzmann.Molecule.Cutting.Prop1215OriginalYSource

/-!
# The actual selected Option 1 full-upper-component bound

The first bound in Proposition 12.15(3b), printed page 148, on the SAME
given finished Option 1 execution. The actual selected lines produce the
original Y-to-upper-layer bonds; their preservation on this execution
produces its surviving Y attachments; the full-component injection then
gives the original `10 * cFive^-1 * rhoThird` bound.

No original attachment, post-state attachment, or global no-splitting
premise is supplied. Both execution invariants are derived from reaches.
Geometry, literal selected upper/Y identities, the P12.13 numerical input,
and the existing forest/unique-attachment constructor inputs remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual selected source yields the original full-upper bound on the
same terminal state, without supplied hY, original attachment or hsplit. -/
theorem q1215_opt1FullUpComponentBound_of_selection
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (reaches : M.Opt1Reaches C (opt1Start C) st)
    (hs : st.stage = .finished)
    (hforestU : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (hforestY : M.IsForestIn C.hbond C.Ycomp)
    (hforestD : M.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (huniqY : M.ForestUnionUniqueAttachment C.hbond
      (st.remaining ∩ C.Ycomp)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU))
    (huniqA : M.ForestUnionUniqueAttachment C.hbond
      (C.addedPart st.remaining)
      (st.remaining ∩ C.refinement.atomsAtThin C.zetaU ∪
        st.remaining ∩ C.Ycomp))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212 C.layers C.hbond C.refinement gamma K)
    (h1213 : Proposition1213Bounds sel) (hzeta : C.zetaU = sel.upper.zetaU)
    (selectedY : C.Ycomp = proposition1213Y C.refinement C.hbond
      (C.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet
      (some C.zetaD) sel.upper.zetaU) :
    let hinv : M.Opt1Invariant C st :=
      opt1_invariant_of_reaches reaches (opt1_invariant_start C)
    let hmono : M.Opt1MonoInvariant C st :=
      M.opt1_monoInvariant_of_reaches hpath hacyclic hreg htop hbottom hgeom
        reaches ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
          M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
    (opt1UDMolecule M htop hbottom hgeom hinv hmono hs hforestU hforestY
      hforestD huniqY huniqA).FullUpComponentBound K.cFive (sel.rhoThird : ℝ) := by
  let hinv : M.Opt1Invariant C st :=
    opt1_invariant_of_reaches reaches (opt1_invariant_start C)
  let hmono : M.Opt1MonoInvariant C st :=
    M.opt1_monoInvariant_of_reaches hpath hacyclic hreg htop hbottom hgeom
      reaches ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
        M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
  have original := q1215_originalYAttachment_of_selection hpath hgeom
    sel.upper hzeta selectedY
  have attached : M.tb15YAttachment C st.remaining :=
    q1215_yAttachment_of_reaches hpath hacyclic hreg htop hbottom hfull
      hgeom reaches original
  exact q1215_opt1FullUpComponentBound hpath htop hbottom hgeom hinv hmono hs
    hforestU hforestY hforestD huniqY huniqA h1213 hzeta attached

end Boltzmann.Molecule.RawIncidence
