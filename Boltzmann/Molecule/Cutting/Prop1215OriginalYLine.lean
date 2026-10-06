module

public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Remark105
public import Boltzmann.Molecule.Cutting.Remark106

/-!
# Original same-line transport from a Y anchor

The existing Option1 geometry keeps ancestors of the upper zone and
descendants of the lower zone inside refinement survivors. A Y atom is in
both zones, so the actual same-line parent chain from it to another atom
of the selected interval stays in that interval. All bonds and endpoints
are those of the SAME original incidence.

No global survivor line-convexity or extra connection/survival premise is
used. A partner endpoint whose middle component is outside Y is not covered.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2594_parent_zone_transport
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {parent child : M.Atom} (step : M.Parent parent child) :
    (child ∈ C.upZone → parent ∈ C.upZone) ∧
      (parent ∈ C.downZone → child ∈ C.downZone) := by
  obtain ⟨edge, via⟩ := step
  obtain ⟨bottom, top, bottomAtom, bottomSide, bottomEdge,
    topAtom, topSide, topEdge⟩ := M.exists_ports_of_parentVia via
  have endpoints := M.r106_mem_segmentAtoms_of_parentVia via
  constructor
  · intro childZone
    have portZone : M.portAtom top ∈ C.upZone := by
      rw [topAtom]
      exact childZone
    have parentSegment : parent ∈ M.segmentAtoms (M.portEdge top) := by
      rw [topEdge]
      exact endpoints.1
    exact hgeom.topSegment top portZone topSide parentSegment
  · intro parentZone
    have portZone : M.portAtom bottom ∈ C.downZone := by
      rw [bottomAtom]
      exact parentZone
    have childSegment : child ∈ M.segmentAtoms (M.portEdge bottom) := by
      rw [bottomEdge]
      exact endpoints.2
    exact hgeom.bottomSegment bottom portZone bottomSide childSegment

private theorem c2594_chain_interval_connection
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {zetaZero : ThinLayer C.layers.bounds} {high low : M.Atom}
    (chain : Relation.ReflTransGen M.Parent high low) :
    (C.refinement.thinLayer low).Le (C.refinement.thinLayer high) ∧
    (high ∈ C.downZone → low ∈ C.downZone) ∧
    (∀ (highMem : high ∈ C.refinement.atomsThinIcc C.zetaD zetaZero)
      (lowMem : low ∈ C.refinement.atomsThinIcc C.zetaD zetaZero),
      high ∈ C.downZone ∨ low ∈ C.upZone →
      M.SameBondComponentWithin
        (C.refinement.atomsThinIcc C.zetaD zetaZero)
        ⟨high, highMem⟩ ⟨low, lowMem⟩) := by
  induction chain with
  | refl =>
      refine ⟨ThinLayer.le_refl _, fun member => member, ?_⟩
      intro _ _ _
      exact Relation.EqvGen.refl _
  | @tail previous current chain step ih =>
      have zones := c2594_parent_zone_transport hgeom step
      have adjacentLayers := hgeom.parentThin previous current step
      refine ⟨ThinLayer.le_trans adjacentLayers ih.1,
        fun member => zones.2 (ih.2.1 member), ?_⟩
      intro highMem currentMem zoneWitness
      have previousSurvives : previous ∈ C.refinement.survivors := by
        rcases zoneWitness with highZone | currentZone
        · exact yfe_downZone_subset_survivors hgeom (ih.2.1 highZone)
        · exact yfe_upZone_subset_survivors hgeom (zones.1 currentZone)
      have highBounds :=
        (C.refinement.mem_atomsThinIcc C.zetaD zetaZero high).mp highMem
      have currentBounds :=
        (C.refinement.mem_atomsThinIcc C.zetaD zetaZero current).mp currentMem
      have previousMem : previous ∈ C.refinement.atomsThinIcc C.zetaD zetaZero :=
        (C.refinement.mem_atomsThinIcc C.zetaD zetaZero previous).mpr
          ⟨(C.refinement.mem_survivors previous).mp previousSurvives,
            ThinLayer.le_trans currentBounds.2.1 adjacentLayers,
            ThinLayer.le_trans ih.1 highBounds.2.2⟩
      have previousProtected : high ∈ C.downZone ∨ previous ∈ C.upZone := by
        rcases zoneWitness with highZone | currentZone
        · exact Or.inl highZone
        · exact Or.inr (zones.1 currentZone)
      exact Relation.EqvGen.trans _ _ _
        (ih.2.2 highMem previousMem previousProtected)
        (Relation.EqvGen.rel _ _ (Or.inl step))

/-- A Y anchor and another atom of the SAME original thin interval on the
SAME particle line are connected within that interval. Survival of the
intermediate atoms follows from existing Option1 geometry, not from an
assumed global refinement-convexity or endpoint-connection certificate. -/
theorem q1215_originalY_sameLine_connected
    (hpath : M.LinePathWellFormed)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {zetaZero : ThinLayer C.layers.bounds} {p : M.Line}
    {a b : M.Atom}
    (haY : a ∈ C.Ycomp)
    (ha : a ∈ C.refinement.atomsThinIcc C.zetaD zetaZero)
    (hb : b ∈ C.refinement.atomsThinIcc C.zetaD zetaZero)
    (hap : M.AtomOnLine a p) (hbp : M.AtomOnLine b p) :
    M.SameBondComponentWithin
      (C.refinement.atomsThinIcc C.zetaD zetaZero) ⟨a, ha⟩ ⟨b, hb⟩ := by
  have anchorUp : a ∈ C.upZone := Finset.mem_union_left _ haY
  have anchorDown : a ∈ C.downZone := Finset.mem_union_left _ haY
  obtain ⟨edgeA, bottomA, lineA⟩ := r105_exists_bottomEdge hpath hap
  obtain ⟨edgeB, bottomB, lineB⟩ := r105_exists_bottomEdge hpath hbp
  rcases r105_comparison hpath bottomA bottomB lineA lineB with
    ⟨equal, _⟩ | below | above
  · subst b
    exact Relation.EqvGen.refl _
  · have bounded := r105ParentChain_of_edgePrecedes hpath bottomA bottomB lineA below
    have original : Relation.ReflTransGen M.Parent b a := by
      exact Relation.ReflTransGen.mono (fun _ _ step => step.1) b a bounded
    exact Relation.EqvGen.symm _ _
      ((c2594_chain_interval_connection hgeom (zetaZero := zetaZero)
        original).2.2 hb ha (Or.inr anchorUp))
  · have bounded := r105ParentChain_of_edgePrecedes hpath bottomB bottomA lineB above
    have original : Relation.ReflTransGen M.Parent a b := by
      exact Relation.ReflTransGen.mono (fun _ _ step => step.1) a b bounded
    exact (c2594_chain_interval_connection hgeom (zetaZero := zetaZero)
      original).2.2 ha hb (Or.inl anchorDown)

end Boltzmann.Molecule.RawIncidence
