module

public import Boltzmann.Estimates.Prop1215ActualMiddleSegmentSweep
public import Boltzmann.Molecule.Cutting.Prop1213ThinBoundaryBonds

/-!
# An actual bond leaves no intervening thin atom on its particle line

Read the certified line order at the bond's endpoints. Every atom of that
line lies weakly below its child or weakly above its parent. Consequently a
bond directly joining the two thin boundaries has no strict-middle atom
anywhere on its maximal ov-segment, so the literal middle-outside cut keeps
that segment intact. No all-port segment-zone condition is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem chain_order
    {M : RawIncidence} {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {P : M.Atom → Prop} {a b : M.Atom}
    (chain : Relation.ReflTransGen (fun a b => M.Parent a b ∧ P a ∧ P b) a b) :
    (R.thinLayer b).Le (R.thinLayer a) := by
  induction chain with
  | refl => exact ThinLayer.le_refl _
  | tail _ step ih => exact ThinLayer.le_trans (ordered _ _ step.1) ih

private theorem bottom_owner_eq
    {M : RawIncidence} (path : M.LinePathWellFormed) {a b : M.Atom} {e : M.Edge}
    (first : M.R105BottomEdge a e) (second : M.R105BottomEdge b e) : a = b := by
  rcases M.r105_comparison path first second rfl rfl with equal | before | before
  · exact equal.1
  · exact False.elim (path.edgePrecedes_irrefl e before)
  · exact False.elim (path.edgePrecedes_irrefl e before)

/-- Actual line order places every atom outside the strict thin gap of an
original bond: at or below its child, or at or above its parent. -/
theorem q1215_actual_bond_thin_gap
    {M : RawIncidence} (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (e : M.BondEdge) {a : M.Atom} (onLine : M.AtomOnLine a (M.lineOfEdge e.val)) :
    (R.thinLayer a).Le (R.thinLayer (hbond.childAtom e)) ∨
      (R.thinLayer (hbond.parentAtom e)).Le (R.thinLayer a) := by
  have parentBottom : M.R105BottomEdge (hbond.parentAtom e) e.val := by
    obtain ⟨p, atom, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp (hbond.parentVia_endpoints e).2.1
    obtain ⟨upper, serial⟩ := path.exists_serialAt_portEdge ((M.mem_bottomPortsAt _ p).mpr ⟨atom, side⟩)
    exact ⟨upper, edge ▸ serial⟩
  obtain ⟨f, bottom, sameLine⟩ := M.r105_exists_bottomEdge path onLine
  rcases M.r105_comparison path bottom parentBottom sameLine rfl with equal | before | after
  · exact Or.inr (equal.1 ▸ ThinLayer.le_refl _)
  · apply Or.inl
    cases before with
    | single next =>
        obtain ⟨b, serial⟩ := next
        have childEq : b = hbond.childAtom e :=
          hbond.eq_childAtom_of_parentVia ⟨e.property, (hbond.parentVia_endpoints e).2.1, serial.2.1⟩
        have atomEq := bottom_owner_eq path bottom ⟨e.val, serial⟩
        rw [atomEq, childEq]
        exact ThinLayer.le_refl _
    | @tail middle _ before next =>
        obtain ⟨b, serial⟩ := next
        have childEq : b = hbond.childAtom e :=
          hbond.eq_childAtom_of_parentVia ⟨e.property, (hbond.parentVia_endpoints e).2.1, serial.2.1⟩
        have le := chain_order R ordered
          (M.r105ParentChain_of_edgePrecedes path bottom ⟨e.val, serial⟩ sameLine before)
        rwa [childEq] at le
  · exact Or.inr (chain_order R ordered
      (M.r105ParentChain_of_edgePrecedes path parentBottom bottom rfl after))

/-- A bond joining the two thin boundaries has no strict-middle atom on
its maximal ov-segment, including its possible O-atom extensions. -/
theorem q1215_spanning_bond_segment_avoids_middle
    {M : RawIncidence} (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (e : M.BondEdge)
    (parent : hbond.parentAtom e ∈ R.atomsAtThin upper)
    (child : hbond.childAtom e ∈ R.atomsAtThin lower)
    {a : M.Atom} (onSegment : a ∈ M.segmentAtoms e.val) :
    a ∉ R.atomsThinIoo lower upper := by
  intro middle
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms e.val a).mp onSegment
  have onLine : M.AtomOnLine a (M.lineOfEdge e.val) :=
    ⟨p, owner, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  have bounds := (R.mem_atomsThinIoo lower upper a).mp middle
  have high := ((R.mem_atomsAtThin upper _).mp parent).2
  have low := ((R.mem_atomsAtThin lower _).mp child).2
  rcases q1215_actual_bond_thin_gap path hbond R ordered e onLine with below | above
  · rw [low] at below
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le bounds.2.1 below)
  · rw [high] at above
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_le_of_lt above bounds.2.2)

/-- The actual middle-outside deletion keeps every original bond spanning
the two thin boundaries intact, with no segment-zone premise. -/
theorem q1215_spanning_bond_middle_cut_intact
    {M : RawIncidence} (path : M.LinePathWellFormed) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (e : M.BondEdge)
    (parent : C.hbond.parentAtom e ∈ C.refinement.atomsAtThin C.zetaU)
    (child : C.hbond.childAtom e ∈ C.refinement.atomsAtThin C.zetaD) :
    M.SegmentIntact (Finset.univ \ C.outside) e.val := by
  intro a member
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun outside =>
    q1215_spanning_bond_segment_avoids_middle path C.hbond C.refinement ordered
      C.zetaD C.zetaU e parent child member (Finset.mem_sdiff.mp outside).1⟩

end Boltzmann.HardSphere
