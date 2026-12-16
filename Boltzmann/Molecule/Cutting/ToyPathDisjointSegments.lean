module

public import Boltzmann.Molecule.Cutting.ToyBasic
public import Boltzmann.Molecule.DisjointUnion

/-!
# Original segments in a disjoint union of C-molecules

Adding an independent lower collision uses the existing disjoint-union
constructor. In a C-molecule each maximal ov-segment is one original edge.
Its incident atom set in the union is exactly the mapped source atom set.
The two mapped ranges are disjoint, so the original NoTwoOvSegments
property transfers from both summands without a new structural assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (left right : RawIncidence)
variable (hleft : left.IsCMolecule) (hright : right.IsCMolecule)

include hleft hright

private theorem unionC : (disjointUnion left right).IsCMolecule := by
  intro atom
  apply disjointUnion_atom_cases left right
    (fun atom => (disjointUnion left right).atomKind atom = .C)
    (fun atom => by
      rw [disjointUnion_atomKind_inl]
      exact hleft atom)
    (fun atom => by
      rw [disjointUnion_atomKind_inr]
      exact hright atom) atom

include hleft hright

/-- The atoms of an original left segment are exactly its actual mapped
atom identities in the native disjoint union. -/
theorem toy_disjointUnion_segmentAtoms_inl (edge : left.Edge) :
    (disjointUnion left right).segmentAtoms (inlEdge left right edge) =
      (left.segmentAtoms edge).map (inlAtom left right) := by
  classical
  ext atom
  rw [(disjointUnion left right).mem_segmentAtoms]
  simp only [(disjointUnion left right).toy_sameMaximalOvSegment_iff
    (unionC left right hleft hright)]
  constructor
  · rintro ⟨port, hatom, hedge⟩
    revert hatom hedge
    apply disjointUnion_port_cases left right
      (fun port => (disjointUnion left right).portAtom port = atom →
        inlEdge left right edge = (disjointUnion left right).portEdge port →
          atom ∈ (left.segmentAtoms edge).map (inlAtom left right))
    · intro port hatom hedge
      rw [disjointUnion_portAtom_inl] at hatom
      rw [disjointUnion_portEdge_inl] at hedge
      apply Finset.mem_map.mpr
      refine ⟨left.portAtom port, ?_, hatom⟩
      rw [left.mem_segmentAtoms]
      exact ⟨port, rfl, (left.toy_sameMaximalOvSegment_iff hleft).mpr
        ((inlEdge left right).injective hedge)⟩
    · intro port _ hedge
      rw [disjointUnion_portEdge_inr] at hedge
      exact False.elim (inlEdge_ne_inrEdge left right edge (right.portEdge port) hedge)
  · rintro hmem
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_map.mp hmem
    obtain ⟨port, hatom, hedge⟩ := (left.mem_segmentAtoms edge source).mp hsource
    refine ⟨inlPort left right port, ?_, ?_⟩
    · change (disjointUnion left right).portAtom (inlPort left right port) =
        inlAtom left right source
      rw [disjointUnion_portAtom_inl]
      exact congrArg (inlAtom left right) hatom
    · change inlEdge left right edge =
        (disjointUnion left right).portEdge (inlPort left right port)
      rw [disjointUnion_portEdge_inl]
      exact congrArg (inlEdge left right)
        ((left.toy_sameMaximalOvSegment_iff hleft).mp hedge)

/-- The right segment keeps precisely its own original atom identities. -/
theorem toy_disjointUnion_segmentAtoms_inr (edge : right.Edge) :
    (disjointUnion left right).segmentAtoms (inrEdge left right edge) =
      (right.segmentAtoms edge).map (inrAtom left right) := by
  classical
  ext atom
  rw [(disjointUnion left right).mem_segmentAtoms]
  simp only [(disjointUnion left right).toy_sameMaximalOvSegment_iff
    (unionC left right hleft hright)]
  constructor
  · rintro ⟨port, hatom, hedge⟩
    revert hatom hedge
    apply disjointUnion_port_cases left right
      (fun port => (disjointUnion left right).portAtom port = atom →
        inrEdge left right edge = (disjointUnion left right).portEdge port →
          atom ∈ (right.segmentAtoms edge).map (inrAtom left right))
    · intro port _ hedge
      rw [disjointUnion_portEdge_inl] at hedge
      exact False.elim (inlEdge_ne_inrEdge left right (left.portEdge port) edge hedge.symm)
    · intro port hatom hedge
      rw [disjointUnion_portAtom_inr] at hatom
      rw [disjointUnion_portEdge_inr] at hedge
      apply Finset.mem_map.mpr
      refine ⟨right.portAtom port, ?_, hatom⟩
      rw [right.mem_segmentAtoms]
      exact ⟨port, rfl, (right.toy_sameMaximalOvSegment_iff hright).mpr
        ((inrEdge left right).injective hedge)⟩
  · intro hmem
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_map.mp hmem
    obtain ⟨port, hatom, hedge⟩ := (right.mem_segmentAtoms edge source).mp hsource
    refine ⟨inrPort left right port, ?_, ?_⟩
    · change (disjointUnion left right).portAtom (inrPort left right port) =
        inrAtom left right source
      rw [disjointUnion_portAtom_inr]
      exact congrArg (inrAtom left right) hatom
    · change inrEdge left right edge =
        (disjointUnion left right).portEdge (inrPort left right port)
      rw [disjointUnion_portEdge_inr]
      exact congrArg (inrEdge left right)
        ((right.toy_sameMaximalOvSegment_iff hright).mp hedge)

/-- NoTwoOvSegments is preserved by the native disjoint union of two
C-molecules. Each source property remains an explicit premise. -/
theorem toy_disjointUnion_noTwoOvSegments
    (hleft104 : left.NoTwoOvSegments) (hright104 : right.NoTwoOvSegments) :
    (disjointUnion left right).NoTwoOvSegments := by
  classical
  intro a b hab e f hae hbe haf hbf
  apply ((disjointUnion left right).toy_sameMaximalOvSegment_iff
    (unionC left right hleft hright)).mpr
  revert hae hbe haf hbf
  apply disjointUnion_edge_cases left right
    (fun e => a ∈ (disjointUnion left right).segmentAtoms e →
      b ∈ (disjointUnion left right).segmentAtoms e →
      a ∈ (disjointUnion left right).segmentAtoms f →
      b ∈ (disjointUnion left right).segmentAtoms f → e = f)
  · intro e
    apply disjointUnion_edge_cases left right
      (fun f => a ∈ (disjointUnion left right).segmentAtoms (inlEdge left right e) →
        b ∈ (disjointUnion left right).segmentAtoms (inlEdge left right e) →
        a ∈ (disjointUnion left right).segmentAtoms f →
        b ∈ (disjointUnion left right).segmentAtoms f → inlEdge left right e = f)
    · intro f hae hbe haf hbf
      rw [toy_disjointUnion_segmentAtoms_inl left right hleft hright] at hae hbe haf hbf
      obtain ⟨a', haeSource, rfl⟩ := Finset.mem_map.mp hae
      obtain ⟨b', hbeSource, rfl⟩ := Finset.mem_map.mp hbe
      have haf' : a' ∈ left.segmentAtoms f := by simpa using haf
      have hbf' : b' ∈ left.segmentAtoms f := by simpa using hbf
      exact congrArg (inlEdge left right)
        ((left.toy_sameMaximalOvSegment_iff hleft).mp
          (hleft104 a' b' (fun heq => hab (congrArg (inlAtom left right) heq))
            e f haeSource hbeSource haf' hbf'))
    · intro f hae _ haf _
      rw [toy_disjointUnion_segmentAtoms_inl left right hleft hright] at hae
      rw [toy_disjointUnion_segmentAtoms_inr left right hleft hright] at haf
      obtain ⟨a', _, ha⟩ := Finset.mem_map.mp hae
      obtain ⟨b', _, hb⟩ := Finset.mem_map.mp haf
      exact False.elim (inlAtom_ne_inrAtom left right a' b' (ha.trans hb.symm))
  · intro e
    apply disjointUnion_edge_cases left right
      (fun f => a ∈ (disjointUnion left right).segmentAtoms (inrEdge left right e) →
        b ∈ (disjointUnion left right).segmentAtoms (inrEdge left right e) →
        a ∈ (disjointUnion left right).segmentAtoms f →
        b ∈ (disjointUnion left right).segmentAtoms f → inrEdge left right e = f)
    · intro f hae _ haf _
      rw [toy_disjointUnion_segmentAtoms_inr left right hleft hright] at hae
      rw [toy_disjointUnion_segmentAtoms_inl left right hleft hright] at haf
      obtain ⟨a', _, ha⟩ := Finset.mem_map.mp hae
      obtain ⟨b', _, hb⟩ := Finset.mem_map.mp haf
      exact False.elim (inlAtom_ne_inrAtom left right b' a' (hb.trans ha.symm))
    · intro f hae hbe haf hbf
      rw [toy_disjointUnion_segmentAtoms_inr left right hleft hright] at hae hbe haf hbf
      obtain ⟨a', haeSource, rfl⟩ := Finset.mem_map.mp hae
      obtain ⟨b', hbeSource, rfl⟩ := Finset.mem_map.mp hbe
      have haf' : a' ∈ right.segmentAtoms f := by simpa using haf
      have hbf' : b' ∈ right.segmentAtoms f := by simpa using hbf
      exact congrArg (inrEdge left right)
        ((right.toy_sameMaximalOvSegment_iff hright).mp
          (hright104 a' b' (fun heq => hab (congrArg (inrAtom left right) heq))
            e f haeSource hbeSource haf' hbf'))

end

end Boltzmann.Molecule.RawIncidence
