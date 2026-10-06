module

public import Boltzmann.Molecule.Cutting.ToyCutRawArity

/-! # Actual serial pairing and parent order after a cut

Every local serial pair is inherited from its original atom. The original
line label is used only for this local pairing. Global output lines will be
its actual serial components. Surviving parent bonds reflect to original
parent bonds, so cutting cannot create a parent cycle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyCutRaw_edgeAtAtomOnSide_original (M : RawIncidence) (A : Finset M.Atom)
    {a : M.Atom} {s : Side} {e : (M.toyCutRaw A).Edge}
    (h : (M.toyCutRaw A).EdgeAtAtomOnSide a s e) :
    M.EdgeAtAtomOnSide a s (M.toyCutEdgeEquiv A e).1.1 := by
  obtain ⟨p, ha, hs, he⟩ := ((M.toyCutRaw A).edgeAtAtomOnSide_iff a s e).mp h
  refine (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, ha, hs, ?_⟩
  exact ((M.toyCutRaw_portEdge_eq_iff_decode A p e).mp he).1

/-- An incident edge copy is on its atom's actual cut side. -/
theorem toyCutRaw_copySide_of_incidence (M : RawIncidence) (A : Finset M.Atom)
    {a : M.Atom} {s : Side} {e : (M.toyCutRaw A).Edge}
    (h : (M.toyCutRaw A).EdgeAtAtomOnSide a s e) :
    (M.toyCutEdgeEquiv A e).1.2 = decide (a ∈ A) := by
  obtain ⟨p, ha, _, he⟩ := ((M.toyCutRaw A).edgeAtAtomOnSide_iff a s e).mp h
  have hc := ((M.toyCutRaw_portEdge_eq_iff_decode A p e).mp he).2.symm
  change M.portAtom p = a at ha
  simpa only [toyCutPortSide, ha] using hc

/-- At a fixed atom an original edge has exactly one output copy. -/
theorem toyCutRaw_edge_eq_of_at_atom (M : RawIncidence) (A : Finset M.Atom)
    {a : M.Atom} {s t : Side} {e f : (M.toyCutRaw A).Edge}
    (he : (M.toyCutRaw A).EdgeAtAtomOnSide a s e)
    (hf : (M.toyCutRaw A).EdgeAtAtomOnSide a t f)
    (horiginal : (M.toyCutEdgeEquiv A e).1.1 = (M.toyCutEdgeEquiv A f).1.1) : e = f := by
  apply (M.toyCutEdgeEquiv A).injective
  apply Subtype.ext
  apply Prod.ext horiginal
  exact (M.toyCutRaw_copySide_of_incidence A he).trans
    (M.toyCutRaw_copySide_of_incidence A hf).symm

theorem toyCutRaw_serialAt_original (M : RawIncidence) (A : Finset M.Atom)
    {a : M.Atom} {e f : (M.toyCutRaw A).Edge}
    (h : (M.toyCutRaw A).SerialAt a e f) :
    M.SerialAt a (M.toyCutEdgeEquiv A e).1.1 (M.toyCutEdgeEquiv A f).1.1 :=
  ⟨M.toyCutRaw_edgeAtAtomOnSide_original A h.1,
    M.toyCutRaw_edgeAtAtomOnSide_original A h.2.1, h.2.2⟩

/-- Every retained bottom incidence still has its original serial partner. -/
theorem toyCutRaw_bottomSerial (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (a : M.Atom) (e : (M.toyCutRaw A).Edge)
    (he : (M.toyCutRaw A).EdgeAtAtomOnSide a .bottom e) :
    ∃ f : (M.toyCutRaw A).Edge, (M.toyCutRaw A).SerialAt a e f := by
  obtain ⟨p, hpa, hps, hpe⟩ := ((M.toyCutRaw A).edgeAtAtomOnSide_iff _ _ _).mp he
  obtain ⟨upper, hu⟩ := hpath.exists_serialAt_portEdge
    ((M.mem_bottomPortsAt a p).mpr ⟨hpa, hps⟩)
  obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hu.2.1
  refine ⟨(M.toyCutRaw A).portEdge q, he, ?_, ?_⟩
  · exact ((M.toyCutRaw A).edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqa, hqs, rfl⟩
  · have hp := ((M.toyCutRaw_portEdge_eq_iff_decode A p e).mp hpe).1
    change M.lineOfEdge (M.toyCutEdgeEquiv A e).1.1 =
      M.lineOfEdge (M.toyCutEdgeEquiv A ((M.toyCutRaw A).portEdge q)).1.1
    rw [M.toyCutRaw_portEdge_original, ← hp, hqe]
    exact hu.2.2

/-- Every retained top incidence still has its original serial predecessor. -/
theorem toyCutRaw_topSerial (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (a : M.Atom) (e : (M.toyCutRaw A).Edge)
    (he : (M.toyCutRaw A).EdgeAtAtomOnSide a .top e) :
    ∃ f : (M.toyCutRaw A).Edge, (M.toyCutRaw A).SerialAt a f e := by
  have original := M.toyCutRaw_edgeAtAtomOnSide_original A he
  obtain ⟨lower, hl⟩ := hpath.exists_serialAt_of_top_incidence original
  obtain ⟨p, hpa, hps, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hl.1
  refine ⟨(M.toyCutRaw A).portEdge p, ?_, he, ?_⟩
  · exact ((M.toyCutRaw A).edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hps, rfl⟩
  · rw [M.toyCutRaw_lineOfEdge, M.toyCutRaw_portEdge_original,
      M.toyCutRaw_lineOfEdge, hpe]
    exact hl.2.2

/-- Serial pairing remains unique at every atom and old line label. -/
theorem toyCutRaw_serialUnique (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (a : M.Atom)
    (e f e' f' : (M.toyCutRaw A).Edge)
    (h : (M.toyCutRaw A).SerialAt a e f)
    (h' : (M.toyCutRaw A).SerialAt a e' f')
    (hline : (M.toyCutRaw A).lineOfEdge e = (M.toyCutRaw A).lineOfEdge e') :
    e = e' ∧ f = f' := by
  have horiginal := M.serialAt_edges_eq_of_same_atom_line hpath hline rfl
    (M.toyCutRaw_serialAt_original A h) (M.toyCutRaw_serialAt_original A h')
  exact ⟨M.toyCutRaw_edge_eq_of_at_atom A h.1 h'.1 horiginal.1,
    M.toyCutRaw_edge_eq_of_at_atom A h.2.1 h'.2.1 horiginal.2⟩

/-- A surviving oriented bond is the same oriented original bond. -/
theorem toyCutRaw_parentVia_original (M : RawIncidence) (A : Finset M.Atom)
    {e : (M.toyCutRaw A).Edge} {parent child : M.Atom}
    (h : (M.toyCutRaw A).ParentVia e parent child) :
    M.ParentVia (M.toyCutEdgeEquiv A e).1.1 parent child :=
  ⟨((M.toyCutRaw_bond_iff A e).mp h.1).2,
    M.toyCutRaw_edgeAtAtomOnSide_original A h.2.1,
    M.toyCutRaw_edgeAtAtomOnSide_original A h.2.2⟩

theorem toyCutRaw_parent_original (M : RawIncidence) (A : Finset M.Atom)
    {parent child : M.Atom} (h : (M.toyCutRaw A).Parent parent child) :
    M.Parent parent child := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, M.toyCutRaw_parentVia_original A he⟩

theorem toyCutRaw_parentAcyclic (M : RawIncidence) (A : Finset M.Atom)
    (hacyclic : M.ParentAcyclic) : (M.toyCutRaw A).ParentAcyclic := by
  intro a ha
  apply hacyclic a
  exact Relation.TransGen.mono (fun _ _ h => M.toyCutRaw_parent_original A h) a a ha

end Boltzmann.Molecule.RawIncidence
