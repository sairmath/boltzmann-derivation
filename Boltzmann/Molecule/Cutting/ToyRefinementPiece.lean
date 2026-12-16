module

public import Boltzmann.Molecule.Cutting.ToyFreePieceForms
public import Boltzmann.Molecule.Cutting.ToyFreePieceStructure

/-!
# Actual current-state free pieces for nested toy refinements

The existing free-piece incidence carrier is reused literally. Only its
edge forms are updated for original segments already broken in the current
state. All atom, port, side, edge and line maps remain the existing maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The existing free piece at the actual current state: an already-broken
original segment remains fixed at its retained C-port. -/
noncomputable abbrev toyRefinementPiece (M : RawIncidence) (S A : Finset M.Atom) : RawIncidence :=
  { M.toyFreePiece A with
    edgeForm := fun e => if M.SegmentIntact S (M.toyFreeEdgeEquiv A e).1
      then (M.toyFreePiece A).edgeForm e else .nonemptyEnd .fixed }

/-- Pull an original atom subset back through the actual free-piece atom map. -/
noncomputable def toyRefinementAtoms (M : RawIncidence) (A T : Finset M.Atom) :
    Finset (M.toyFreePiece A).Atom :=
  Finset.univ.filter fun a => (M.toyFreeAtomEquiv A a).1 ∈ T

@[simp] theorem mem_toyRefinementAtoms (M : RawIncidence) (A T : Finset M.Atom)
    (a : (M.toyFreePiece A).Atom) :
    a ∈ M.toyRefinementAtoms A T ↔ (M.toyFreeAtomEquiv A a).1 ∈ T := by
  simp [toyRefinementAtoms]

/-- The actual current-state free piece is still a C-incidence carrier. -/
theorem toyRefinementPiece_isCMolecule (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) : (M.toyRefinementPiece S A).IsCMolecule :=
  M.toyFreePiece_isCMolecule hC A

/-- Updating the edge forms does not change the original segment incidence identities. -/
theorem toyRefinementPiece_mem_segmentAtoms (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (e : (M.toyRefinementPiece S A).Edge)
    (a : (M.toyRefinementPiece S A).Atom) :
    a ∈ (M.toyRefinementPiece S A).segmentAtoms e ↔
      (M.toyFreeAtomEquiv A a).1 ∈ M.segmentAtoms (M.toyFreeEdgeEquiv A e).1 :=
  M.toyFreePiece_mem_segmentAtoms hC A e a

/-- Intactness inside the realized macro tests precisely the retained original
segment atoms, rather than atoms outside the freed macro. -/
theorem toyRefinementPiece_intact_iff (M : RawIncidence) (hC : M.IsCMolecule)
    (S A T : Finset M.Atom) (e : (M.toyRefinementPiece S A).Edge) :
    (M.toyRefinementPiece S A).SegmentIntact (M.toyRefinementAtoms A T) e ↔
      M.segmentAtoms (M.toyFreeEdgeEquiv A e).1 ∩ A ⊆ T := by
  constructor
  · intro h a ha
    let n := (M.toyFreeAtomEquiv A).symm ⟨a, (Finset.mem_inter.mp ha).2⟩
    have hn : (M.toyFreeAtomEquiv A n).1 = a := by simp [n]
    have hnseg := (M.toyRefinementPiece_mem_segmentAtoms hC S A e n).mpr (hn.symm ▸ (Finset.mem_inter.mp ha).1)
    exact hn ▸ (M.mem_toyRefinementAtoms A T n).mp (h hnseg)
  · intro h n hn
    apply (M.mem_toyRefinementAtoms A T n).mpr
    exact h (Finset.mem_inter.mpr ⟨(M.toyRefinementPiece_mem_segmentAtoms hC S A e n).mp hn,
      (M.toyFreeAtomEquiv A n).2⟩)

/-- Outward incidence sees exactly the same retained original atom. -/
theorem toyRefinementPiece_seesAtom (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (p : (M.toyRefinementPiece S A).Port)
    (n : (M.toyRefinementPiece S A).Atom) :
    (M.toyRefinementPiece S A).SeesAtom p n ↔
      M.SeesAtom (M.toyFreePortEquiv A p).1 (M.toyFreeAtomEquiv A n).1 := by
  let F := M.toyRefinementPiece S A
  have fC := M.toyRefinementPiece_isCMolecule hC S A
  constructor
  · rintro (⟨hs, e, he, hc⟩ | ⟨hs, e, he, hc⟩)
    · have heq := F.toy_oSerialChain_eq fC hc
      subst e
      exact Or.inl ⟨hs, M.portEdge (M.toyFreePortEquiv A p).1, by
        simpa only [M.toyFreePiece_portEdge] using
          (M.toyFreePiece_edgeAtAtomOnSide A n .top ((M.toyFreePiece A).portEdge p)).mp he,
        Relation.ReflTransGen.refl⟩
    · have heq := F.toy_oSerialChain_eq fC hc
      subst e
      exact Or.inr ⟨hs, M.portEdge (M.toyFreePortEquiv A p).1, by
        simpa only [M.toyFreePiece_portEdge] using
          (M.toyFreePiece_edgeAtAtomOnSide A n .bottom ((M.toyFreePiece A).portEdge p)).mp he,
        Relation.ReflTransGen.refl⟩
  · rintro (⟨hs, e, he, hc⟩ | ⟨hs, e, he, hc⟩)
    · have heq := M.toy_oSerialChain_eq hC hc
      subst e
      exact Or.inl ⟨hs, F.portEdge p,
        (M.toyFreePiece_edgeAtAtomOnSide A n .top ((M.toyFreePiece A).portEdge p)).mpr (by
          simpa only [M.toyFreePiece_portEdge] using he), Relation.ReflTransGen.refl⟩
    · have heq := M.toy_oSerialChain_eq hC hc
      subst e
      exact Or.inr ⟨hs, F.portEdge p,
        (M.toyFreePiece_edgeAtAtomOnSide A n .bottom ((M.toyFreePiece A).portEdge p)).mpr (by
          simpa only [M.toyFreePiece_portEdge] using he), Relation.ReflTransGen.refl⟩

/-- Pointwise free-cut form in any current C-state. -/
theorem toyRefinement_original_piece_form (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S C : Finset M.Atom} {p : M.Port} (hp : M.portAtom p ∈ C) :
    M.piecePortForm S C p = if M.SegmentIntact S (M.portEdge p) then
      (if M.SegmentIntact C (M.portEdge p) then M.edgeForm (M.portEdge p) else .nonemptyEnd .free)
      else .nonemptyEnd .fixed := by
  by_cases hS : M.SegmentIntact S (M.portEdge p)
  · rw [ite_eq_left hS]
    by_cases hCint : M.SegmentIntact C (M.portEdge p)
    · rw [ite_eq_left hCint, M.piecePortForm_of_inside hS hCint]
    · rw [ite_eq_right hCint]
      apply M.piecePortForm_eq_free hS hCint
      rintro ⟨n, hn, _, hsee⟩
      exact hCint (M.toy_segmentIntact_of_seesAtom hpath hC hp hn hsee)
  · rw [ite_eq_right hS, M.piecePortForm_of_broken hS, M.portForm_of_broken_cAtom hS (hC _)]

/-- The edge form at every realized macro port is exactly the existing
current-state free-piece form, including all preexisting fixed ends. -/
theorem toyRefinementPiece_initial_form (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (p : (M.toyRefinementPiece S A).Port) :
    (M.toyRefinementPiece S A).edgeForm ((M.toyRefinementPiece S A).portEdge p) =
      M.piecePortForm S A (M.toyFreePortEquiv A p).1 := by
  rw [M.toyRefinement_original_piece_form hpath hC
    ((M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A p).2)]
  change (if M.SegmentIntact S (M.toyFreeEdgeEquiv A ((M.toyFreePiece A).portEdge p)).1
    then (M.toyFreePiece A).edgeForm ((M.toyFreePiece A).portEdge p) else .nonemptyEnd .fixed) = _
  rw [M.toyFreePiece_edgeForm, M.toyFreePiece_portEdge]

/-- A boundary edge of the freed macro has just the one original retained
port. This follows from side-fiber uniqueness and the original path structure. -/
theorem toyRefinement_boundary_port_unique (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p q : M.Port}
    (hp : M.portAtom p ∈ A) (hq : M.portAtom q ∈ A)
    (he : M.portEdge q = M.portEdge p)
    (hbroken : ¬ M.SegmentIntact A (M.portEdge p)) : q = p := by
  by_cases hs : M.portSide q = M.portSide p
  · exact M.port_eq_of_portEdge_of_portSide hpath he hs rfl rfl
  · exact False.elim (hbroken (M.toy_segmentIntact_of_opposite_ports hpath hC hp hq he hs))

/-- At a macro boundary, the retained original segment atom carrier is the
literal singleton containing this port's atom. -/
theorem toyRefinement_boundary_segment_inter (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p : M.Port} (hp : M.portAtom p ∈ A)
    (hbroken : ¬ M.SegmentIntact A (M.portEdge p)) :
    M.segmentAtoms (M.portEdge p) ∩ A = {M.portAtom p} := by
  ext a
  constructor
  · intro ha
    obtain ⟨q, hqa, hsame⟩ := (M.mem_segmentAtoms _ a).mp (Finset.mem_inter.mp ha).1
    have he := ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm
    have hqp := M.toyRefinement_boundary_port_unique hpath hC hp
      (hqa.symm ▸ (Finset.mem_inter.mp ha).2) he hbroken
    exact Finset.mem_singleton.mpr (hqa.symm.trans (congrArg M.portAtom hqp))
  · intro ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact Finset.mem_inter.mpr ⟨M.portAtom_mem_segmentAtoms p, hp⟩

end Boltzmann.Molecule.RawIncidence
