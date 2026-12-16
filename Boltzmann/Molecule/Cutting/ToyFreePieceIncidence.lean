module

public import Boltzmann.Molecule.Cutting.ToyFreePiece

/-!
# Original incidence identities in a free toy piece

The projection laws identify each realized incidence with its original
port. Local fibers are transported by these actual port maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyFreeAtom_injective (M : RawIncidence) (A : Finset M.Atom) :
    Function.Injective (fun n => (M.toyFreeAtomEquiv A n).1) :=
  Subtype.val_injective.comp (M.toyFreeAtomEquiv A).injective

theorem toyFreePort_injective (M : RawIncidence) (A : Finset M.Atom) :
    Function.Injective (fun p => (M.toyFreePortEquiv A p).1) :=
  Subtype.val_injective.comp (M.toyFreePortEquiv A).injective

theorem toyFreeEdge_injective (M : RawIncidence) (A : Finset M.Atom) :
    Function.Injective (fun e => (M.toyFreeEdgeEquiv A e).1) :=
  Subtype.val_injective.comp (M.toyFreeEdgeEquiv A).injective

theorem toyFreeLine_injective (M : RawIncidence) (A : Finset M.Atom) :
    Function.Injective (fun l => (M.toyFreeLineEquiv A l).1) :=
  Subtype.val_injective.comp (M.toyFreeLineEquiv A).injective

theorem toyFreePiece_edgeAtAtomOnSide (M : RawIncidence) (A : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) (s : Side) (e : (M.toyFreePiece A).Edge) :
    (M.toyFreePiece A).EdgeAtAtomOnSide n s e ↔
      M.EdgeAtAtomOnSide (M.toyFreeAtomEquiv A n).1 s
        (M.toyFreeEdgeEquiv A e).1 := by
  rw [(M.toyFreePiece A).edgeAtAtomOnSide_iff, M.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨p, hpn, hps, hpe⟩
    refine ⟨(M.toyFreePortEquiv A p).1, ?_, hps, ?_⟩
    · simpa only [M.toyFreePiece_portAtom] using
        congrArg (fun n => (M.toyFreeAtomEquiv A n).1) hpn
    · simpa only [M.toyFreePiece_portEdge] using
        congrArg (fun e => (M.toyFreeEdgeEquiv A e).1) hpe
  · rintro ⟨p, hpn, hps, hpe⟩
    have hpA : p ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A p).mpr (hpn ▸ (M.toyFreeAtomEquiv A n).2)
    let q := (M.toyFreePortEquiv A).symm ⟨p, hpA⟩
    have hq : (M.toyFreePortEquiv A q).1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine ⟨q, M.toyFreeAtom_injective A ?_, ?_, M.toyFreeEdge_injective A ?_⟩
    · simpa only [M.toyFreePiece_portAtom, hq] using hpn
    · simpa only [M.toyFreePiece_portSide, hq] using hps
    · simpa only [M.toyFreePiece_portEdge, hq] using hpe

theorem toyFreePiece_serialAt (M : RawIncidence) (A : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) (e f : (M.toyFreePiece A).Edge) :
    (M.toyFreePiece A).SerialAt n e f ↔
      M.SerialAt (M.toyFreeAtomEquiv A n).1
        (M.toyFreeEdgeEquiv A e).1 (M.toyFreeEdgeEquiv A f).1 := by
  simp only [SerialAt, M.toyFreePiece_edgeAtAtomOnSide]
  have howner : (M.toyFreePiece A).lineOfEdge e = (M.toyFreePiece A).lineOfEdge f ↔
      M.lineOfEdge (M.toyFreeEdgeEquiv A e).1 =
        M.lineOfEdge (M.toyFreeEdgeEquiv A f).1 := by
    rw [← M.toyFreePiece_lineOfEdge, ← M.toyFreePiece_lineOfEdge]
    exact (M.toyFreeLine_injective A).eq_iff.symm
  rw [howner]

/-- If both oriented endpoints remain, the original toy bond is intact. -/
theorem toy_segmentIntact_of_parentVia (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {e : M.Edge} {n m : M.Atom}
    (h : M.ParentVia e n m) (hn : n ∈ A) (hm : m ∈ A) :
    M.SegmentIntact A e := by
  intro a ha
  obtain ⟨p, hpa, hsame⟩ := (M.mem_segmentAtoms e a).mp ha
  have hpe : M.portEdge p = e := ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm
  cases hps : M.portSide p with
  | bottom =>
      have hi : M.EdgeAtAtomOnSide a .bottom e :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hps, hpe⟩
      exact (hpath.eq_atom_of_edgeAtAtomOnSide hi h.2.1).symm ▸ hn
  | top =>
      have hi : M.EdgeAtAtomOnSide a .top e :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hps, hpe⟩
      exact (hpath.eq_atom_of_edgeAtAtomOnSide hi h.2.2).symm ▸ hm

theorem toyFreePiece_parentVia (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) (n m : (M.toyFreePiece A).Atom) :
    (M.toyFreePiece A).ParentVia e n m ↔
      M.ParentVia (M.toyFreeEdgeEquiv A e).1
        (M.toyFreeAtomEquiv A n).1 (M.toyFreeAtomEquiv A m).1 := by
  simp only [ParentVia, M.toyFreePiece_edgeAtAtomOnSide]
  constructor
  · rintro ⟨he, hn, hm⟩
    rw [M.toyFreePiece_edgeForm] at he
    split_ifs at he with hi
    · exact ⟨he, hn, hm⟩
  · rintro ⟨he, hn, hm⟩
    refine ⟨?_, hn, hm⟩
    rw [M.toyFreePiece_edgeForm, ite_eq_left (M.toy_segmentIntact_of_parentVia
      hpath hC ⟨he, hn, hm⟩ (M.toyFreeAtomEquiv A n).2 (M.toyFreeAtomEquiv A m).2)]
    exact he

theorem toyFreePiece_parent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (A : Finset M.Atom)
    (n m : (M.toyFreePiece A).Atom) :
    (M.toyFreePiece A).Parent n m ↔
      M.Parent (M.toyFreeAtomEquiv A n).1 (M.toyFreeAtomEquiv A m).1 := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨_, (M.toyFreePiece_parentVia hpath hC A e n m).mp he⟩
  · rintro ⟨e, he⟩
    obtain ⟨p, hpn, _, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp he.2.1
    have heA : e ∈ M.toyFreePieceEdges A :=
      (M.mem_toyFreePieceEdges A e).mpr
        ⟨p, hpn ▸ (M.toyFreeAtomEquiv A n).2, hpe⟩
    let f := (M.toyFreeEdgeEquiv A).symm ⟨e, heA⟩
    have hf : (M.toyFreeEdgeEquiv A f).1 = e :=
      congrArg Subtype.val ((M.toyFreeEdgeEquiv A).apply_symm_apply _)
    exact ⟨f, (M.toyFreePiece_parentVia hpath hC A f n m).mpr (hf.symm ▸ he)⟩

/-- An atom-side fiber has exactly its original ports, under their actual
identity projection. In particular the source valence constants are retained. -/
theorem toyFreePiece_portsAtAtomOnSide_image (M : RawIncidence) (A : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) (s : Side) :
    ((M.toyFreePiece A).portsAtAtomOnSide n s).image
      (fun p => (M.toyFreePortEquiv A p).1) =
        M.portsAtAtomOnSide (M.toyFreeAtomEquiv A n).1 s := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq' := ((M.toyFreePiece A).mem_portsAtAtomOnSide n s q).mp hq
    apply (M.mem_portsAtAtomOnSide _ s _).mpr
    exact ⟨by simpa only [M.toyFreePiece_portAtom] using
      congrArg (fun n => (M.toyFreeAtomEquiv A n).1) hq'.1, hq'.2⟩
  · intro hp
    obtain ⟨hpn, hps⟩ := (M.mem_portsAtAtomOnSide _ s p).mp hp
    have hpA : p ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A p).mpr (hpn ▸ (M.toyFreeAtomEquiv A n).2)
    let q := (M.toyFreePortEquiv A).symm ⟨p, hpA⟩
    have hq : (M.toyFreePortEquiv A q).1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine Finset.mem_image.mpr ⟨q, ?_, hq⟩
    apply ((M.toyFreePiece A).mem_portsAtAtomOnSide n s q).mpr
    refine ⟨M.toyFreeAtom_injective A ?_, ?_⟩
    · simpa only [M.toyFreePiece_portAtom, hq] using hpn
    · simpa only [M.toyFreePiece_portSide, hq] using hps

theorem toyFreePiece_portsAtAtomOnSide_card (M : RawIncidence) (A : Finset M.Atom)
    (n : (M.toyFreePiece A).Atom) (s : Side) :
    ((M.toyFreePiece A).portsAtAtomOnSide n s).card =
      (M.portsAtAtomOnSide (M.toyFreeAtomEquiv A n).1 s).card := by
  rw [← M.toyFreePiece_portsAtAtomOnSide_image A n s,
    Finset.card_image_of_injective _ (M.toyFreePort_injective A)]

theorem toyFreePiece_twoTopPorts (M : RawIncidence) (htop : M.AtomsHaveTwoTopPorts)
    (A : Finset M.Atom) : (M.toyFreePiece A).AtomsHaveTwoTopPorts := by
  intro n
  exact (M.toyFreePiece_portsAtAtomOnSide_card A n .top).trans (htop _)

theorem toyFreePiece_twoBottomPorts (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (A : Finset M.Atom) :
    (M.toyFreePiece A).AtomsHaveTwoBottomPorts := by
  intro n
  exact (M.toyFreePiece_portsAtAtomOnSide_card A n .bottom).trans (hbottom _)

theorem toyFreePiece_isFull (M : RawIncidence) (hfull : M.IsFull)
    (A : Finset M.Atom) : (M.toyFreePiece A).IsFull := by
  apply (M.toyFreePiece A).isFull_iff_no_fixedEnd.mpr
  intro e
  rw [M.toyFreePiece_edgeForm]
  split_ifs
  · exact M.isFull_iff_no_fixedEnd.mp hfull _
  · exact fun h => EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)

end Boltzmann.Molecule.RawIncidence
