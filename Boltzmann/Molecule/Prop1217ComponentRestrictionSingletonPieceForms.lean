module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.Cutting.Elementary

/-!
# The actual erased-singleton piece in a complete-component restriction

The auxiliary cut in Definition 8.11(4) erases one actual atom and reads
the singleton piece at the other. Complete-component selection retains
every original port at that survivor and every atom on the maximal
ov-segment of a retained edge. The existing realization therefore
preserves both intact-segment tests and every actual singleton port form.

The same port decoding gives the exact degree and transports all three
fields of the original native {2} predicate. The only piece considered
here is the erased-singleton auxiliary piece. No general SeesAtom
transport, target shape, target degree, absence of empty edges or successful
cutting run is supplied. Other source components remain in the source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Classical

noncomputable section

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

private theorem port_owner_iff
    (r : ComponentRestrictionRealization source target components)
    (p : ComponentRestrictionPort source components)
    (a : ComponentRestrictionAtom source components) :
    target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a ↔
      source.incidence.portAtom p.1 = a.1 := by
  rw [r.portAtom_map]
  constructor
  · intro same
    exact congrArg Subtype.val (r.atomEquiv.injective same)
  · intro same
    exact congrArg r.atomEquiv (Subtype.ext same)

private theorem segment_atom_retained
    (_r : ComponentRestrictionRealization source target components)
    (e : ComponentRestrictionEdge source components)
    {a : source.incidence.Atom}
    (member : a ∈ source.incidence.segmentAtoms e.1) :
    a ∈ source.atomsInMoleculeComponents components := by
  obtain ⟨p, owner, same⟩ := (source.incidence.mem_segmentAtoms e.1 a).mp member
  let edge := e.ofSameMoleculeComponent (source.incidence.portEdge p)
    same.sameDeletedCluster.sameMoleculeComponent
  exact (ComponentRestrictionAtom.ofEdgeAt edge a (source.incidence.portSide p)
    ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p, owner, rfl, rfl⟩)).2

private theorem segment_atom_mem_iff
    (r : ComponentRestrictionRealization source target components)
    (e : ComponentRestrictionEdge source components)
    (a : ComponentRestrictionAtom source components) :
    r.atomEquiv a ∈ target.incidence.segmentAtoms (r.edgeEquiv e) ↔
      a.1 ∈ source.incidence.segmentAtoms e.1 := by
  constructor
  · intro member
    obtain ⟨q, owner, same⟩ :=
      (target.incidence.mem_segmentAtoms _ _).mp member
    let p := r.portEquiv.symm q
    have mappedOwner : target.incidence.portAtom (r.portEquiv p) = r.atomEquiv a := by
      simpa only [p, Equiv.apply_symm_apply] using owner
    have sourceOwner := (port_owner_iff r p a).mp mappedOwner
    have edgeRead : target.incidence.portEdge q = r.edgeEquiv p.edge := by
      simpa only [p, Equiv.apply_symm_apply] using r.portEdge_map p
    rw [edgeRead] at same
    have sourceSame : source.incidence.SameMaximalOvSegment e.1 p.edge.1 := by
      simpa only [Equiv.symm_apply_apply] using
        r.sameMaximalOvSegment_reflect same
    exact (source.incidence.mem_segmentAtoms _ _).mpr
      ⟨p.1, sourceOwner, sourceSame⟩
  · intro member
    obtain ⟨q, owner, same⟩ := (source.incidence.mem_segmentAtoms _ _).mp member
    let p := ComponentRestrictionConstruction.portAtRetainedAtom components a q owner
    refine (target.incidence.mem_segmentAtoms _ _).mpr
      ⟨r.portEquiv p, (port_owner_iff r p a).mpr owner, ?_⟩
    rw [r.portEdge_map]
    exact r.sameMaximalOvSegment_map e.2 p.edge.2 same

private theorem intact_erase_iff
    (r : ComponentRestrictionRealization source target components)
    (e : ComponentRestrictionEdge source components)
    (removed : ComponentRestrictionAtom source components) :
    target.incidence.SegmentIntact (Finset.univ.erase (r.atomEquiv removed))
        (r.edgeEquiv e) ↔
      source.incidence.SegmentIntact (Finset.univ.erase removed.1) e.1 := by
  constructor
  · intro intact a member
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro same
    have removedMember : removed.1 ∈ source.incidence.segmentAtoms e.1 :=
      same ▸ member
    have nativeMember := (segment_atom_mem_iff r e removed).mpr removedMember
    exact (Finset.mem_erase.mp (intact nativeMember)).1 rfl
  · intro intact a member
    let original := r.atomEquiv.symm a
    have originalMember : original.1 ∈ source.incidence.segmentAtoms e.1 := by
      apply (segment_atom_mem_iff r e original).mp
      simpa only [original, Equiv.apply_symm_apply] using member
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro same
    have originalSame : original = removed := by
      apply r.atomEquiv.injective
      exact (r.atomEquiv.apply_symm_apply a).trans same
    exact (Finset.mem_erase.mp (intact originalMember)).1
      (congrArg Subtype.val originalSame)

private theorem intact_singleton_iff
    (r : ComponentRestrictionRealization source target components)
    (e : ComponentRestrictionEdge source components)
    (survivor : ComponentRestrictionAtom source components) :
    target.incidence.SegmentIntact {r.atomEquiv survivor} (r.edgeEquiv e) ↔
      source.incidence.SegmentIntact {survivor.1} e.1 := by
  constructor
  · intro intact a member
    let original : ComponentRestrictionAtom source components :=
      ⟨a, segment_atom_retained r e member⟩
    have nativeMember := (segment_atom_mem_iff r e original).mpr member
    have same := Finset.mem_singleton.mp (intact nativeMember)
    exact Finset.mem_singleton.mpr
      (congrArg Subtype.val (r.atomEquiv.injective same))
  · intro intact a member
    let original := r.atomEquiv.symm a
    have originalMember : original.1 ∈ source.incidence.segmentAtoms e.1 := by
      apply (segment_atom_mem_iff r e original).mp
      simpa only [original, Equiv.apply_symm_apply] using member
    have same : original = survivor :=
      Subtype.ext (Finset.mem_singleton.mp (intact originalMember))
    exact Finset.mem_singleton.mpr
      ((r.atomEquiv.apply_symm_apply a).symm.trans (congrArg r.atomEquiv same))

/-- The real port form of the auxiliary erased-singleton piece is
unchanged under complete-component restriction. -/
theorem p1217_erase_singleton_piecePortForm
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components)
    (p : ComponentRestrictionPort source components)
    (owner : source.incidence.portAtom p.1 = survivor.1) :
    target.incidence.piecePortForm
        (Finset.univ.erase (r.atomEquiv removed))
        {r.atomEquiv survivor} (r.portEquiv p) =
      source.incidence.piecePortForm
        (Finset.univ.erase removed.1) {survivor.1} p.1 := by
  have nativeOwner := (port_owner_iff r p survivor).mpr owner
  have noNativeNext : ¬ ∃ a ∈ ({r.atomEquiv survivor} : Finset target.incidence.Atom),
      a ≠ target.incidence.portAtom (r.portEquiv p) ∧
        target.incidence.SeesAtom (r.portEquiv p) a := by
    rintro ⟨a, member, different, _⟩
    exact different ((Finset.mem_singleton.mp member).trans nativeOwner.symm)
  have noOriginalNext : ¬ ∃ a ∈ ({survivor.1} : Finset source.incidence.Atom),
      a ≠ source.incidence.portAtom p.1 ∧ source.incidence.SeesAtom p.1 a := by
    rintro ⟨a, member, different, _⟩
    exact different ((Finset.mem_singleton.mp member).trans owner.symm)
  have eraseLaw := intact_erase_iff r p.edge removed
  have singletonLaw := intact_singleton_iff r p.edge survivor
  unfold RawIncidence.piecePortForm RawIncidence.portForm
  rw [ite_eq_right noNativeNext, ite_eq_right noOriginalNext]
  simp only [r.portEdge_map, eraseLaw, singletonLaw, r.edgeForm_map,
    r.portAtom_map, r.atomKind_map, r.portSide_map]
  rfl

/-- The actual non-fixed port sets of the erased-singleton pieces have
the same cardinality, so their native degrees are equal. -/
theorem p1217_erase_singleton_pieceDegree
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components) :
    target.incidence.pieceDegree
        (Finset.univ.erase (r.atomEquiv removed))
        {r.atomEquiv survivor} (r.atomEquiv survivor) =
      source.incidence.pieceDegree
        (Finset.univ.erase removed.1) {survivor.1} survivor.1 := by
  unfold RawIncidence.pieceDegree
  apply Finset.card_bij (fun q _ => (r.portEquiv.symm q).1)
  · intro q member
    obtain ⟨nativeOwner, nativeNonFixed⟩ :=
      (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := r.portEquiv.symm q
    have mappedOwner : target.incidence.portAtom (r.portEquiv p) = r.atomEquiv survivor := by
      simpa only [p, Equiv.apply_symm_apply] using nativeOwner
    have owner := (port_owner_iff r p survivor).mp mappedOwner
    refine (source.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mpr ⟨owner, ?_⟩
    intro fixed
    have mappedFixed := (p1217_erase_singleton_piecePortForm r removed survivor p owner).trans fixed
    apply nativeNonFixed
    simpa only [p, Equiv.apply_symm_apply] using mappedFixed
  · intro first _ second _ same
    exact r.portEquiv.symm.injective (Subtype.ext same)
  · intro q member
    obtain ⟨owner, nonFixed⟩ :=
      (source.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mp member
    let p := ComponentRestrictionConstruction.portAtRetainedAtom components survivor q owner
    refine ⟨r.portEquiv p, ?_, ?_⟩
    · refine (target.incidence.mem_nonFixedPiecePortsIn _ _ _ _).mpr
        ⟨(port_owner_iff r p survivor).mpr owner, ?_⟩
      intro fixed
      exact nonFixed
        ((p1217_erase_singleton_piecePortForm r removed survivor p owner).symm.trans fixed)
    · exact congrArg Subtype.val (r.portEquiv.symm_apply_apply p)

private theorem fixed_piece_port_mem_iff
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components)
    (p : ComponentRestrictionPort source components) :
    r.portEquiv p ∈ target.incidence.fixedPiecePortsAt
        (Finset.univ.erase (r.atomEquiv removed))
        {r.atomEquiv survivor} (r.atomEquiv survivor) ↔
      p.1 ∈ source.incidence.fixedPiecePortsAt
        (Finset.univ.erase removed.1) {survivor.1} survivor.1 := by
  constructor
  · intro member
    obtain ⟨nativeOwner, nativeFixed⟩ :=
      (target.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
    have owner := (port_owner_iff r p survivor).mp nativeOwner
    exact (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
      ⟨owner, (p1217_erase_singleton_piecePortForm r removed survivor p owner).symm.trans nativeFixed⟩
  · intro member
    obtain ⟨owner, fixed⟩ := (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
    exact (target.incidence.mem_fixedPiecePortsAt _ _ _ _).mpr
      ⟨(port_owner_iff r p survivor).mpr owner,
        (p1217_erase_singleton_piecePortForm r removed survivor p owner).trans fixed⟩

private theorem serial_ports_iff
    (r : ComponentRestrictionRealization source target components)
    (p q : ComponentRestrictionPort source components) :
    target.incidence.SerialPortsAt (r.portEquiv p) (r.portEquiv q) ↔
      source.incidence.SerialPortsAt p.1 q.1 := by
  unfold RawIncidence.SerialPortsAt
  rw [r.portAtom_map, r.portAtom_map, r.portSide_map, r.portSide_map,
    r.portEdge_map, r.portEdge_map, r.lineOfEdge_map, r.lineOfEdge_map]
  constructor
  · rintro ⟨owner, side, line⟩
    exact ⟨congrArg Subtype.val (r.atomEquiv.injective owner), side,
      congrArg Subtype.val (r.lineEquiv.injective line)⟩
  · rintro ⟨owner, side, line⟩
    exact ⟨congrArg r.atomEquiv (Subtype.ext owner), side,
      congrArg r.lineEquiv (Subtype.ext line)⟩

/-- All native {2} conditions of the actual auxiliary erased-singleton
piece transport to the same complete-component restriction. -/
theorem p1217_erase_singleton_pieceIsTwoAt
    (r : ComponentRestrictionRealization source target components)
    (removed survivor : ComponentRestrictionAtom source components)
    (shape : source.incidence.PieceIsTwoAt
      (Finset.univ.erase removed.1) {survivor.1} survivor.1) :
    target.incidence.PieceIsTwoAt
      (Finset.univ.erase (r.atomEquiv removed))
      {r.atomEquiv survivor} (r.atomEquiv survivor) := by
  refine ⟨(p1217_erase_singleton_pieceDegree r removed survivor).trans shape.1, ?_, ?_⟩
  · intro kind
    have sourceKind := (r.atomKind_map survivor).symm.trans kind
    rcases shape.2.1 sourceKind with allTop | allBottom
    · left
      intro q member
      have mappedMember : r.portEquiv (r.portEquiv.symm q) ∈
          target.incidence.fixedPiecePortsAt
            (Finset.univ.erase (r.atomEquiv removed))
            {r.atomEquiv survivor} (r.atomEquiv survivor) := by
        simpa only [Equiv.apply_symm_apply] using member
      have sourceMember := (fixed_piece_port_mem_iff r removed survivor
        (r.portEquiv.symm q)).mp mappedMember
      have sideRead : target.incidence.portSide q =
          source.incidence.portSide (r.portEquiv.symm q).1 := by
        simpa only [Equiv.apply_symm_apply] using r.portSide_map (r.portEquiv.symm q)
      exact sideRead.trans (allTop _ sourceMember)
    · right
      intro q member
      have mappedMember : r.portEquiv (r.portEquiv.symm q) ∈
          target.incidence.fixedPiecePortsAt
            (Finset.univ.erase (r.atomEquiv removed))
            {r.atomEquiv survivor} (r.atomEquiv survivor) := by
        simpa only [Equiv.apply_symm_apply] using member
      have sourceMember := (fixed_piece_port_mem_iff r removed survivor
        (r.portEquiv.symm q)).mp mappedMember
      have sideRead : target.incidence.portSide q =
          source.incidence.portSide (r.portEquiv.symm q).1 := by
        simpa only [Equiv.apply_symm_apply] using r.portSide_map (r.portEquiv.symm q)
      exact sideRead.trans (allBottom _ sourceMember)
  · intro kind q member q' member' different serial
    have sourceKind := (r.atomKind_map survivor).symm.trans kind
    have mappedMember : r.portEquiv (r.portEquiv.symm q) ∈
        target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (r.atomEquiv removed))
          {r.atomEquiv survivor} (r.atomEquiv survivor) := by
      simpa only [Equiv.apply_symm_apply] using member
    have mappedMember' : r.portEquiv (r.portEquiv.symm q') ∈
        target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (r.atomEquiv removed))
          {r.atomEquiv survivor} (r.atomEquiv survivor) := by
      simpa only [Equiv.apply_symm_apply] using member'
    have sourceMember := (fixed_piece_port_mem_iff r removed survivor
      (r.portEquiv.symm q)).mp mappedMember
    have sourceMember' := (fixed_piece_port_mem_iff r removed survivor
      (r.portEquiv.symm q')).mp mappedMember'
    have sourceDifferent : (r.portEquiv.symm q).1 ≠ (r.portEquiv.symm q').1 := by
      intro same
      exact different (r.portEquiv.symm.injective (Subtype.ext same))
    have sourceSerial := (serial_ports_iff r (r.portEquiv.symm q)
      (r.portEquiv.symm q')).mp (by
        simpa only [Equiv.apply_symm_apply] using serial)
    exact shape.2.2 sourceKind _ sourceMember _ sourceMember' sourceDifferent sourceSerial

end

end Boltzmann.Molecule.ComponentRestrictionRealization
