module

public import Boltzmann.Molecule.Cutting.ToyFreePieceForms

/-!
# Exact edge fibers and structural hypotheses of a free toy piece

All fiber counts are consequences of the actual port projection. The
no-parallel-ov-segment condition remains an explicit source assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyFreePiece_portsOfEdge_image (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) :
    ((M.toyFreePiece A).portsOfEdge e).image (fun p => (M.toyFreePortEquiv A p).1) =
      (M.portsOfEdge (M.toyFreeEdgeEquiv A e).1).filter fun p => M.portAtom p ∈ A := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨(M.mem_portsOfEdge _ _).mpr ?_,
      (M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A q).2⟩
    simpa only [M.toyFreePiece_portEdge] using
      congrArg (fun e => (M.toyFreeEdgeEquiv A e).1)
        (((M.toyFreePiece A).mem_portsOfEdge _ _).mp hq)
  · intro hp
    obtain ⟨hpe, hpA⟩ := Finset.mem_filter.mp hp
    let q := (M.toyFreePortEquiv A).symm
      ⟨p, (M.mem_toyFreePiecePorts A p).mpr hpA⟩
    have hq : (M.toyFreePortEquiv A q).1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine Finset.mem_image.mpr ⟨q, ?_, hq⟩
    apply ((M.toyFreePiece A).mem_portsOfEdge _ _).mpr
    apply M.toyFreeEdge_injective A
    simpa only [M.toyFreePiece_portEdge, hq] using (M.mem_portsOfEdge _ _).mp hpe

theorem toyFreePiece_portsOfEdge_card (M : RawIncidence) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) :
    ((M.toyFreePiece A).portsOfEdge e).card =
      ((M.portsOfEdge (M.toyFreeEdgeEquiv A e).1).filter fun p => M.portAtom p ∈ A).card := by
  rw [← M.toyFreePiece_portsOfEdge_image A e,
    Finset.card_image_of_injective _ (M.toyFreePort_injective A)]

theorem toyFreePiece_portsOfEdgeOnSide_image (M : RawIncidence)
    (hC : M.IsCMolecule) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) (s : Side)
    (hi : M.SegmentIntact A (M.toyFreeEdgeEquiv A e).1) :
    ((M.toyFreePiece A).portsOfEdgeOnSide e s).image
      (fun p => (M.toyFreePortEquiv A p).1) =
        M.portsOfEdgeOnSide (M.toyFreeEdgeEquiv A e).1 s := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqe, hqs⟩ := ((M.toyFreePiece A).mem_portsOfEdgeOnSide _ _ _).mp hq
    apply (M.mem_portsOfEdgeOnSide _ _ _).mpr
    refine ⟨?_, hqs⟩
    simpa only [M.toyFreePiece_portEdge] using
      congrArg (fun e => (M.toyFreeEdgeEquiv A e).1) hqe
  · intro hp
    obtain ⟨hpe, hps⟩ := (M.mem_portsOfEdgeOnSide _ _ _).mp hp
    have hpA := (M.toy_segmentIntact_iff_ports hC A _).mp hi p hpe
    let q := (M.toyFreePortEquiv A).symm
      ⟨p, (M.mem_toyFreePiecePorts A p).mpr hpA⟩
    have hq : (M.toyFreePortEquiv A q).1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine Finset.mem_image.mpr ⟨q, ?_, hq⟩
    apply ((M.toyFreePiece A).mem_portsOfEdgeOnSide _ _ _).mpr
    refine ⟨M.toyFreeEdge_injective A ?_, ?_⟩
    · simpa only [M.toyFreePiece_portEdge, hq] using hpe
    · simpa only [M.toyFreePiece_portSide, hq] using hps

theorem toyFreePiece_bondOrientation (M : RawIncidence)
    (hC : M.IsCMolecule) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : (M.toyFreePiece A).BondOrientationWellFormed := by
  have hside (e : (M.toyFreePiece A).Edge) (he : (M.toyFreePiece A).edgeForm e = .bond)
      (s : Side) : ((M.toyFreePiece A).portsOfEdgeOnSide e s).card = 1 := by
    rw [M.toyFreePiece_edgeForm] at he
    split_ifs at he with hi
    rw [← Finset.card_image_of_injective _ (M.toyFreePort_injective A),
      M.toyFreePiece_portsOfEdgeOnSide_image hC A e s hi]
    cases s with
    | bottom => exact orientation.bottomPort_card _ he
    | top => exact orientation.topPort_card _ he
  exact ⟨fun e he => hside e he .bottom, fun e he => hside e he .top⟩

theorem toyFreePiece_no_emptyEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) : (M.toyFreePiece A).edgeForm e ≠ .emptyEnd := by
  intro he
  rw [M.toyFreePiece_edgeForm] at he
  split_ifs at he
  obtain ⟨p, _, hpe⟩ := (M.mem_toyFreePieceEdges A _).mp (M.toyFreeEdgeEquiv A e).2
  have hp := (M.mem_portsOfEdge _ p).mpr hpe
  rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity he] at hp
  exact Finset.notMem_empty p hp

theorem toyFreePiece_emptyEndArity (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (A : Finset M.Atom) :
    (M.toyFreePiece A).EmptyEndsHaveNoPorts := by
  intro e he
  exact False.elim (M.toyFreePiece_no_emptyEnd hpath A e he)

theorem toyFreePiece_nonemptyEndArity (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (A : Finset M.Atom) :
    (M.toyFreePiece A).NonemptyEndsHaveOnePort := by
  intro e status he
  rw [M.toyFreePiece_edgeForm] at he
  rw [M.toyFreePiece_portsOfEdge_card]
  by_cases hi : M.SegmentIntact A (M.toyFreeEdgeEquiv A e).1
  · rw [ite_eq_left hi] at he
    have hfilter : ((M.portsOfEdge (M.toyFreeEdgeEquiv A e).1).filter
        fun p => M.portAtom p ∈ A) = M.portsOfEdge (M.toyFreeEdgeEquiv A e).1 := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      exact (M.toy_segmentIntact_iff_ports hC A _).mp hi p ((M.mem_portsOfEdge _ _).mp hp)
    rw [hfilter]
    exact hpath.nonemptyEndArity _ _ he
  · apply Nat.le_antisymm
    · apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hpe, hpA⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqe, hqA⟩ := Finset.mem_filter.mp hq
      have hpe' := (M.mem_portsOfEdge _ _).mp hpe
      have hqe' := (M.mem_portsOfEdge _ _).mp hqe
      by_cases hs : M.portSide q = M.portSide p
      · exact M.port_eq_of_portEdge_of_portSide hpath hpe' rfl hqe' hs
      · exact False.elim (hi (hpe' ▸ M.toy_segmentIntact_of_opposite_ports
          hpath hC hpA hqA (hqe'.trans hpe'.symm) hs))
    · apply Finset.card_pos.mpr
      obtain ⟨p, hpA, hpe⟩ := (M.mem_toyFreePieceEdges A _).mp (M.toyFreeEdgeEquiv A e).2
      exact ⟨p, Finset.mem_filter.mpr ⟨(M.mem_portsOfEdge _ _).mpr hpe, hpA⟩⟩

theorem toyFreePiece_parentAcyclic (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (A : Finset M.Atom) :
    (M.toyFreePiece A).ParentAcyclic := by
  have hmap {n m : (M.toyFreePiece A).Atom}
      (h : Relation.TransGen (M.toyFreePiece A).Parent n m) :
      Relation.TransGen M.Parent (M.toyFreeAtomEquiv A n).1 (M.toyFreeAtomEquiv A m).1 := by
    induction h with
    | single h => exact Relation.TransGen.single ((M.toyFreePiece_parent hpath hC A _ _).mp h)
    | tail h hstep ih =>
        exact Relation.TransGen.tail ih ((M.toyFreePiece_parent hpath hC A _ _).mp hstep)
  intro n hn
  exact hacyclic (M.toyFreeAtomEquiv A n).1 (hmap hn)

theorem toyFreePiece_mem_segmentAtoms (M : RawIncidence)
    (hC : M.IsCMolecule) (A : Finset M.Atom)
    (e : (M.toyFreePiece A).Edge) (n : (M.toyFreePiece A).Atom) :
    n ∈ (M.toyFreePiece A).segmentAtoms e ↔
      (M.toyFreeAtomEquiv A n).1 ∈ M.segmentAtoms (M.toyFreeEdgeEquiv A e).1 := by
  rw [(M.toyFreePiece A).mem_segmentAtoms, M.mem_segmentAtoms]
  simp only [(M.toyFreePiece A).toy_sameMaximalOvSegment_iff
    (M.toyFreePiece_isCMolecule hC A), M.toy_sameMaximalOvSegment_iff hC]
  constructor
  · rintro ⟨p, hpn, hpe⟩
    refine ⟨(M.toyFreePortEquiv A p).1, ?_, ?_⟩
    · simpa only [M.toyFreePiece_portAtom] using
        congrArg (fun n => (M.toyFreeAtomEquiv A n).1) hpn
    · simpa only [M.toyFreePiece_portEdge] using
        congrArg (fun e => (M.toyFreeEdgeEquiv A e).1) hpe
  · rintro ⟨p, hpn, hpe⟩
    let q := (M.toyFreePortEquiv A).symm
      ⟨p, (M.mem_toyFreePiecePorts A p).mpr (hpn ▸ (M.toyFreeAtomEquiv A n).2)⟩
    have hq : (M.toyFreePortEquiv A q).1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine ⟨q, M.toyFreeAtom_injective A ?_, M.toyFreeEdge_injective A ?_⟩
    · simpa only [M.toyFreePiece_portAtom, hq] using hpn
    · simpa only [M.toyFreePiece_portEdge, hq] using hpe

theorem toyFreePiece_noTwoOvSegments (M : RawIncidence)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments) (A : Finset M.Atom) :
    (M.toyFreePiece A).NoTwoOvSegments := by
  intro n m hnm e f hne hme hnf hmf
  have h := h104 (M.toyFreeAtomEquiv A n).1 (M.toyFreeAtomEquiv A m).1
    (fun h => hnm (M.toyFreeAtom_injective A h))
    (M.toyFreeEdgeEquiv A e).1 (M.toyFreeEdgeEquiv A f).1
    ((M.toyFreePiece_mem_segmentAtoms hC A e n).mp hne)
    ((M.toyFreePiece_mem_segmentAtoms hC A e m).mp hme)
    ((M.toyFreePiece_mem_segmentAtoms hC A f n).mp hnf)
    ((M.toyFreePiece_mem_segmentAtoms hC A f m).mp hmf)
  have heq := M.toyFreeEdge_injective A ((M.toy_sameMaximalOvSegment_iff hC).mp h)
  exact ((M.toyFreePiece A).toy_sameMaximalOvSegment_iff
    (M.toyFreePiece_isCMolecule hC A)).mpr heq

end Boltzmann.Molecule.RawIncidence
