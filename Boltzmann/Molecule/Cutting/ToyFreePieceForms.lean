module

public import Boltzmann.Molecule.Cutting.ToyFreePieceIncidence
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# A realized toy free piece agrees with the existing Cut operation

The decisive equality is pointwise at every original retained port:
the new raw edge form equals `piecePortForm univ A`. In particular a cross
bond becomes a free end, rather than the fixed end of the complementary cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toy_segmentIntact_iff_ports (M : RawIncidence) (hC : M.IsCMolecule)
    (A : Finset M.Atom) (e : M.Edge) : M.SegmentIntact A e ↔
      ∀ p : M.Port, M.portEdge p = e → M.portAtom p ∈ A := by
  constructor
  · intro h p hp
    exact h (hp ▸ M.portAtom_mem_segmentAtoms p)
  · intro h n hn
    obtain ⟨p, hpn, hsame⟩ := (M.mem_segmentAtoms e n).mp hn
    exact hpn ▸ h p (((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm)

theorem toy_segmentIntact_of_opposite_ports (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p q : M.Port}
    (hp : M.portAtom p ∈ A) (hq : M.portAtom q ∈ A)
    (he : M.portEdge q = M.portEdge p) (hs : M.portSide q ≠ M.portSide p) :
    M.SegmentIntact A (M.portEdge p) := by
  apply (M.toy_segmentIntact_iff_ports hC A _).mpr
  intro r hr
  by_cases hrside : M.portSide r = M.portSide p
  · have hrp := M.port_eq_of_portEdge_of_portSide hpath hr hrside rfl rfl
    exact hrp ▸ hp
  · have hrs : M.portSide r = M.portSide q := by
      cases hps : M.portSide p <;> cases hqs : M.portSide q <;>
        cases hrs : M.portSide r <;> simp_all
    have hrq := M.port_eq_of_portEdge_of_portSide hpath hr hrs he rfl
    exact hrq ▸ hq

theorem toy_segmentIntact_of_seesAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p : M.Port} {n : M.Atom}
    (hp : M.portAtom p ∈ A) (hn : n ∈ A) (hsee : M.SeesAtom p n) :
    M.SegmentIntact A (M.portEdge p) := by
  rcases hsee with ⟨hs, e, hi, hc⟩ | ⟨hs, e, hi, hc⟩
  · have he := M.toy_oSerialChain_eq hC hc
    obtain ⟨q, hqn, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hi
    apply M.toy_segmentIntact_of_opposite_ports hpath hC hp (hqn ▸ hn)
      (hqe.trans he)
    simp only [hqs, hs, ne_eq, reduceCtorEq, not_false_eq_true]
  · have he := M.toy_oSerialChain_eq hC hc
    obtain ⟨q, hqn, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hi
    apply M.toy_segmentIntact_of_opposite_ports hpath hC hp (hqn ▸ hn)
      (hqe.trans he.symm)
    simp only [hqs, hs, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Exact pointwise form of the existing free cut in the no-O setting. -/
theorem toy_piecePortForm_univ (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A : Finset M.Atom} {p : M.Port} (hp : M.portAtom p ∈ A) :
    M.piecePortForm Finset.univ A p =
      if M.SegmentIntact A (M.portEdge p) then M.edgeForm (M.portEdge p)
      else .nonemptyEnd .free := by
  have hu : M.SegmentIntact Finset.univ (M.portEdge p) := Finset.subset_univ _
  by_cases hi : M.SegmentIntact A (M.portEdge p)
  · rw [ite_eq_left hi, M.piecePortForm_of_inside hu hi]
  · rw [ite_eq_right hi]
    apply M.piecePortForm_eq_free hu hi
    rintro ⟨n, hn, _, hsee⟩
    exact hi (M.toy_segmentIntact_of_seesAtom hpath hC hp hn hsee)

/-- Every realized edge incidence carries exactly the form of the existing
free-cut piece, with the same original port and edge identities. -/
theorem toyFreePiece_edgeForm_eq_piecePortForm (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (A : Finset M.Atom) (p : (M.toyFreePiece A).Port) :
    (M.toyFreePiece A).edgeForm ((M.toyFreePiece A).portEdge p) =
      M.piecePortForm Finset.univ A (M.toyFreePortEquiv A p).1 := by
  rw [M.toyFreePiece_edgeForm, M.toyFreePiece_portEdge,
    M.toy_piecePortForm_univ hpath hC
      ((M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A p).2)]

/-- The state-degree of the realized free piece equals the existing
piece-degree, pointwise at the original selected atom. -/
theorem toyFreePiece_initial_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (A : Finset M.Atom) (n : (M.toyFreePiece A).Atom) :
    (M.toyFreePiece A).degreeIn Finset.univ n =
      M.pieceDegree Finset.univ A (M.toyFreeAtomEquiv A n).1 := by
  have hf (p : (M.toyFreePiece A).Port) :
      (M.toyFreePiece A).portForm Finset.univ p =
        M.piecePortForm Finset.univ A (M.toyFreePortEquiv A p).1 := by
    rw [(M.toyFreePiece A).portForm_of_intact (Finset.subset_univ _)]
    exact M.toyFreePiece_edgeForm_eq_piecePortForm hpath hC A p
  have heq : ((M.toyFreePiece A).nonFixedPortsIn Finset.univ n).image
      (fun p => (M.toyFreePortEquiv A p).1) =
        M.nonFixedPiecePortsIn Finset.univ A (M.toyFreeAtomEquiv A n).1 := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hq' := ((M.toyFreePiece A).mem_nonFixedPortsIn Finset.univ n q).mp hq
      apply (M.mem_nonFixedPiecePortsIn _ _ _ _).mpr
      refine ⟨?_, ?_⟩
      · simpa only [M.toyFreePiece_portAtom] using
          congrArg (fun n => (M.toyFreeAtomEquiv A n).1) hq'.1
      · simpa only [hf q] using hq'.2
    · intro hp
      have hp' := (M.mem_nonFixedPiecePortsIn _ _ _ p).mp hp
      have hpA : p ∈ M.toyFreePiecePorts A :=
        (M.mem_toyFreePiecePorts A p).mpr (hp'.1 ▸ (M.toyFreeAtomEquiv A n).2)
      let q := (M.toyFreePortEquiv A).symm ⟨p, hpA⟩
      have hq : (M.toyFreePortEquiv A q).1 = p :=
        congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
      refine Finset.mem_image.mpr ⟨q, ?_, hq⟩
      apply ((M.toyFreePiece A).mem_nonFixedPortsIn _ _ _).mpr
      refine ⟨M.toyFreeAtom_injective A ?_, ?_⟩
      · simpa only [M.toyFreePiece_portAtom, hq] using hp'.1
      · simpa only [hf q, hq] using hp'.2
  unfold degreeIn pieceDegree
  rw [← heq, Finset.card_image_of_injective _ (M.toyFreePort_injective A)]

end Boltzmann.Molecule.RawIncidence
