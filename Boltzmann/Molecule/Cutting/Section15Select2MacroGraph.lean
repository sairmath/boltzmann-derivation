module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroDegree
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Section 15: original bond identities in the current free macro

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184,
using Proposition 15.8, page 183. A current free macro on `A ⊆ S` contains
exactly the original bonds with both endpoints in `A`. Already broken
boundary edges retain their fixed forms and are not counted as bonds.
The graph isomorphism below retains every literal bond identity and both
original endpoints, including parallel bonds. No raw-prototype path
certificate or supplied graph correspondence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- A bond in the updated current-state prototype was already a bond in
the original free-piece prototype. -/
theorem section15RefinementPiece_bond_imp_free (S A : Finset M.Atom)
    (e : (M.toyRefinementPiece S A).Edge)
    (bond : (M.toyRefinementPiece S A).edgeForm e = .bond) :
    (M.toyFreePiece A).edgeForm e = .bond := by
  change (if M.SegmentIntact S (M.toyFreeEdgeEquiv A e).val then _ else _) = _ at bond
  split_ifs at bond with intact
  exact bond

/-- The two side-fibers of every actual retained bond remain singleton
fibers; no full path certificate for the raw prototype is required. -/
theorem section15RefinementPiece_bondOrientation
    (allC : M.IsCMolecule) (orientation : M.BondOrientationWellFormed)
    (S A : Finset M.Atom) : (M.toyRefinementPiece S A).BondOrientationWellFormed := by
  have free := M.toyFreePiece_bondOrientation allC orientation A
  exact ⟨fun e bond => free.bottomPort_card e
      (M.section15RefinementPiece_bond_imp_free S A e bond),
    fun e bond => free.topPort_card e
      (M.section15RefinementPiece_bond_imp_free S A e bond)⟩

/-- Both directions retain the same decoded original edge and atoms. -/
theorem section15RefinementPiece_parentVia
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {S A : Finset M.Atom} (subset : A ⊆ S)
    (e : (M.toyRefinementPiece S A).Edge)
    (n m : (M.toyRefinementPiece S A).Atom) :
    (M.toyRefinementPiece S A).ParentVia e n m ↔
      M.ParentVia (M.toyFreeEdgeEquiv A e).val
        (M.toyFreeAtomEquiv A n).val (M.toyFreeAtomEquiv A m).val := by
  constructor
  · intro via
    exact (M.toyFreePiece_parentVia path allC A e n m).mp
      ⟨M.section15RefinementPiece_bond_imp_free S A e via.1, via.2⟩
  · intro via
    have free := (M.toyFreePiece_parentVia path allC A e n m).mpr via
    refine ⟨?_, free.2⟩
    have intactA := M.toy_segmentIntact_of_parentVia path allC via
      (M.toyFreeAtomEquiv A n).property (M.toyFreeAtomEquiv A m).property
    change (if M.SegmentIntact S (M.toyFreeEdgeEquiv A e).val then _ else _) = _
    rw [ite_eq_left (intactA.mono subset)]
    exact free.1

private def section15RefinementDecodedBond
    (S A : Finset M.Atom) (e : (M.toyRefinementPiece S A).BondEdge) : M.BondEdge :=
  ⟨(M.toyFreeEdgeEquiv A e.val).val, by
    have bond := M.section15RefinementPiece_bond_imp_free S A e.val e.property
    rw [M.toyFreePiece_edgeForm] at bond
    split_ifs at bond with intact
    exact bond⟩

private theorem section15RefinementDecodedBond_mem
    (allC : M.IsCMolecule) (orientation : M.BondOrientationWellFormed)
    (S A : Finset M.Atom) (e : (M.toyRefinementPiece S A).BondEdge) :
    M.section15RefinementDecodedBond S A e ∈ M.bondsWithin orientation A := by
  have intact : M.SegmentIntact A (M.toyFreeEdgeEquiv A e.val).val := by
    have bond := M.section15RefinementPiece_bond_imp_free S A e.val e.property
    rw [M.toyFreePiece_edgeForm] at bond
    split_ifs at bond with intact
    exact intact
  apply (M.mem_bondsWithin orientation A _).mpr
  have both (side : Side) :
      M.portAtom (orientation.portOnSide (M.section15RefinementDecodedBond S A e) side) ∈ A :=
    (M.toy_segmentIntact_iff_ports allC A _).mp intact _
      (orientation.portEdge_portOnSide _ side)
  exact ⟨both .bottom, both .top⟩

/-- The current free prototype's bonds correspond bijectively to the
original induced bonds, by their literal original edge decoder. -/
def section15RefinementBondEquiv
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed)
    {S A : Finset M.Atom} (subset : A ⊆ S) :
    (M.toyRefinementPiece S A).BondEdge ≃ M.BondIn orientation A where
  toFun e := ⟨M.section15RefinementDecodedBond S A e,
    M.section15RefinementDecodedBond_mem allC orientation S A e⟩
  invFun e := by
    have endpoints := (M.mem_bondsWithin orientation A e.val).mp e.property
    have retained : e.val.val ∈ M.toyFreePieceEdges A :=
      (M.mem_toyFreePieceEdges A _).mpr
        ⟨orientation.portOnSide e.val .bottom, endpoints.1,
          orientation.portEdge_portOnSide e.val .bottom⟩
    let f := (M.toyFreeEdgeEquiv A).symm ⟨e.val.val, retained⟩
    have decode : (M.toyFreeEdgeEquiv A f).val = e.val.val :=
      congrArg Subtype.val ((M.toyFreeEdgeEquiv A).apply_symm_apply _)
    refine ⟨f, ?_⟩
    have intactA := M.toy_segmentIntact_of_parentVia path allC
      (orientation.parentVia_endpoints e.val) endpoints.1 endpoints.2
    change (if M.SegmentIntact S (M.toyFreeEdgeEquiv A f).val then _ else _) = _
    rw [decode, ite_eq_left (intactA.mono subset), M.toyFreePiece_edgeForm, decode,
      ite_eq_left intactA]
    exact e.val.property
  left_inv e := by
    apply Subtype.ext
    exact (M.toyFreeEdgeEquiv A).symm_apply_apply e.val
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [section15RefinementDecodedBond]
    exact congrArg Subtype.val ((M.toyFreeEdgeEquiv A).apply_symm_apply _)

/-- The bond equivalence does not replace bonds by endpoint pairs. -/
theorem section15RefinementBondEquiv_val
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed)
    {S A : Finset M.Atom} (subset : A ⊆ S)
    (e : (M.toyRefinementPiece S A).BondEdge) :
    (M.section15RefinementBondEquiv path allC orientation subset e).val.val =
      (M.toyFreeEdgeEquiv A e.val).val := rfl

/-- The current prototype and the original induced multigraph are exactly
isomorphic, retaining both endpoint atoms and every bond identity. -/
def section15RefinementBondGraphIso
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed)
    {S A : Finset M.Atom} (subset : A ⊆ S) :
    FiniteUndirectedMultigraphIso
      ((M.toyRefinementPiece S A).atomBondMultigraph
        (M.section15RefinementPiece_bondOrientation allC orientation S A))
      (M.inducedBondMultigraph orientation A) where
  vertexEquiv := M.toyFreeAtomEquiv A
  edgeEquiv := M.section15RefinementBondEquiv path allC orientation subset
  endpoints_map e := by
    let prototypeOrientation := M.section15RefinementPiece_bondOrientation allC orientation S A
    have decoded := (M.section15RefinementPiece_parentVia path allC subset e.val
      (prototypeOrientation.parentAtom e) (prototypeOrientation.childAtom e)).mp
      (prototypeOrientation.parentVia_endpoints e)
    have original := orientation.parentVia_endpoints
      (M.section15RefinementBondEquiv path allC orientation subset e).val
    have parent := path.eq_atom_of_edgeAtAtomOnSide original.2.1 decoded.2.1
    have child := path.eq_atom_of_edgeAtAtomOnSide original.2.2 decoded.2.2
    change Sym2.mk _ _ = Sym2.mk _ _
    exact congrArg₂ Sym2.mk (Subtype.ext parent) (Subtype.ext child)

end

end Boltzmann.Molecule.RawIncidence
