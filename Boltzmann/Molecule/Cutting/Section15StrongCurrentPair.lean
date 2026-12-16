module

public import Boltzmann.Molecule.Cutting.Section15StrongFirstCutDecode
public import Boltzmann.Molecule.Cutting.ToyRefinementThirtyThreeKinds
public import Boltzmann.Molecule.Cutting.ToyCutRelineShapes

/-!
# A later A-pair supplies an eligible original strong-pair test

Source: Definition 12.4 and Proposition 15.1. The two genuine fixed ports
of a current thirty-three-A piece are decoded into the actual FIRST free
output of that same original pair. They are free there, and fixing exactly
those two actual ends recovers the current A shape through explicit atom,
port and edge maps. The original phase readers commute pointwise. Thus
eligibility is proved from the current shape, not a user-supplied premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

private theorem current_pair_eligible_of_map (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    {S : Finset data.incidence.Atom} {a b : data.incidence.Atom}
    (inside : ({a, b} : Finset data.incidence.Atom) ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeA S {a, b})
    (first : (data.incidence.toyFreePiece {a, b}).ToyCutIncidenceMap
      (data.toyCutOutput wf {a, b} true).incidence)
    (atomDecode : ∀ p : (data.incidence.toyFreePiece {a, b}).Port,
      (data.toyCutOutputAtoms wf {a, b} true
        ((data.toyCutOutput wf {a, b} true).incidence.portAtom (first.ports p))).val =
          data.incidence.portAtom (data.incidence.toyFreePortEquiv {a, b} p).val)
    (reader : ∀ (d : ℕ) (p : (data.incidence.toyFreePiece {a, b}).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (data.toyCutOutputReader wf {a, b} true d z).1
        ((data.toyCutOutput wf {a, b} true).incidence.portEdge (first.ports p)) =
          z.1 (data.incidence.portEdge (data.incidence.toyFreePortEquiv {a, b} p).val)) :
    ∃ p q : data.incidence.Port,
      p ∈ data.incidence.fixedPiecePortsAt S {a, b} a ∧
      q ∈ data.incidence.fixedPiecePortsAt S {a, b} b ∧
      ∃ ends : data.Section15StrongPairEnds wf a b,
        ∀ (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d data.incidence),
          (data.toyCutOutputReader wf {a, b} true d z).1
            ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.1) =
              z.1 (data.incidence.portEdge p) ∧
          (data.toyCutOutputReader wf {a, b} true d z).1
            ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.2) =
              z.1 (data.incidence.portEdge q) := by
  let M := data.incidence
  let A : Finset M.Atom := {a, b}
  let F := M.toyFreePiece A
  let R := M.toyRefinementPiece S A
  let N := (data.toyCutOutput wf A true).incidence
  obtain ⟨p, q, pMember, qMember, fixed⟩ := M.section15_pair_fixed_original_edges
    wf.linePathWellFormed allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts shape.1
  obtain ⟨atA, pFixed⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp pMember
  obtain ⟨atB, qFixed⟩ := (M.mem_fixedPiecePortsAt _ _ _ _).mp qMember
  have pInside : M.portAtom p ∈ A := by simp [A, atA]
  have qInside : M.portAtom q ∈ A := by simp [A, atB]
  let P : F.Port := (M.toyFreePortEquiv A).symm ⟨p, (M.mem_toyFreePiecePorts A p).mpr pInside⟩
  let Q : F.Port := (M.toyFreePortEquiv A).symm ⟨q, (M.mem_toyFreePiecePorts A q).mpr qInside⟩
  have pDecode : (M.toyFreePortEquiv A P).val = p := by simp only [P, Equiv.apply_symm_apply]
  have qDecode : (M.toyFreePortEquiv A Q).val = q := by simp only [Q, Equiv.apply_symm_apply]
  have edgeEqual (r t : F.Port) : F.portEdge r = F.portEdge t ↔
      M.portEdge (M.toyFreePortEquiv A r).val = M.portEdge (M.toyFreePortEquiv A t).val := by
    constructor
    · intro equal
      simpa only [F, M.toyFreePiece_portEdge] using
        congrArg (fun edge => (M.toyFreeEdgeEquiv A edge).val) equal
    · intro equal
      apply M.toyFreeEdge_injective A
      simpa only [F, M.toyFreePiece_portEdge] using equal
  have fixedEdges : M.section15RefinementFixedEdges S A = {F.portEdge P, F.portEdge Q} := by
    apply M.section15RefinementFixedEdges_eq_pair S A P Q
    intro r
    rw [M.toyRefinementPiece_initial_form wf.linePathWellFormed allC S A r,
      edgeEqual r P, edgeEqual r Q, pDecode, qDecode]
    exact fixed _ ((M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A r).property)
  have mappedEnds : (M.section15RefinementFixedEdges S A).map first.edges =
      {N.portEdge (first.ports P), N.portEdge (first.ports Q)} := by
    rw [fixedEdges]
    simp only [Finset.map_insert, Finset.map_singleton]
    exact congrArg₂ (fun x y => ({x, y} : Finset N.Edge)) (first.portEdge P).symm (first.portEdge Q).symm
  let converted := N.section15FixFreeEnds {N.portEdge (first.ports P), N.portEdge (first.ports Q)}
  have currentMap : R.ToyCutIncidenceMap converted := by
    simpa only [mappedEnds] using (M.section15RefinementFixedMap full S A inside).trans
      (first.section15FixFreeEnds (M.section15RefinementFixedEdges S A))
  have rC : R.IsCMolecule := M.toyRefinementPiece_isCMolecule allC S A
  have initialShape := M.toyRefinementPiece_nested_thirtyThreeA wf.linePathWellFormed allC
    (S := S) (A := A) (B := ∅) (C := A) inside (Finset.empty_subset A) (by simp)
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at initialShape
  have wholeShape := toyReline_pieceIsThirtyThreeA currentMap.atoms currentMap.ports
    currentMap.edges rC (currentMap.isCMolecule rC) currentMap.portAtom currentMap.portSide
    currentMap.portEdge currentMap.edgeForm Finset.univ Finset.univ
  simp only [Finset.map_univ_equiv] at wholeShape
  have convertedShape : converted.PieceIsThirtyThreeA Finset.univ Finset.univ :=
    wholeShape.mpr (initialShape.mpr shape)
  have pFree : N.edgeForm (N.portEdge (first.ports P)) = .nonemptyEnd .free := by
    rw [first.portEdge, first.edgeForm, M.toyFreePiece_edgeForm_eq_piecePortForm
      wf.linePathWellFormed allC A P, pDecode]
    exact M.section15_current_fixed_initial_free wf.linePathWellFormed allC full inside pInside pFixed
  have qFree : N.edgeForm (N.portEdge (first.ports Q)) = .nonemptyEnd .free := by
    rw [first.portEdge, first.edgeForm, M.toyFreePiece_edgeForm_eq_piecePortForm
      wf.linePathWellFormed allC A Q, qDecode]
    exact M.section15_current_fixed_initial_free wf.linePathWellFormed allC full inside qInside qFixed
  refine ⟨p, q, pMember, qMember, ⟨(first.ports P, first.ports Q), ?_⟩, ?_⟩
  · exact ⟨(atomDecode P).trans
        ((congrArg M.portAtom pDecode).trans atA),
      (atomDecode Q).trans
        ((congrArg M.portAtom qDecode).trans atB), pFree, qFree, convertedShape⟩
  · intro d z
    exact ⟨(reader d P z).trans (congrArg (fun port => z.1 (M.portEdge port)) pDecode),
      (reader d Q z).trans (congrArg (fun port => z.1 (M.portEdge port)) qDecode)⟩

/-- The same two current fixed ends are eligible original first-cut ends,
with their complete original-coordinate phase identities retained. The
internal structural argument takes an abstract map only to avoid expanding
the large native cut casts; this theorem supplies the actual map and its
proved literal atom/phase identities. -/
theorem section15Strong_current_pair_eligible (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    {S : Finset data.incidence.Atom} {a b : data.incidence.Atom}
    (inside : ({a, b} : Finset data.incidence.Atom) ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeA S {a, b}) :
    ∃ p q : data.incidence.Port,
      p ∈ data.incidence.fixedPiecePortsAt S {a, b} a ∧
      q ∈ data.incidence.fixedPiecePortsAt S {a, b} b ∧
      ∃ ends : data.Section15StrongPairEnds wf a b,
        ∀ (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d data.incidence),
          (data.toyCutOutputReader wf {a, b} true d z).1
            ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.1) =
              z.1 (data.incidence.portEdge p) ∧
          (data.toyCutOutputReader wf {a, b} true d z).1
            ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.2) =
              z.1 (data.incidence.portEdge q) :=
  current_pair_eligible_of_map data wf allC full inside shape
    (data.toyCutInitialFreeMap wf allC {a, b})
    (data.section15StrongFirstCut_atom_decode wf allC {a, b})
    (fun d p z => (data.toyCutInitialFreeMap_reader_port wf allC {a, b} d p z).1)

end
end Boltzmann.Molecule.MoleculeData
