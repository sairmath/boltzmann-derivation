module

public import Boltzmann.Molecule.Cutting.ToyCutIncidenceMap

/-! # The initial original-state correspondence

The initial fixed-state prototype enumerates every original atom and port
and every incident edge. Its map back to the actual input is given by those
original identities. Extra original empty edges remain in the actual input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The initial current-state prototype maps to the actual input by its
own original finite-subset enumerations. -/
def toyCutInitialStateMap (M : RawIncidence) :
    (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap M := by
  let atoms : (M.toyFreePiece Finset.univ).Atom ≃ M.Atom :=
    { toFun := fun a => (M.toyFreeAtomEquiv Finset.univ a).1
      invFun := fun a => (M.toyFreeAtomEquiv Finset.univ).symm ⟨a, Finset.mem_univ _⟩
      left_inv := fun a => (M.toyFreeAtomEquiv Finset.univ).symm_apply_apply a
      right_inv := fun a => congrArg Subtype.val
        ((M.toyFreeAtomEquiv Finset.univ).apply_symm_apply ⟨a, Finset.mem_univ _⟩) }
  let ports : (M.toyFreePiece Finset.univ).Port ≃ M.Port :=
    { toFun := fun p => (M.toyFreePortEquiv Finset.univ p).1
      invFun := fun p => (M.toyFreePortEquiv Finset.univ).symm
        ⟨p, (M.mem_toyFreePiecePorts Finset.univ p).mpr (Finset.mem_univ _)⟩
      left_inv := fun p => (M.toyFreePortEquiv Finset.univ).symm_apply_apply p
      right_inv := fun p => congrArg Subtype.val
        ((M.toyFreePortEquiv Finset.univ).apply_symm_apply _) }
  refine
    { atoms := atoms
      ports := ports
      edges := ⟨fun e => (M.toyFreeEdgeEquiv Finset.univ e).1,
        M.toyFreeEdge_injective Finset.univ⟩
      atomKind := fun _ => rfl
      portAtom := fun p => (M.toyFreePiece_portAtom Finset.univ p).symm
      portSide := fun _ => rfl
      portEdge := fun p => (M.toyFreePiece_portEdge Finset.univ p).symm
      edgeForm := ?_ }
  intro e
  change M.edgeForm (M.toyFreeEdgeEquiv Finset.univ e).1 =
    if M.SegmentIntact Finset.univ (M.toyFreeEdgeEquiv Finset.univ e).1 then
      (if M.SegmentIntact Finset.univ (M.toyFreeEdgeEquiv Finset.univ e).1 then
        M.edgeForm (M.toyFreeEdgeEquiv Finset.univ e).1 else .nonemptyEnd .free)
    else .nonemptyEnd .fixed
  simp only [M.segmentIntact_univ, ↓reduceIte]

/-- The initial atom correspondence reads the original subset identity. -/
theorem toyCutInitialStateMap_atom (M : RawIncidence)
    (a : (M.toyRefinementPiece Finset.univ Finset.univ).Atom) :
    M.toyCutInitialStateMap.atoms a = (M.toyFreeAtomEquiv Finset.univ a).1 := rfl

/-- The initial port correspondence reads the original subset identity. -/
theorem toyCutInitialStateMap_port (M : RawIncidence)
    (p : (M.toyRefinementPiece Finset.univ Finset.univ).Port) :
    M.toyCutInitialStateMap.ports p = (M.toyFreePortEquiv Finset.univ p).1 := rfl

end
end Boltzmann.Molecule.RawIncidence
