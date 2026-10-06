module

public import Boltzmann.Molecule.Cutting.ToyCutStateTransition
public import Boltzmann.Molecule.Cutting.ToyCutOutputFreeCarriers

/-!
# The actual emitted free molecule retains the current-state correspondence

The maps use the same original residual-carrier inverses as the fixed
transition. Their forms now distinguish newly freed boundaries from
already fixed boundaries. Original path incidence proves that an outer
broken segment has just its one retained port, so it cannot become free
again when the selected piece contains that port. No path certificate of
the raw current-state prototype is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem freeCollapse_form (M : RawIncidence) (S A : Finset M.Atom)
    (hAS : A ⊆ S) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (e : (M.toyRefinementPiece S A).Edge) :
    ((M.toyRefinementPiece S S).toyFreePiece (M.toyRefinementAtoms S A)).edgeForm
      ((M.toyRefinementResidualEdgeEquiv S A hAS).symm e) =
        (M.toyRefinementPiece S A).edgeForm e := by
  let R := M.toyRefinementPiece S S
  let T := M.toyRefinementAtoms S A
  let b := (M.toyRefinementResidualEdgeEquiv S A hAS).symm e
  let f := (R.toyFreeEdgeEquiv T b).1
  let g := (M.toyFreeEdgeEquiv S f).1
  have hg : g = (M.toyFreeEdgeEquiv A e).1 := by
    have h := M.toyRefinementResidual_edge_decode S A b
    rw [← M.toyRefinementResidualEdgeEquiv_apply S A hAS, Equiv.apply_symm_apply] at h
    exact h.symm
  have hi : R.SegmentIntact T f ↔ M.segmentAtoms g ∩ S ⊆ A :=
    M.toyRefinementPiece_intact_iff hC S S A f
  rw [R.toyFreePiece_edgeForm]
  change (if R.SegmentIntact T f then R.edgeForm f else .nonemptyEnd .free) =
    (if M.SegmentIntact S (M.toyFreeEdgeEquiv A e).1
    then (M.toyFreePiece A).edgeForm e else .nonemptyEnd .fixed)
  rw [M.toyFreePiece_edgeForm, ← hg]
  by_cases hS : M.SegmentIntact S g
  · have hrel : R.SegmentIntact T f ↔ M.SegmentIntact A g := by
      rw [hi, Finset.inter_eq_left.mpr hS]
      rfl
    have hf : R.edgeForm f = M.edgeForm g := by
      change (if M.SegmentIntact S g then (M.toyFreePiece S).edgeForm f
        else .nonemptyEnd .fixed) = _
      rw [ite_eq_left hS, M.toyFreePiece_edgeForm]
      exact ite_eq_left hS
    by_cases hT : R.SegmentIntact T f
    · rw [ite_eq_left hT, ite_eq_left hS, ite_eq_left (hrel.mp hT)]
      exact hf
    · rw [ite_eq_right hT, ite_eq_left hS, ite_eq_right (mt hrel.mpr hT)]
  · obtain ⟨p, hp, he⟩ := (M.mem_toyFreePieceEdges A _).mp (M.toyFreeEdgeEquiv A e).2
    have hpe : M.portEdge p = g := he.trans hg.symm
    have hboundary : M.segmentAtoms g ∩ S = {M.portAtom p} := by
      rw [← hpe]
      exact M.toyRefinement_boundary_segment_inter hpath hC (hAS hp) (hpe ▸ hS)
    have hT : R.SegmentIntact T f := hi.mpr (by
      rw [hboundary]
      exact Finset.singleton_subset_iff.mpr hp)
    rw [ite_eq_left hT, ite_eq_right hS]
    change (if M.SegmentIntact S g then (M.toyFreePiece S).edgeForm f
      else .nonemptyEnd .fixed) = _
    exact ite_eq_right hS

private def freeCollapse (M : RawIncidence) (S A : Finset M.Atom) (hAS : A ⊆ S)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) :
    (M.toyRefinementPiece S A).ToyCutIncidenceMap
      ((M.toyRefinementPiece S S).toyFreePiece (M.toyRefinementAtoms S A)) := by
  have hp := M.toyRefinementResidual_symm_preserves S A hAS hC
  exact
    { atoms := (M.toyRefinementResidualAtomEquiv S A hAS).symm
      ports := (M.toyRefinementResidualPortEquiv S A hAS).symm
      edges := (M.toyRefinementResidualEdgeEquiv S A hAS).symm.toEmbedding
      atomKind := hp.1
      portAtom := hp.2.1
      portSide := hp.2.2.1
      portEdge := hp.2.2.2.1
      edgeForm := freeCollapse_form M S A hAS hpath hC }

private def freeFunctor {R N : RawIncidence} (map : R.ToyCutIncidenceMap N)
    (hC : R.IsCMolecule) (A : Finset R.Atom) :
    (R.toyFreePiece A).ToyCutIncidenceMap (N.toyFreePiece (A.map map.atoms.toEmbedding)) := by
  have hp := toyRelineRefinement_preserves map.atoms map.ports map.edges map.portAtom
    map.portEdge Finset.univ A hC (map.isCMolecule hC) map.portSide map.edgeForm
  refine
    { atoms := toyRelineRefinementAtomEquiv map.atoms Finset.univ A
      ports := toyRelineRefinementPortEquiv map.atoms map.ports map.portAtom Finset.univ A
      edges := toyRelineRefinementEdgeEmbedding map.atoms map.ports map.edges
        map.portAtom map.portEdge Finset.univ A
      atomKind := hp.1
      portAtom := hp.2.1
      portSide := hp.2.2.1
      portEdge := hp.2.2.2.1
      edgeForm := ?_ }
  intro e
  have h := hp.2.2.2.2 e
  change (if N.SegmentIntact (Finset.univ.map map.atoms.toEmbedding) _
    then (N.toyFreePiece _).edgeForm _ else .nonemptyEnd .fixed) =
    (if R.SegmentIntact Finset.univ _
    then (R.toyFreePiece A).edgeForm e else .nonemptyEnd .fixed) at h
  rw [Finset.map_univ_equiv, ite_eq_left (N.segmentIntact_univ _),
    ite_eq_left (R.segmentIntact_univ _)] at h
  exact h

private theorem freeFunctor_atom {R N : RawIncidence} (map : R.ToyCutIncidenceMap N)
    (hC : R.IsCMolecule) (A : Finset R.Atom) (a : (R.toyFreePiece A).Atom) :
    (N.toyFreeAtomEquiv (A.map map.atoms.toEmbedding)
      ((freeFunctor map hC A).atoms a)).1 = map.atoms (R.toyFreeAtomEquiv A a).1 :=
  toyRelineRefinement_atom_decode map.atoms Finset.univ A a

private def actualFreeMap (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    (data.incidence.toyFreePiece A).ToyCutIncidenceMap (data.toyCutOutput hdata A true).incidence :=
  { atoms := data.incidence.toyCutOutputFreeAtomEquiv A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    ports := data.incidence.toyCutOutputFreePortEquiv A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    edges := data.incidence.toyCutOutputFreeEdgeEmbedding A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    atomKind := fun a => (data.incidence.toyCutOutputFree_isCMolecule A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) hC _).trans
        (data.incidence.toyFreePiece_isCMolecule hC A a).symm
    portAtom := data.incidence.toyCutOutputFree_portAtom A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    portSide := data.incidence.toyCutOutputFree_portSide A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    portEdge := data.incidence.toyCutOutputFree_portEdge A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A)
    edgeForm := data.incidence.toyCutOutputFree_edgeForm A
      (data.toyCutLayers hdata A) (data.toyCutLinks hdata A)
      (data.toyCutData_wellFormed hdata A) hC }

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)

/-- The original current-state free-piece carrier maps into the actual
emitted free molecule, using the supplied state correspondence throughout. -/
def toyCutStateFreeMap (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hdata : data.WellFormed) (A : Finset M.Atom) (hAS : A ⊆ S) :
    (M.toyRefinementPiece S A).ToyCutIncidenceMap
      (data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) true).incidence :=
  ((freeCollapse M S A hAS hpath hC).trans
    (freeFunctor stateMap (M.toyRefinementPiece_isCMolecule hC S S)
      (M.toyRefinementAtoms S A))).trans
    (actualFreeMap data hdata
      (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S))
      (M.toyCutStateSelection S stateMap A))

/-- The emitted atom, decoded through the old actual state, is precisely
the same original selected atom of `A`. -/
theorem toyCutStateFreeMap_atom_decode (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hdata : data.WellFormed) (A : Finset M.Atom) (hAS : A ⊆ S)
    (a : (M.toyRefinementPiece S A).Atom) :
    (M.toyFreeAtomEquiv S (stateMap.atoms.symm
      (data.toyCutOutputAtoms hdata (M.toyCutStateSelection S stateMap A) true
        ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).atoms a)).1)).1 =
      (M.toyFreeAtomEquiv A a).1 := by
  let collapse := freeCollapse M S A hAS hpath hC
  let refineMap := freeFunctor stateMap (M.toyRefinementPiece_isCMolecule hC S S)
    (M.toyRefinementAtoms S A)
  change (M.toyFreeAtomEquiv S (stateMap.atoms.symm
    (data.incidence.toyCutOutputAtomEquiv (M.toyCutStateSelection S stateMap A)
      (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
      (data.toyCutData_wellFormed hdata _) true
      (data.incidence.toyCutOutputFreeAtomEquiv (M.toyCutStateSelection S stateMap A)
        (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
        (data.toyCutData_wellFormed hdata _) (refineMap.atoms (collapse.atoms a)))).1)).1 = _
  rw [data.incidence.toyCutOutputFreeAtomEquiv_decode]
  change (M.toyFreeAtomEquiv S (stateMap.atoms.symm
    (data.incidence.toyFreeAtomEquiv
      ((M.toyRefinementAtoms S A).map stateMap.atoms.toEmbedding)
      (refineMap.atoms (collapse.atoms a))).1)).1 = _
  rw [freeFunctor_atom, Equiv.symm_apply_apply]
  have h := M.toyRefinementResidual_atom_decode S A hAS
    ((M.toyRefinementResidualAtomEquiv S A hAS).symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end

end Boltzmann.Molecule.RawIncidence
