module

public import Boltzmann.Molecule.Cutting.ToyCutStateFreeMap
public import Boltzmann.Molecule.Cutting.ToyCutOperationPorts

/-!
# Original port decoders through actual state cuts

These two identities follow the ports of the existing fixed transition
and free-output maps through the actual standalone cut output and back
through the current state map. The result is the same original port.
No line equivalence, support assertion, or target correspondence is
assumed. The private cast helper only spells out the public refinement
functor at a propositionally equal selected atom set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

private def refinementAt (R N : RawIncidence) (map : R.ToyCutIncidenceMap N)
    (hC : R.IsCMolecule) (T : Finset R.Atom) (Q : Finset N.Atom)
    (hQ : T.map map.atoms.toEmbedding = Q) :
    (R.toyRefinementPiece T T).ToyCutIncidenceMap (N.toyRefinementPiece Q Q) :=
  hQ ▸ map.refinement hC T T

private theorem refinementAt_port_decode (R N : RawIncidence)
    (map : R.ToyCutIncidenceMap N) (hC : R.IsCMolecule)
    (T : Finset R.Atom) (Q : Finset N.Atom)
    (hQ : T.map map.atoms.toEmbedding = Q) (p : (R.toyRefinementPiece T T).Port) :
    (N.toyFreePortEquiv Q ((refinementAt R N map hC T Q hQ).ports p)).val =
      map.ports (R.toyFreePortEquiv T p).val := by
  subst Q
  exact toyRelineRefinement_port_decode map.atoms map.ports map.portAtom T T p

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)

/-- Decode an actual next-fixed port through its cut output and old state
map: its original port is exactly that of the original surviving prototype. -/
theorem toyCutStateTransition_port_decode (hC : M.IsCMolecule)
    (hdata : data.WellFormed) (A : Finset M.Atom)
    (p : (M.toyRefinementPiece (S \ A) (S \ A)).Port) :
    (M.toyFreePortEquiv S (stateMap.ports.symm
      (data.toyCutOutputPorts hdata (M.toyCutStateSelection S stateMap A) false
        ((M.toyCutStateTransition S stateMap hC hdata A).ports p)).val)).val =
      (M.toyFreePortEquiv (S \ A) p).val := by
  let R := M.toyRefinementPiece S S
  let T := M.toyRefinementAtoms S (S \ A)
  let Q := (M.toyCutStateSelection S stateMap A)ᶜ
  let collapse := (M.toyRefinementResidualPortEquiv S (S \ A) Finset.sdiff_subset).symm
  let refineMap := refinementAt R data.incidence stateMap
    (M.toyRefinementPiece_isCMolecule hC S S) T Q
    (M.toyCutStateSelection_compl S stateMap A)
  change (M.toyFreePortEquiv S (stateMap.ports.symm
    (data.incidence.toyCutOutputPortEquiv (M.toyCutStateSelection S stateMap A)
      (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
      (data.toyCutData_wellFormed hdata _) false
      (data.incidence.toyCutOutputFixedPortEquiv (M.toyCutStateSelection S stateMap A)
        (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
        (data.toyCutData_wellFormed hdata _) (refineMap.ports (collapse p)))).val)).val = _
  rw [data.incidence.toyCutOutputFixed_port_decode]
  rw [refinementAt_port_decode, Equiv.symm_apply_apply]
  have h := M.toyRefinementResidual_port_decode S (S \ A) Finset.sdiff_subset
    ((M.toyRefinementResidualPortEquiv S (S \ A) Finset.sdiff_subset).symm p)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Decode an actual emitted-free port through the old state map: it is
the identical original selected port. The only subset/path hypotheses are
those already needed by the existing free-output map. -/
theorem toyCutStateFreeMap_port_decode (hpath : M.LinePathWellFormed)
    (hC : M.IsCMolecule) (hdata : data.WellFormed) (A : Finset M.Atom) (hAS : A ⊆ S)
    (p : (M.toyRefinementPiece S A).Port) :
    (M.toyFreePortEquiv S (stateMap.ports.symm
      (data.toyCutOutputPorts hdata (M.toyCutStateSelection S stateMap A) true
        ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).ports p)).val)).val =
      (M.toyFreePortEquiv A p).val := by
  let T := M.toyRefinementAtoms S A
  let collapse := (M.toyRefinementResidualPortEquiv S A hAS).symm
  let refinePorts := toyRelineRefinementPortEquiv stateMap.atoms stateMap.ports
    stateMap.portAtom Finset.univ T
  change (M.toyFreePortEquiv S (stateMap.ports.symm
    (data.incidence.toyCutOutputPortEquiv (M.toyCutStateSelection S stateMap A)
      (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
      (data.toyCutData_wellFormed hdata _) true
      (data.incidence.toyCutOutputFreePortEquiv (M.toyCutStateSelection S stateMap A)
        (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
        (data.toyCutData_wellFormed hdata _) (refinePorts (collapse p)))).val)).val = _
  rw [data.incidence.toyCutOutputFreePortEquiv_decode]
  have hdecode := toyRelineRefinement_port_decode stateMap.atoms stateMap.ports
    stateMap.portAtom Finset.univ T (collapse p)
  have hd := congrArg (fun q : data.incidence.Port =>
    (M.toyFreePortEquiv S (stateMap.ports.symm q)).val) hdecode
  rw [Equiv.symm_apply_apply] at hd
  have h := M.toyRefinementResidual_port_decode S A hAS
    ((M.toyRefinementResidualPortEquiv S A hAS).symm p)
  rw [Equiv.apply_symm_apply] at h
  exact hd.trans h.symm

end
end Boltzmann.Molecule.RawIncidence
