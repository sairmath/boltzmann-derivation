module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveActualRefinement
public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNativeTransport

/-!
# Literal original atom times in the nested nonprimitive free output

Source: Lemma 12.6 and Definition 9.4(3a). Both free-cut readers are
composed with the existing current-state reader. The inner atom decodes
through the same two actual selections to its original singleton. No
independent image support or replacement trajectory is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (wf : data.WellFormed) (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
    (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv S p).val))

include wf hReader in
/-- Original port-reader identities imply the exact atom-reader identity,
using a genuine incident port of the actual well-formed molecule. -/
theorem section15_current_reader_atom (a : data.incidence.Atom)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (reader z).2 a = z.2 (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).val := by
  obtain ⟨p, member⟩ := Finset.card_pos.mp (show 0 < (data.incidence.portsAtAtom a).card by
    rw [data.incidence.card_portsAtAtom_eq_four wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts]
    decide)
  have atAtom := (data.incidence.mem_portsAtAtom a p).mp member
  let originalPort := stateMap.ports.symm p
  have reads := (hReader originalPort z).2
  rw [Equiv.apply_symm_apply, atAtom] at reads
  have decoded : M.portAtom (M.toyFreePortEquiv S originalPort).val =
      (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).val := by
    rw [← M.toyFreePiece_portAtom S originalPort]
    apply congrArg (fun n => (M.toyFreeAtomEquiv S n).val)
    apply stateMap.atoms.injective
    rw [Equiv.apply_symm_apply, ← stateMap.portAtom, Equiv.apply_symm_apply]
    exact atAtom
  exact reads.trans (congrArg z.2 decoded)

include hReader in
/-- Every atom of the actual first inner free singleton reads the time of
that SAME original atom, through both literal cut output decoders. -/
theorem section15_nonprimitive_inner_reader_time (A : Finset M.Atom) (m : M.Atom)
    (atom : ((data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).toyCutOutput
      (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true)
      (data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
        (M.toyCutStateSelection S stateMap {m})) true).incidence.Atom)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    ((data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).toyCutOutputReader
      (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true)
      (data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
        (M.toyCutStateSelection S stateMap {m})) true d
      (data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d (reader z))).2 atom =
      z.2 m := by
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
    (M.toyCutStateSelection S stateMap {m})
  let middle := (free.toyCutOutputAtoms freeWF selected true atom).val
  let original := (data.toyCutOutputAtoms wf (M.toyCutStateSelection S stateMap A) true middle).val
  have inMiddle : middle ∈ selected :=
    of_decide_eq_true (free.toyCutOutputAtoms freeWF selected true atom).property
  have inOriginal : original ∈ M.toyCutStateSelection S stateMap {m} :=
    (data.mem_toyCutFreeSelection wf _ _ middle).mp inMiddle
  have singleton := Finset.mem_singleton.mp ((M.mem_toyCutStateSelection S stateMap {m} original).mp inOriginal)
  change (reader z).2 original = z.2 m
  rw [M.section15_current_reader_atom S stateMap wf d reader hReader original z, singleton]

end
end Boltzmann.Molecule.RawIncidence
