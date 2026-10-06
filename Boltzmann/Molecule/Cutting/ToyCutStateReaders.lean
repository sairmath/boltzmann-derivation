module

public import Boltzmann.Molecule.Cutting.ToyCutStatePortMaps
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader

/-!
# The same original port readings through actual state cuts

An arbitrary current reader is assumed to preserve the original phase
and time at each current prototype port. Composing that same reader
with the actual standalone cut reader preserves both readings through
the existing fixed transition or free-output map. These are pointwise
identities, not an assertion of goodness, measure preservation, or an
independently chosen support for an output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)

/-- The actual next-fixed reader, composed with the supplied current
reader, keeps the phase and time of the same original surviving port. -/
theorem toyCutStateTransition_reader_port
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (hC : M.IsCMolecule) (hdata : data.WellFormed) (A : Finset M.Atom)
    (p : (M.toyRefinementPiece (S \ A) (S \ A)).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (data.toyCutOutputReader hdata (M.toyCutStateSelection S stateMap A) false d
      (reader z)).1
      ((data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) false).incidence.portEdge
        ((M.toyCutStateTransition S stateMap hC hdata A).ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv (S \ A) p).val) ∧
    (data.toyCutOutputReader hdata (M.toyCutStateSelection S stateMap A) false d
      (reader z)).2
      ((data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) false).incidence.portAtom
        ((M.toyCutStateTransition S stateMap hC hdata A).ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv (S \ A) p).val) := by
  have current := hReader (stateMap.ports.symm
    (data.toyCutOutputPorts hdata (M.toyCutStateSelection S stateMap A) false
      ((M.toyCutStateTransition S stateMap hC hdata A).ports p)).val) z
  rw [Equiv.apply_symm_apply] at current
  have output := data.toyCutOutputReader_port hdata
    (M.toyCutStateSelection S stateMap A) false d (reader z)
    ((M.toyCutStateTransition S stateMap hC hdata A).ports p)
  have decode := M.toyCutStateTransition_port_decode S stateMap hC hdata A p
  exact ⟨output.1.trans (current.1.trans
      (congrArg (fun q => z.1 (M.portEdge q)) decode)),
    output.2.trans (current.2.trans
      (congrArg (fun q => z.2 (M.portAtom q)) decode))⟩

/-- The actual emitted-free reader uses the same source reader and retains
the phase and time of the same original selected port. The original path
and subset hypotheses are exactly those required by the free-output map. -/
theorem toyCutStateFreeMap_reader_port
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) (hdata : data.WellFormed)
    (A : Finset M.Atom) (hAS : A ⊆ S) (p : (M.toyRefinementPiece S A).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (data.toyCutOutputReader hdata (M.toyCutStateSelection S stateMap A) true d
      (reader z)).1
      ((data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) true).incidence.portEdge
        ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv A p).val) ∧
    (data.toyCutOutputReader hdata (M.toyCutStateSelection S stateMap A) true d
      (reader z)).2
      ((data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) true).incidence.portAtom
        ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv A p).val) := by
  have current := hReader (stateMap.ports.symm
    (data.toyCutOutputPorts hdata (M.toyCutStateSelection S stateMap A) true
      ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).ports p)).val) z
  rw [Equiv.apply_symm_apply] at current
  have output := data.toyCutOutputReader_port hdata
    (M.toyCutStateSelection S stateMap A) true d (reader z)
    ((M.toyCutStateFreeMap S stateMap hpath hC hdata A hAS).ports p)
  have decode := M.toyCutStateFreeMap_port_decode S stateMap hpath hC hdata A hAS p
  exact ⟨output.1.trans (current.1.trans
      (congrArg (fun q => z.1 (M.portEdge q)) decode)),
    output.2.trans (current.2.trans
      (congrArg (fun q => z.2 (M.portAtom q)) decode))⟩

end
end Boltzmann.Molecule.RawIncidence
