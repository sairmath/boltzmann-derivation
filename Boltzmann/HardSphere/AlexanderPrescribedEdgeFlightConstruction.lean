module

public import Boltzmann.HardSphere.AlexanderEdgeFlight
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixMaximalFlights

/-!
# Construct actual maximal flights for every named prefix edge

Literal traversal slots, not their cardinalities, select the already
constructed initial, consecutive and final physical flights. One-port end
arity and one-port-per-side bond orientation prove that every actual port
has the required temporal approach. Vacant particles use their exact empty
edge and the real initial phase. The source line paths and parent acyclicity
are explicit in source well-formedness and yield the target laws.

The result is existence and uniqueness for each named edge. It does not yet
assert injectivity or exhaustion of any global piece carrier, particularly
the closure-only outgoing germs at an incoming observation event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere Set

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic

private theorem nonemptyEnd_form {raw : RawIncidence} {edge : raw.Edge}
    (notBond : raw.edgeForm edge ≠ .bond) (notEmpty : raw.edgeForm edge ≠ .emptyEnd) :
    ∃ status, raw.edgeForm edge = .nonemptyEnd status := by
  cases form : raw.edgeForm edge with
  | bond => exact False.elim (notBond form)
  | emptyEnd => exact False.elim (notEmpty form)
  | nonemptyEnd status => exact ⟨status, rfl⟩

/-- Every named edge in a complete actual line walk has a physical maximal
flight realizing ALL its original ports and temporal sides. -/
theorem exists_edgeFlight_of_walk (line : data.incidence.Line)
    {lower upper : (M).Edge} {start : (M).Atom} (walk : (M).LineTraversal lower start upper)
    (owner : (M).lineOfEdge lower = line)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (M).AtomOnLine atom line)
    {edge : (M).Edge} (member : edge ∈ walk.edges) :
    ∃ piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      AlexanderEdgeFlight M labels clock edge piece := by
  have path := linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic
  have complete : ∀ atom, (M).AtomOnLine atom line → atom ∈ walk.atoms :=
    fun atom incident => (fiber atom).mpr incident
  have acyclic := parentAcyclic (completed := completed) source.parentAcyclic
  have edgeOwner := walk.lineOfEdge_eq_of_mem_edges owner member
  rcases walk.alexander_edge_slot member with rfl | rfl |
      ⟨before, after, first, second, split, endpoints⟩
  · obtain ⟨status, form⟩ := nonemptyEnd_form
      (walk.incoming_ne_bond_of_acyclic_atom_coverage path.bondOrientation acyclic line owner complete)
      ((M).edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide path.emptyEndArity walk.edgeAtAtomOnSide_incoming)
    obtain ⟨after, split⟩ := walk.exists_atoms_tail
    obtain ⟨piece, conditions, _unique⟩ := existsUnique_first_maximalFlight
      certificate actual parsed source line walk fiber start after split
    refine ⟨piece, ?_, ?_, ?_⟩
    · exact conditions.1.trans (congrArg labels edgeOwner).symm
    · intro atom side incident
      obtain ⟨rfl, rfl⟩ := RawIncidence.alexander_nonemptyEnd_incidence_unique
        path.nonemptyEndArity form incident walk.edgeAtAtomOnSide_incoming
      exact conditions.2.2
    · intro empty
      rw [form] at empty
      cases empty
  · obtain ⟨status, form⟩ := nonemptyEnd_form
      (walk.top_ne_bond_of_acyclic_atom_coverage path.bondOrientation acyclic line owner complete)
      ((M).edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide path.emptyEndArity walk.edgeAtAtomOnSide_top_lastAtom)
    obtain ⟨before, split⟩ := walk.alexander_atoms_eq_append_last
    obtain ⟨piece, conditions, _unique⟩ := existsUnique_last_maximalFlight
      certificate actual parsed source line walk fiber before walk.lastAtom split
    refine ⟨piece, ?_, ?_, ?_⟩
    · exact conditions.1.trans (congrArg labels edgeOwner).symm
    · intro atom side incident
      obtain ⟨rfl, rfl⟩ := RawIncidence.alexander_nonemptyEnd_incidence_unique
        path.nonemptyEndArity form incident walk.edgeAtAtomOnSide_top_lastAtom
      exact conditions.2.2.1
    · intro empty
      rw [form] at empty
      cases empty
  · obtain ⟨piece, conditions, _unique⟩ := existsUnique_consecutive_maximalFlight
      certificate actual parsed source line walk fiber before after first second split
    refine ⟨piece, ?_, ?_, ?_⟩
    · exact conditions.1.trans (congrArg labels edgeOwner).symm
    · intro atom side incident
      cases side with
      | bottom =>
          have equal := RawIncidence.alexander_bond_incidence_unique
            path.bondOrientation endpoints.1 incident endpoints.2.1
          rw [equal]
          exact conditions.2.2.2
      | top =>
          have equal := RawIncidence.alexander_bond_incidence_unique
            path.bondOrientation endpoints.1 incident endpoints.2.2
          rw [equal]
          exact conditions.2.2.1
    · intro empty
      rw [endpoints.1] at empty
      cases empty

/-- Every actual named prefix edge, including an isolated particle's
empty edge, has one unique intrinsic physical maximal-flight realization. -/
theorem existsUnique_edgeFlight (edge : (M).Edge) :
    ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      AlexanderEdgeFlight M labels clock edge piece := by
  have path := linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic
  suffices existence : ∃ piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      AlexanderEdgeFlight M labels clock edge piece by
    obtain ⟨piece, realized⟩ := existence
    exact ⟨piece, realized, fun other otherRealized =>
      otherRealized.unique path.bondOrientation path.nonemptyEndArity realized⟩
  let line := (M).lineOfEdge edge
  by_cases vacant : ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed
  · let vacantLine : VacantLine data completed := ⟨line, vacant⟩
    have named : edge = edgeNaming data completed (.inr vacantLine) := by
      have member : edge ∈ (M).edgesOfLine vacantLine.1 := (M).mem_edgesOfLine_owner edge
      rw [edgesOfLine_vacant_eq_singleton vacantLine] at member
      exact Finset.mem_singleton.mp member
    obtain ⟨piece, conditions, _unique⟩ :=
      existsUnique_vacant_maximalFlight certificate actual parsed source vacantLine
    refine ⟨piece, conditions.1, ?_, fun _ => conditions.2.1 ⟨le_refl 0, T.property⟩⟩
    intro atom side incident
    have nonempty := (M).edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide path.emptyEndArity incident
    exact False.elim (nonempty (named ▸ edgeForm_vacant vacantLine))
  · push Not at vacant
    obtain ⟨atom, onLine, inside⟩ := vacant
    obtain ⟨lower, upper, start, walk, _edgeNodup, _atomNodup, edges, fiber, _ordered, _events⟩ :=
      exists_eventTraversal actual parsed source line ⟨atom, inside, onLine⟩
    have owner : (M).lineOfEdge lower = line := by
      apply ((M).mem_edgesOfLine line lower).mp
      rw [← edges]
      exact List.mem_toFinset.mpr walk.incoming_mem_edges
    apply exists_edgeFlight_of_walk certificate actual parsed source line walk owner fiber
    apply List.mem_toFinset.mp
    rw [edges]
    exact (M).mem_edgesOfLine_owner edge

end Boltzmann.Molecule.AlexanderPrescribedPrefix
