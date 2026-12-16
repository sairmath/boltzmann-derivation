module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessRigidity

/-!
# Proposition 5.12 / Equation (5.37): tail-residual faithfulness

This module proves the intrinsic rigidity premise previously isolated for the
physical tail-residual placement map.  It uses only the oriented-path structure
and the rooted complete-component clause in Definition 5.7:

* fixing a particle line fixes its ordered raw edges and their incident atoms;
* the two bottom ports at an atom propagate fixedness to every incident line;
* this propagation extends across a complete molecule component;
* every exact-error component contains a root line, which is fixed by the
  automorphisms quantified in the rigidity predicate.

Thus the normalized physical anchor is faithful without identifying its
nonconstant Remark 5.13 orbit with a cardinality-only transport.  The rooted
component hypothesis is essential: normalized labels alone do not rule out
permutations of disconnected nonroot components.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem serialNext_map
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {lower upper : source.Edge}
    (next : source.SerialNext lower upper) :
    target.SerialNext (iso.edgeEquiv lower) (iso.edgeEquiv upper) := by
  obtain ⟨atom, serial⟩ := next
  exact ⟨iso.atomEquiv atom, iso.serialAt serial⟩

private theorem edgePrecedes_map
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {lower upper : source.Edge}
    (precedes : source.EdgePrecedes lower upper) :
    target.EdgePrecedes (iso.edgeEquiv lower) (iso.edgeEquiv upper) := by
  induction precedes with
  | single next =>
      exact Relation.TransGen.single (serialNext_map iso next)
  | tail _ next ih =>
      exact Relation.TransGen.tail ih (serialNext_map iso next)

private noncomputable def edgePredecessorEquiv
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (edge : source.Edge) :
    {earlier : source.Edge // source.EdgePrecedes earlier edge} ≃
      {earlier : target.Edge //
        target.EdgePrecedes earlier (iso.edgeEquiv edge)} where
  toFun earlier := ⟨iso.edgeEquiv earlier.1,
    edgePrecedes_map iso earlier.2⟩
  invFun earlier := ⟨iso.edgeEquiv.symm earlier.1, by
    have pulled := edgePrecedes_map iso.symm earlier.2
    simpa [RawIncidenceIso.symm] using pulled⟩
  left_inv earlier := by ext; simp
  right_inv earlier := by ext; simp

private theorem edgePosition_map
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (sourcePath : source.LinePathWellFormed)
    (targetPath : target.LinePathWellFormed)
    (edge : source.Edge) :
    targetPath.edgePosition (iso.edgeEquiv edge) =
      sourcePath.edgePosition edge := by
  classical
  have card_eq := Fintype.card_congr (edgePredecessorEquiv iso edge)
  unfold RawIncidence.LinePathWellFormed.edgePosition
  unfold RawIncidence.LinePathWellFormed.edgePredecessors
  simpa [RawIncidence.edgeFinset, Fintype.card_subtype] using card_eq.symm

private theorem edge_fixed_of_line_fixed
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    (line : data.incidence.Line)
    (line_fixed : iso.incidenceIso.lineEquiv line = line)
    (edge : data.incidence.Edge)
    (owner : data.incidence.lineOfEdge edge = line) :
    iso.incidenceIso.edgeEquiv edge = edge := by
  apply wellFormed.linePathWellFormed.edgePosition_injective_of_same_line
  · calc
      data.incidence.lineOfEdge (iso.incidenceIso.edgeEquiv edge) =
          iso.incidenceIso.lineEquiv (data.incidence.lineOfEdge edge) :=
        iso.incidenceIso.lineOfEdge_map edge
      _ = iso.incidenceIso.lineEquiv line := congrArg _ owner
      _ = line := line_fixed
      _ = data.incidence.lineOfEdge edge := owner.symm
  · exact edgePosition_map iso.incidenceIso
      wellFormed.linePathWellFormed wellFormed.linePathWellFormed edge

private theorem atom_fixed_of_incident_edge_fixed
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    (atom : data.incidence.Atom) (side : Side)
    (edge : data.incidence.Edge)
    (incidence : data.incidence.EdgeAtAtomOnSide atom side edge)
    (edge_fixed : iso.incidenceIso.edgeEquiv edge = edge) :
    iso.incidenceIso.atomEquiv atom = atom := by
  have mapped := iso.incidenceIso.edgeAtAtomOnSide incidence
  rw [edge_fixed] at mapped
  exact wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    mapped incidence

private theorem atom_fixed_of_line_fixed_of_atomOnLine
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    (line : data.incidence.Line)
    (line_fixed : iso.incidenceIso.lineEquiv line = line)
    (atom : data.incidence.Atom)
    (atomOnLine : data.incidence.AtomOnLine atom line) :
    iso.incidenceIso.atomEquiv atom = atom := by
  obtain ⟨port, port_atom, port_line⟩ := atomOnLine
  let side := data.incidence.portSide port
  let edge := data.incidence.portEdge port
  have incidence : data.incidence.EdgeAtAtomOnSide atom side edge := by
    rw [data.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port, port_atom, rfl, rfl⟩
  have edge_fixed : iso.incidenceIso.edgeEquiv edge = edge :=
    edge_fixed_of_line_fixed wellFormed iso line line_fixed edge port_line
  exact atom_fixed_of_incident_edge_fixed wellFormed iso atom side edge
    incidence edge_fixed

private theorem exists_serialAt_of_atomOnLine
    {M : RawIncidence}
    (path : M.LinePathWellFormed)
    {atom : M.Atom} {line : M.Line}
    (atomOnLine : M.AtomOnLine atom line) :
    ∃ lower upper : M.Edge,
      M.SerialAt atom lower upper ∧ M.lineOfEdge lower = line := by
  obtain ⟨port, port_atom, port_line⟩ := atomOnLine
  let edge := M.portEdge port
  let side := M.portSide port
  have incidence : M.EdgeAtAtomOnSide atom side edge := by
    rw [M.edgeAtAtomOnSide_iff]
    exact ⟨port, port_atom, rfl, rfl⟩
  have edge_owner : M.lineOfEdge edge = line := port_line
  have edge_mem : edge ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line edge).2 edge_owner
  have bottom_nonempty :
      M.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro bottom_empty
    rw [path.edgesOfLine_eq_singleton_of_bottom_emptyEnd line bottom_empty]
      at edge_mem
    have edge_eq : edge = (path.lineEnds.bottomEndOf line).1 := by
      simpa using edge_mem
    exact path.not_edgeAtAtomOnSide_of_emptyEnd bottom_empty atom side
      (edge_eq ▸ incidence)
  obtain ⟨top_nonempty, start, walk, _edges_nodup, _atoms_nodup,
      walk_edges⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line bottom_nonempty
  have edge_walk : edge ∈ walk.edges := by
    have : edge ∈ walk.edges.toFinset := by
      rw [walk_edges, M.mem_edgesOfLine]
      exact edge_owner
    simpa using this
  cases side_eq : side with
  | bottom =>
      have incidence_bottom : M.EdgeAtAtomOnSide atom .bottom edge := by
        simpa [side_eq] using incidence
      rcases path.exists_transition_or_eq_top_of_bottom_incidence
          walk edge_walk incidence_bottom with transition | edge_top
      · obtain ⟨upper, upper_mem⟩ := transition
        exact ⟨edge, upper, walk.serialAt_of_mem_transitions upper_mem,
          edge_owner⟩
      · have top_end_incidence : M.EdgeAtAtomOnSide atom .bottom
            (path.lineEnds.topEndOf line).1 :=
          edge_top ▸ incidence_bottom
        exact False.elim
          (path.not_edgeAtAtomOnSide_bottom_of_topEnd
            (path.lineEnds.topEndOf line).2 top_nonempty atom
              top_end_incidence)
  | top =>
      have incidence_top : M.EdgeAtAtomOnSide atom .top edge := by
        simpa [side_eq] using incidence
      rcases path.eq_incoming_or_exists_transition_of_top_incidence
          walk edge_walk incidence_top with edge_bottom | transition
      · have bottom_end_incidence : M.EdgeAtAtomOnSide atom .top
            (path.lineEnds.bottomEndOf line).1 :=
          edge_bottom ▸ incidence_top
        exact False.elim
          (path.not_edgeAtAtomOnSide_top_of_bottomEnd
            (path.lineEnds.bottomEndOf line).2 bottom_nonempty atom
              bottom_end_incidence)
      · obtain ⟨lower, lower_mem⟩ := transition
        have serial := walk.serialAt_of_mem_transitions lower_mem
        exact ⟨lower, edge, serial, serial.2.2.trans edge_owner⟩

private theorem exists_bottomPort_of_atomOnLine
    {M : RawIncidence}
    (path : M.LinePathWellFormed)
    {atom : M.Atom} {line : M.Line}
    (atomOnLine : M.AtomOnLine atom line) :
    ∃ port : M.Port,
      port ∈ M.bottomPortsAt atom ∧ M.lineOfEdge (M.portEdge port) = line := by
  obtain ⟨lower, upper, serial, lower_owner⟩ :=
    exists_serialAt_of_atomOnLine path atomOnLine
  obtain ⟨port, port_at_atom, port_edge⟩ := serial.1
  have bottom_port : port ∈ M.bottomPortsAt atom := by
    rw [M.mem_bottomPortsAt]
    exact (M.mem_portsAtAtomOnSide atom .bottom port).1 port_at_atom
  exact ⟨port, bottom_port, by rw [port_edge]; exact lower_owner⟩

private theorem bottomPort_fixed_of_line_fixed
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    (line : data.incidence.Line)
    (line_fixed : iso.incidenceIso.lineEquiv line = line)
    (atom : data.incidence.Atom) (port : data.incidence.Port)
    (bottom_port : port ∈ data.incidence.bottomPortsAt atom)
    (port_owner : data.incidence.lineOfEdge
      (data.incidence.portEdge port) = line) :
    iso.incidenceIso.portEquiv port = port := by
  have edge_fixed : iso.incidenceIso.edgeEquiv
      (data.incidence.portEdge port) = data.incidence.portEdge port :=
    edge_fixed_of_line_fixed wellFormed iso line line_fixed
      (data.incidence.portEdge port) port_owner
  have port_side : data.incidence.portSide port = .bottom :=
    (data.incidence.mem_bottomPortsAt atom port).1 bottom_port |>.2
  apply wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
      (side := .bottom)
  · rw [iso.incidenceIso.portEdge_map, edge_fixed]
  · exact (iso.incidenceIso.portSide_map port).trans port_side
  · exact port_side

private theorem bottomPort_fixed_of_fixed_bottomPort
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    (atom : data.incidence.Atom)
    (atom_fixed : iso.incidenceIso.atomEquiv atom = atom)
    (fixedPort : data.incidence.Port)
    (fixedPort_mem : fixedPort ∈ data.incidence.bottomPortsAt atom)
    (fixedPort_fixed : iso.incidenceIso.portEquiv fixedPort = fixedPort)
    (port : data.incidence.Port)
    (port_mem : port ∈ data.incidence.bottomPortsAt atom) :
    iso.incidenceIso.portEquiv port = port := by
  let pair := data.incidence.bottomPortPair
    wellFormed.atomsHaveTwoBottomPorts atom
  have mapped_mem : iso.incidenceIso.portEquiv port ∈
      data.incidence.bottomPortsAt atom := by
    rw [data.incidence.mem_bottomPortsAt]
    have port_facts :=
      (data.incidence.mem_bottomPortsAt atom port).1 port_mem
    constructor
    · rw [iso.incidenceIso.portAtom_map, port_facts.1, atom_fixed]
    · exact (iso.incidenceIso.portSide_map port).trans port_facts.2
  have fixed_cases := pair.eq_first_or_eq_second fixedPort_mem
  have port_cases := pair.eq_first_or_eq_second port_mem
  have mapped_cases := pair.eq_first_or_eq_second mapped_mem
  rcases fixed_cases with fixed_first | fixed_second
  · have pair_first_fixed :
        iso.incidenceIso.portEquiv pair.first = pair.first := by
      calc
        iso.incidenceIso.portEquiv pair.first =
            iso.incidenceIso.portEquiv fixedPort :=
          congrArg iso.incidenceIso.portEquiv fixed_first.symm
        _ = fixedPort := fixedPort_fixed
        _ = pair.first := fixed_first
    rcases port_cases with port_first | port_second
    · simpa [port_first] using pair_first_fixed
    · rcases mapped_cases with mapped_first | mapped_second
      · have impossible : pair.second = pair.first := by
          apply iso.incidenceIso.portEquiv.injective
          calc
            iso.incidenceIso.portEquiv pair.second =
                iso.incidenceIso.portEquiv port :=
              congrArg iso.incidenceIso.portEquiv port_second.symm
            _ = pair.first := mapped_first
            _ = iso.incidenceIso.portEquiv pair.first :=
              pair_first_fixed.symm
        exact False.elim (pair.first_ne_second impossible.symm)
      · exact mapped_second.trans port_second.symm
  · have pair_second_fixed :
        iso.incidenceIso.portEquiv pair.second = pair.second := by
      calc
        iso.incidenceIso.portEquiv pair.second =
            iso.incidenceIso.portEquiv fixedPort :=
          congrArg iso.incidenceIso.portEquiv fixed_second.symm
        _ = fixedPort := fixedPort_fixed
        _ = pair.second := fixed_second
    rcases port_cases with port_first | port_second
    · rcases mapped_cases with mapped_first | mapped_second
      · exact mapped_first.trans port_first.symm
      · have impossible : pair.first = pair.second := by
          apply iso.incidenceIso.portEquiv.injective
          calc
            iso.incidenceIso.portEquiv pair.first =
                iso.incidenceIso.portEquiv port :=
              congrArg iso.incidenceIso.portEquiv port_first.symm
            _ = pair.second := mapped_second
            _ = iso.incidenceIso.portEquiv pair.second :=
              pair_second_fixed.symm
        exact False.elim (pair.first_ne_second impossible)
    · simpa [port_second] using pair_second_fixed

private theorem line_fixed_of_bottomPort_fixed
    {data : MoleculeData}
    (iso : MoleculeDataIso data data)
    (line : data.incidence.Line)
    (port : data.incidence.Port)
    (port_owner : data.incidence.lineOfEdge
      (data.incidence.portEdge port) = line)
    (port_fixed : iso.incidenceIso.portEquiv port = port) :
    iso.incidenceIso.lineEquiv line = line := by
  have edge_fixed : iso.incidenceIso.edgeEquiv
      (data.incidence.portEdge port) = data.incidence.portEdge port := by
    have mapped := iso.incidenceIso.portEdge_map port
    rw [port_fixed] at mapped
    exact mapped.symm
  calc
    iso.incidenceIso.lineEquiv line =
        iso.incidenceIso.lineEquiv
          (data.incidence.lineOfEdge (data.incidence.portEdge port)) :=
      congrArg iso.incidenceIso.lineEquiv port_owner.symm
    _ = data.incidence.lineOfEdge
          (iso.incidenceIso.edgeEquiv (data.incidence.portEdge port)) :=
      (iso.incidenceIso.lineOfEdge_map _).symm
    _ = data.incidence.lineOfEdge (data.incidence.portEdge port) := by
      rw [edge_fixed]
    _ = line := port_owner

private theorem line_fixed_of_common_atom
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    (atom : data.incidence.Atom)
    (fixed line : data.incidence.Line)
    (fixed_on_atom : data.incidence.AtomOnLine atom fixed)
    (line_on_atom : data.incidence.AtomOnLine atom line)
    (fixed_line : iso.incidenceIso.lineEquiv fixed = fixed) :
    iso.incidenceIso.lineEquiv line = line := by
  obtain ⟨fixedPort, fixedPort_mem, fixedPort_owner⟩ :=
    exists_bottomPort_of_atomOnLine wellFormed.linePathWellFormed fixed_on_atom
  obtain ⟨port, port_mem, port_owner⟩ :=
    exists_bottomPort_of_atomOnLine wellFormed.linePathWellFormed line_on_atom
  have atom_fixed : iso.incidenceIso.atomEquiv atom = atom :=
    atom_fixed_of_line_fixed_of_atomOnLine wellFormed iso fixed fixed_line
      atom fixed_on_atom
  have fixedPort_fixed : iso.incidenceIso.portEquiv fixedPort = fixedPort :=
    bottomPort_fixed_of_line_fixed wellFormed iso fixed fixed_line atom
      fixedPort fixedPort_mem fixedPort_owner
  have port_fixed : iso.incidenceIso.portEquiv port = port :=
    bottomPort_fixed_of_fixed_bottomPort wellFormed iso atom atom_fixed
      fixedPort fixedPort_mem fixedPort_fixed port port_mem
  exact line_fixed_of_bottomPort_fixed iso line port port_owner port_fixed

private theorem atomOnLine_of_edgeAtAtomOnSide
    {M : RawIncidence}
    {atom : M.Atom} {side : Side} {edge : M.Edge}
    (incidence : M.EdgeAtAtomOnSide atom side edge) :
    M.AtomOnLine atom (M.lineOfEdge edge) := by
  rw [M.edgeAtAtomOnSide_iff] at incidence
  obtain ⟨port, port_atom, _port_side, port_edge⟩ := incidence
  exact ⟨port, port_atom, by rw [port_edge]⟩

private theorem lineFixed_iff_of_moleculeEdgeAdjacent
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    {first second : data.incidence.Edge}
    (adjacent : data.incidence.MoleculeEdgeAdjacent first second) :
    (iso.incidenceIso.lineEquiv (data.incidence.lineOfEdge first) =
        data.incidence.lineOfEdge first) ↔
      iso.incidenceIso.lineEquiv (data.incidence.lineOfEdge second) =
        data.incidence.lineOfEdge second := by
  obtain ⟨atom, firstSide, secondSide, first_at, second_at⟩ := adjacent
  have first_on : data.incidence.AtomOnLine atom
      (data.incidence.lineOfEdge first) :=
    atomOnLine_of_edgeAtAtomOnSide first_at
  have second_on : data.incidence.AtomOnLine atom
      (data.incidence.lineOfEdge second) :=
    atomOnLine_of_edgeAtAtomOnSide second_at
  constructor
  · exact line_fixed_of_common_atom wellFormed iso atom
      (data.incidence.lineOfEdge first) (data.incidence.lineOfEdge second)
      first_on second_on
  · exact line_fixed_of_common_atom wellFormed iso atom
      (data.incidence.lineOfEdge second) (data.incidence.lineOfEdge first)
      second_on first_on

private theorem lineFixed_iff_of_sameMoleculeComponent
    {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (iso : MoleculeDataIso data data)
    {first second : data.incidence.Edge}
    (same : data.incidence.SameMoleculeComponent first second) :
    (iso.incidenceIso.lineEquiv (data.incidence.lineOfEdge first) =
        data.incidence.lineOfEdge first) ↔
      iso.incidenceIso.lineEquiv (data.incidence.lineOfEdge second) =
        data.incidence.lineOfEdge second := by
  induction same with
  | rel first second adjacent =>
      exact lineFixed_iff_of_moleculeEdgeAdjacent wellFormed iso adjacent
  | refl edge => exact Iff.rfl
  | symm first second _same ih => exact ih.symm
  | trans first second third _firstSame _secondSame firstIff secondIff =>
      exact firstIff.trans secondIff

/-- A data automorphism fixing one particle line fixes every line in the same
complete molecule component. -/
theorem fixedLineActionPropagatesAcrossExactComponent
    (M : LabeledMolecule)
    (iso : MoleculeDataIso M.data M.data)
    (fixed line : M.data.incidence.Line)
    (fixed_action : iso.incidenceIso.lineEquiv fixed = fixed)
    (sameComponent : definition57ExactComponentOfLine M fixed =
      definition57ExactComponentOfLine M line) :
    iso.incidenceIso.lineEquiv line = line := by
  let ends := M.wellFormed.lineEndWellFormed
  change M.data.incidence.moleculeComponentOfEdge (ends.bottomEndOf fixed).1 =
    M.data.incidence.moleculeComponentOfEdge (ends.bottomEndOf line).1
      at sameComponent
  have sameBottom : M.data.incidence.SameMoleculeComponent
      (ends.bottomEndOf fixed).1 (ends.bottomEndOf line).1 :=
    (M.data.incidence.moleculeComponentOfEdge_eq_iff _ _).1 sameComponent
  have fixedBottom :
      iso.incidenceIso.lineEquiv
          (M.data.incidence.lineOfEdge (ends.bottomEndOf fixed).1) =
        M.data.incidence.lineOfEdge (ends.bottomEndOf fixed).1 := by
    simpa only [ends.lineOfEdge_bottomEndOf] using fixed_action
  have lineBottom :=
    (lineFixed_iff_of_sameMoleculeComponent M.wellFormed iso sameBottom).1
      fixedBottom
  simpa only [ends.lineOfEdge_bottomEndOf] using lineBottom

/-- Every Definition 5.7 exact-error representative is root-fixed line
rigid: the rooted complete-component clause supplies a fixed seed in each
component. -/
theorem rootFixedLineAutomorphismRigidAt_of_exactError
    {parameters : Definition57Parameters} {ell s : ℕ}
    {M : LabeledMolecule}
    (error : Definition57ExactIsFErrorRepresentative parameters ell s M) :
    ∀ iso : MoleculeDataIso M.data M.data,
      (∀ root, M.data.layers.IsRootLine root →
        iso.incidenceIso.lineEquiv root = root) →
      ∀ line, iso.incidenceIso.lineEquiv line = line := by
  intro iso rootsFixed line
  obtain ⟨root, root_is_root, root_owner⟩ :=
    error.1.2.2.2.1 (definition57ExactComponentOfLine M line)
  exact fixedLineActionPropagatesAcrossExactComponent M iso root line
    (rootsFixed root root_is_root) root_owner

/-- Every normalized physical exact-error placement anchor has the intrinsic
root-fixed line rigidity needed for residual placement faithfulness. -/
theorem anchor_rootFixedLineAutomorphismRigid
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.RootFixedLineAutomorphismRigid :=
  rootFixedLineAutomorphismRigidAt_of_exactError anchor.error.1

/-- The physical residual placement map is faithful without an additional
anchor-specific premise. -/
theorem anchor_faithful
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.Faithful :=
  anchor.faithful_iff_rootFixedLineAutomorphismRigid.2
    (anchor_rootFixedLineAutomorphismRigid anchor)

end

end Boltzmann.HardSphere
