module

public import Boltzmann.Molecule.LayerLineAggregation
public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.LinePath

/-!
# What Definition 3.20's clause (1b) says about atom-free lines

Aggregating clause (1a)'s per-layer caps to a bound on the raw `lineCount`
left two uncontrolled terms: the lines that carry no atom, and, at each layer,
the lines whose lifespan finishes exactly there.

Clause (1b) settles the first of them for the lines that occur somewhere.  It
says every occurring line either crosses its layer or is connected to a
crossing line through atoms of that layer, and connection through atoms
requires an atom on the line.  So an atom-free line that occurs in a layer has
to cross it, and is therefore counted by clause (1a).

What remains uncontrolled after this module is the atom-free lines occurring
in no layer at all.  Ordered lifespans are asserted only for lines carrying an
atom, so such a line may finish below where it starts, and then no clause of
Definition 3.20 quantifies over it: clauses (1a), (1b) and (1d) range over the
occurring or crossing lines of a layer, and clause (1c) over the cluster and
initial-link graphs.  That is a reading of the definitions, not a theorem, and
in particular no claim is made here that such representatives exist.

The structural condition for a line to carry no atom is settled below: a line
whose bottom end is an empty end owns that one edge and nothing else, and an
empty end has no ports.  So atom-free lines are not excluded by the incidence
certificates.  Whether a Definition-3.20 representative can carry one is a
separate question, not answered here.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- **A line whose bottom end is an empty end carries no atom.**

Such a line owns exactly that one edge, and an empty end has no ports, so no
port of any atom lies on it.  This is the structural condition under which
`atomFreeLines` is inhabited. -/
theorem mem_atomFreeLines_of_bottom_emptyEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line)
    (hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd) :
    line ∈ M.atomFreeLines := by
  classical
  refine (M.mem_atomFreeLines line).mpr ?_
  rintro ⟨atom, port, hportAtom, hportLine⟩
  have hmem : M.portEdge port ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line _).mpr hportLine
  rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty,
    Finset.mem_singleton] at hmem
  have hports : (M.portsOfEdge (hpath.lineEnds.bottomEndOf line).1).card = 0 :=
    hpath.emptyEndArity _ hempty
  have hportMem : port ∈
      M.portsOfEdge (hpath.lineEnds.bottomEndOf line).1 := by
    simp only [portsOfEdge, Finset.mem_filter]
    exact ⟨M.mem_portFinset port, hmem⟩
  rw [Finset.card_eq_zero] at hports
  simp [hports] at hportMem

end RawIncidence

namespace MoleculeData

/-- **An atom-free line that occurs in a layer crosses it.**

Clause (1b) offers an occurring line two alternatives, and the connection
alternative needs an atom on the line. -/
theorem crossesAt_of_atomFree_of_occursAt (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer)
    (line : data.incidence.Line)
    (hfree : line ∈ data.incidence.atomFreeLines)
    (hoccurs : line ∈ data.layers.linesOccurringAt layer) :
    line ∈ data.layers.linesCrossingAt layer := by
  rcases clauseB.1 line hoccurs with ⟨rootLine, _, hconnected⟩ | hcross
  · exfalso
    obtain ⟨firstAtom, _, _, _, honLine, _, _⟩ := hconnected
    exact ((data.incidence.mem_atomFreeLines line).mp hfree) ⟨firstAtom, honLine⟩
  · exact hcross

/-- **What clause (1a) still does not see, after clause (1b).**

The occurring lines of a layer are the crossing ones together with lines that
carry an atom and finish exactly at that layer. -/
theorem linesOccurringAt_subset_linesCrossingAt_union_atomCarrying_finishingAt
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer) :
    data.layers.linesOccurringAt layer ⊆
      data.layers.linesCrossingAt layer ∪
        (by classical
          exact data.incidence.lineFinset.filter fun line =>
            (∃ atom : data.incidence.Atom,
                data.incidence.AtomOnLine atom line) ∧
              (data.layers.finishLayer line).endpointIndex = layer.1) := by
  classical
  intro line hoccurs
  by_cases hfree : line ∈ data.incidence.atomFreeLines
  · exact Finset.mem_union_left _
      (data.crossesAt_of_atomFree_of_occursAt h layer clauseB line hfree hoccurs)
  · have hatom : ∃ atom : data.incidence.Atom,
        data.incidence.AtomOnLine atom line := by
      by_contra hcontra
      exact hfree ((data.incidence.mem_atomFreeLines line).mpr hcontra)
    have hsplit :=
      data.layers.linesOccurringAt_subset_linesCrossingAt_union_finishingAt
        layer hoccurs
    rcases Finset.mem_union.mp hsplit with hcross | hfinish
    · exact Finset.mem_union_left _ hcross
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_filter] at hfinish ⊢
      exact ⟨hfinish.1, hatom, hfinish.2⟩

end MoleculeData

end Boltzmann.Molecule
