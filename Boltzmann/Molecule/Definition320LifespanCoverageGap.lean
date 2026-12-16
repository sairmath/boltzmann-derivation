module

public import Boltzmann.Molecule.AtomFreeLineLifespanCoverageBoundary

/-!
# The Definition-3.20 all-line lifespan coverage gap

The current legacy `IsFRepresentative` predicate does not include the
all-particle-line lifespan boundary isolated from Proposition 10.4(5).  The
existing one-line atom-free molecule has a reversed physical lifespan, so its
line occurs in no layer and is not a root.  This file checks all four literal
legacy Definition-3.20 clauses without changing their carriers or quantifiers,
then exposes only the resulting non-implication as a public theorem.

This diagnoses a representation gap.  It is not a counterexample to the
paper-facing Definition 3.20 or Proposition 3.25: Table 3 and Proposition
10.4(5) supply the intended nonempty-lifespan semantics that the legacy Lean
predicate omits.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

open Boltzmann.Combinatorics
open RawIncidence

namespace MoleculeData

/-- The existing atom-free carrier has no raw atom identity. -/
private theorem emptyLineData_atom_false (bounds : LayerBounds)
    (atom : (emptyLineData bounds).incidence.Atom) : False := by
  exact emptyLineIncidence_atom_isEmpty.false atom

/-- The existing atom-free carrier has no initial-link identity. -/
private theorem emptyLineData_link_false (bounds : LayerBounds)
    (link : (emptyLineData bounds).incidence.Link) : False := by
  exact (Identity.equivFin link).elim0

/-- No atom-bond component exists in a layer of the atom-free molecule. -/
private theorem emptyLineData_layerComponent_false
    (bounds : LayerBounds) (layer : AtomLayer bounds)
    (component : (emptyLineData bounds).LayerComponent layer) : False := by
  refine Quotient.inductionOn component ?_
  intro atom
  exact emptyLineData_atom_false bounds atom.1

/-- No deleted C-cluster exists in a layer of the atom-free molecule. -/
private theorem emptyLineData_layerCluster_false
    (bounds : LayerBounds) (layer : AtomLayer bounds)
    (cluster : (emptyLineData bounds).LayerCluster
      (emptyLineData_wellFormed bounds) layer) : False := by
  refine Quotient.inductionOn cluster ?_
  intro atom
  exact emptyLineData_atom_false bounds atom.1.1

/-- A literal finite multigraph with empty vertex and edge carriers is a
forest.  The component carrier is kept as the graph's quotient carrier. -/
private theorem finiteUndirectedMultigraph_isForest_of_empty
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (vertex_false : ∀ _ : Vertex, False)
    (edge_false : ∀ _ : Edge, False) : graph.IsForest := by
  rw [← graph.circuitRank_eq_zero_iff_isForest]
  letI : IsEmpty Vertex := ⟨vertex_false⟩
  letI : IsEmpty Edge := ⟨edge_false⟩
  letI : IsEmpty graph.Component := ⟨fun component ↦ by
    refine Quotient.inductionOn component ?_
    exact vertex_false⟩
  simp [FiniteUndirectedMultigraph.circuitRank]

/-- Clause (1a) holds on every layer of the strict atom-free interval, with
the original component and cluster quantifiers retained literally. -/
private theorem emptyLineData_definition320ClauseAAt
    (parameters : Definition320Parameters) (bounds : LayerBounds)
    (hlt : bounds.ellLo < bounds.ellHi) (layer : AtomLayer bounds) :
    Definition320ClauseAAt parameters (emptyLineData bounds)
      (emptyLineData_wellFormed bounds) layer := by
  refine ⟨?_, ?_, ?_⟩
  · change ((emptyLineLayers bounds).linesCrossingAt layer).card ≤ _
    rw [emptyLineLayers_linesCrossingAt_eq_empty bounds hlt layer]
    simp
  · intro component
    exact (emptyLineData_layerComponent_false bounds layer component).elim
  · intro cluster
    exact (emptyLineData_layerCluster_false bounds layer cluster).elim

/-- Clause (1b) holds on every layer of the strict atom-free interval. -/
private theorem emptyLineData_definition320ClauseBAt
    (bounds : LayerBounds) (hlt : bounds.ellLo < bounds.ellHi)
    (layer : AtomLayer bounds) :
    (emptyLineData bounds).Definition320ClauseBAt
      (emptyLineData_wellFormed bounds) layer := by
  constructor
  · intro line hline
    change line ∈ (emptyLineLayers bounds).linesOccurringAt layer at hline
    rw [emptyLineLayers_linesOccurringAt_eq_empty bounds hlt layer] at hline
    simp at hline
  · intro component
    exact (emptyLineData_layerComponent_false bounds layer component).elim

/-- Clause (1c)'s layer-cluster graph is the literal empty multigraph. -/
private theorem emptyLineData_layerClusterGraphIsForest
    (bounds : LayerBounds) (layer : AtomLayer bounds) :
    (emptyLineData bounds).LayerClusterGraphIsForest
      (emptyLineData_wellFormed bounds) layer := by
  apply finiteUndirectedMultigraph_isForest_of_empty
  · exact emptyLineData_layerCluster_false bounds layer
  · intro edge
    exact emptyLineData_atom_false bounds edge.1.1.1

/-- Clause (1c)'s bottom initial-link graph is the literal empty multigraph
on the strict atom-free interval. -/
private theorem emptyLineData_bottomInitialLinkGraphIsForest
    (bounds : LayerBounds) (hlt : bounds.ellLo < bounds.ellHi) :
    (emptyLineData bounds).BottomInitialLinkGraphIsForest
      (emptyLineData_wellFormed bounds) := by
  apply finiteUndirectedMultigraph_isForest_of_empty
  · intro line
    have hline := line.2
    change line.1 ∈
      (emptyLineLayers bounds).linesOccurringAt bounds.bottom at hline
    rw [emptyLineLayers_linesOccurringAt_eq_empty bounds hlt bounds.bottom]
      at hline
    simp at hline
  · intro edge
    exact emptyLineData_link_false bounds edge.1

/-- The complete two-conjunct clause (1c), on its original graph carriers. -/
private theorem emptyLineData_definition320ClauseC
    (bounds : LayerBounds) (hlt : bounds.ellLo < bounds.ellHi) :
    (emptyLineData bounds).Definition320ClauseC
      (emptyLineData_wellFormed bounds) := by
  exact ⟨emptyLineData_layerClusterGraphIsForest bounds,
    emptyLineData_bottomInitialLinkGraphIsForest bounds hlt⟩

/-- Clause (1d) holds at every layer: its line conclusions are vacuous, but
the non-bottom branch still supplies the literal predecessor layer. -/
private theorem emptyLineData_definition320ClauseDAt
    (bounds : LayerBounds) (hlt : bounds.ellLo < bounds.ellHi)
    (layer : AtomLayer bounds) :
    (emptyLineData bounds).Definition320ClauseDAt
      (emptyLineData_wellFormed bounds) layer := by
  unfold Definition320ClauseDAt
  change if layer = bounds.bottom then
      (emptyLineData bounds).Definition320ClauseDBottom
        (emptyLineData_wellFormed bounds)
    else
      ∃ previous : AtomLayer bounds,
        (emptyLineData bounds).Definition320ClauseDAbove layer previous
  by_cases hbottom : layer = bounds.bottom
  · rw [ite_eq_left hbottom]
    intro line hline
    change line ∈
      (emptyLineLayers bounds).linesCrossingAt bounds.bottom at hline
    rw [emptyLineLayers_linesCrossingAt_eq_empty bounds hlt bounds.bottom]
      at hline
    simp at hline
  · rw [ite_eq_right hbottom]
    have hvalue_ne : layer.1 ≠ bounds.ellLo := by
      intro hvalue
      apply hbottom
      apply Subtype.ext
      exact hvalue
    have hlower : bounds.ellLo < layer.1 := by
      have := AtomLayer.lower_le layer
      omega
    let previous : AtomLayer bounds :=
      ⟨layer.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by
        have := AtomLayer.le_upper layer
        omega⟩⟩
    refine ⟨previous, ?_, ?_⟩
    · change layer.1 - 1 + 1 = layer.1
      omega
    · intro line hline
      change line ∈ (emptyLineLayers bounds).linesCrossingAt layer at hline
      rw [emptyLineLayers_linesCrossingAt_eq_empty bounds hlt layer] at hline
      simp at hline

end MoleculeData

/-! ## The labeled source representative -/

/-- Bounds `[1, parameters.ell]`, retaining the exact Definition-3.20
parameter dependency. -/
private def definition320AtomFreeSourceBounds
    (parameters : MoleculeData.Definition320Parameters) : LayerBounds where
  ellLo := 1
  ellHi := parameters.ell
  nonempty := parameters.ell_positive

/-- An injective natural-number labeling of the unique atom-free line. -/
private def definition320AtomFreeSourceLabeling
    (parameters : MoleculeData.Definition320Parameters) :
    LineLabeling
      (emptyLineData (definition320AtomFreeSourceBounds parameters)).incidence
      ℕ where
  toEmbedding :=
    ⟨fun _ ↦ 0, fun first second _ ↦
      emptyLineIncidence_line_subsingleton first second⟩

/-- The existing well-formed atom-free molecule on the Definition-3.20
physical interval. -/
private def definition320AtomFreeSource
    (parameters : MoleculeData.Definition320Parameters) : LabeledMolecule where
  data := emptyLineData (definition320AtomFreeSourceBounds parameters)
  wellFormed := emptyLineData_wellFormed
    (definition320AtomFreeSourceBounds parameters)
  labels := definition320AtomFreeSourceLabeling parameters

/-- The candidate satisfies all four regular-F clauses on the literal legacy
carriers and quantifiers. -/
private theorem definition320AtomFreeSource_isFRepresentative
    (parameters : MoleculeData.Definition320Parameters)
    (hlt : 1 < parameters.ell) :
    MoleculeData.IsFRepresentative parameters
      (definition320AtomFreeSource parameters) := by
  let bounds := definition320AtomFreeSourceBounds parameters
  have hbounds : bounds.ellLo < bounds.ellHi := hlt
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro layer
    exact MoleculeData.emptyLineData_definition320ClauseAAt
      parameters bounds hbounds layer
  · intro layer
    exact MoleculeData.emptyLineData_definition320ClauseBAt
      bounds hbounds layer
  · exact MoleculeData.emptyLineData_definition320ClauseC bounds hbounds
  · intro layer
    exact MoleculeData.emptyLineData_definition320ClauseDAt
      bounds hbounds layer

/-- The current legacy Definition-3.20 representative predicate does not
imply the all-particle-line lifespan boundary required by Proposition 10.4(5).
The witness retains the complete raw line carrier and all four legacy clauses.

This is a formal encoding-gap theorem, not a paper counterexample. -/
theorem exists_isFRepresentative_not_allParticleLinesHaveNonemptyLifespan
    (parameters : MoleculeData.Definition320Parameters)
    (hlt : 1 < parameters.ell) :
    ∃ M : LabeledMolecule,
      MoleculeData.IsFRepresentative parameters M ∧
        ¬ M.data.layers.AllParticleLinesHaveNonemptyLifespan := by
  let source := definition320AtomFreeSource parameters
  refine ⟨source,
    definition320AtomFreeSource_isFRepresentative parameters hlt, ?_⟩
  change ¬ (emptyLineData
    (definition320AtomFreeSourceBounds parameters)
      ).layers.AllParticleLinesHaveNonemptyLifespan
  exact MoleculeData.emptyLineData_not_allParticleLinesHaveNonemptyLifespan
    (definition320AtomFreeSourceBounds parameters) hlt

end

end Boltzmann.Molecule
