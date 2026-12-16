module

public import Boltzmann.Molecule.ExactDefinition320SizeBound
public import Boltzmann.Molecule.LayerOccurrenceInterfaces

/-!
# Proposition 10.4: exact layer caps, occurrences and roots

Locked source: arXiv:2408.07818v3, printed pages 96--98, clauses (4)--(7).
All component and cluster carriers below are the source-exact carriers,
including empty occurring lines. The error class supplies the recollision
cap only below its top: its distinct top saturation condition is retained.
No physical realization, initial-link normalization, or cutting hypothesis
is used for these consequences.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

/-- Proposition 10.4(4), on the exact O-deleted cluster multigraph. -/
theorem ExactIsFRepresentative.section10_cluster_recollision_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds)
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
      (parameters.recollisionCap : ℤ) :=
  ((hF.2.2.2.1 layer).2.2 cluster).2

/-- For an error representative the same cap is available strictly below
the top, exactly where Definition 3.20 retains clause (1a). -/
theorem ExactIsFErrorRepresentative.section10_cluster_recollision_le_below_top
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (below : layer.1 < parameters.ell)
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
      (parameters.recollisionCap : ℤ) :=
  ((hF.2.2.2.1 layer below).2.2 cluster).2

/-- The actual all-layer root clause shared by regular and error classes.
The disjunction is an input membership test, not an assumed conclusion. -/
theorem section10_clauseB_of_exactF_or_error
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.Definition320ClauseBAt M.wellFormed layer := by
  rcases member with regular | error
  · exact regular.2.2.2.2.1 layer
  · exact error.2.2.2.2.2.1 layer

/-- Proposition 10.4(5) retains all raw particle lines, including those
without atoms, in both source-exact classes. -/
theorem section10_occurs_somewhere_of_exactF_or_error
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    (line : M.data.incidence.Line) :
    ∃ layer : AtomLayer M.data.layers.bounds, M.data.layers.LineOccursAt line layer := by
  have coverage : M.data.layers.AllParticleLinesHaveNonemptyLifespan := by
    rcases member with regular | error
    · exact regular.allParticleLinesHaveNonemptyLifespan
    · exact error.allParticleLinesHaveNonemptyLifespan
  exact M.data.layers.allParticleLinesHaveNonemptyLifespan_iff.mp coverage line

/-- Proposition 10.4(7), with the complete component carrier, not only
components represented by a layer atom. The original line identity is kept. -/
theorem section10_component_root_of_exactF_or_error
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds)
    (component : M.data.ExactLayerComponent layer) :
    ∃ line : M.data.ExactLayerLine layer,
      line.1 ∈ M.data.layers.linesCrossingAt layer ∧
        M.data.exactLayerComponentOfLine layer line = component :=
  M.data.exists_crossing_exactLayerComponentOfLine_eq M.wellFormed layer
    (section10_clauseB_of_exactF_or_error member layer) component

/-- The quantitative component-to-root consequence uses a proved owner
injection, and requires no separate component coverage assumption. -/
theorem section10_component_count_le_roots_of_exactF_or_error
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (member : ExactIsFRepresentative parameters M ∨
      ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    Fintype.card (M.data.ExactLayerComponent layer) ≤
      (M.data.layers.linesCrossingAt layer).card :=
  M.data.card_exactLayerComponent_le_card_linesCrossingAt M.wellFormed layer
    (section10_clauseB_of_exactF_or_error member layer)

/-- Proposition 10.4(6): the literal root set of a non-top layer is the
intersection of the two adjacent complete occurrence carriers. -/
theorem section10_roots_eq_adjacent_occurrences (data : MoleculeData)
    (layer next : AtomLayer data.layers.bounds) (adjacent : layer.1 + 1 = next.1) :
    data.layers.linesCrossingAt layer =
      data.layers.linesOccurringAt layer ∩ data.layers.linesOccurringAt next := by
  classical
  ext line
  simp only [data.layers.mem_linesCrossingAt, Finset.mem_inter,
    data.layers.mem_linesOccurringAt]
  exact data.lineCrossesAt_iff_occursAt_and_occursAt_next layer next adjacent line

end MoleculeData
end Boltzmann.Molecule
