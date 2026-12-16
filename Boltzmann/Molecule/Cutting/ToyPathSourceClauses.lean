module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateSelection
public import Boltzmann.Molecule.Cutting.ToyLayerChainRecollision
public import Boltzmann.Molecule.Cutting.ToyLayerFSource
public import Boltzmann.Molecule.LayerOccurrenceInterfaces

/-!
# Direct original source clauses of the native two-piece path candidate

Every original candidate line occurs in both physical layers, including the
lines with an empty upper atom carrier. The adjacent occurrence identity
uses those original lines. Each individual exact cluster has zero
recollision number by its actual layer forest. Clause B and clause D are
read from the same existing exact F representative, with its terminal cap
explicit. The canonical H0 is empty, so the original initial-root
bottom-link condition holds by empty membership elimination.

Top crossing equals the original root carrier by the existing
`LayerData.linesCrossingAt_top_eq_rootLines`; the candidate's precise three
root labels are already given by `candidate_rootLabelSet` and
`candidate_top_crossing_iff_label`. No alternative carrier or general
Proposition 10.4 claim is introduced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- Every original line has lifespan membership in both physical layers.
Occurrence includes atom-free upper pieces and does not assert an upper atom. -/
theorem candidate_linesOccurringAt_eq_univ (layer : AtomLayer (M).data.layers.bounds) :
    (M).data.layers.linesOccurringAt layer = Finset.univ := by
  ext line
  simp only [LayerData.mem_linesOccurringAt, Finset.mem_univ, iff_true]
  have hcross : (M).data.layers.LineCrossesAt line (M).data.layers.bounds.bottom := by
    apply ((M).data.layers.mem_linesCrossingAt _ _).mp
    rw [candidate_bottom_crossings_eq_univ]
    exact Finset.mem_univ _
  have hboth := ((M).data.lineCrossesAt_iff_occursAt_and_occursAt_next
    (M).data.layers.bounds.bottom (M).data.layers.bounds.top (by rfl) line).mp hcross
  have hl := layer.lower_le
  have hu := layer.le_upper
  change 1 ≤ layer.1 at hl
  change layer.1 ≤ 2 at hu
  rcases (show layer.1 = 1 ∨ layer.1 = 2 by omega) with hone | htwo
  · have heq : layer = (M).data.layers.bounds.bottom := Subtype.ext hone
    exact heq.symm ▸ hboth.1
  · have heq : layer = (M).data.layers.bounds.top := Subtype.ext htwo
    exact heq.symm ▸ hboth.2

/-- The source adjacent-layer crossing/intersection identity retains the
same actual candidate line on both sides of the interface. -/
theorem candidate_adjacent_crossing_eq_intersection :
    (M).data.layers.linesCrossingAt (M).data.layers.bounds.bottom =
      (M).data.layers.linesOccurringAt (M).data.layers.bounds.bottom ∩
        (M).data.layers.linesOccurringAt (M).data.layers.bounds.top := by
  ext line
  rw [Finset.mem_inter, LayerData.mem_linesCrossingAt,
    LayerData.mem_linesOccurringAt, LayerData.mem_linesOccurringAt]
  exact (M).data.lineCrossesAt_iff_occursAt_and_occursAt_next
    (M).data.layers.bounds.bottom (M).data.layers.bounds.top (by rfl) line

/-- Every individual exact layer cluster, including C-empty line clusters,
has zero recollision number through its actual embedding in the layer forest. -/
theorem candidate_exact_cluster_recollision_zero
    (layer : AtomLayer (M).data.layers.bounds) (cluster : (M).data.ExactLayerCluster layer) :
    (M).data.exactLayerClusterRecollisionNumber (M).wellFormed layer cluster = 0 :=
  (M).data.toy_exactLayerCluster_recollision_zero_of_layer_forest
    (M).wellFormed (candidate_C parameters hL m hcap₁ hcap₂)
    (M).wellFormed.bondOrientation layer
    (candidate_layer_forest parameters hL m hcap₁ hcap₂ (M).wellFormed.bondOrientation layer)
    cluster

/-- The original clause B and clause D are fields of this same exact F
representative. Only this projection needs its explicit terminal root cap. -/
theorem candidate_source_clauseB_clauseD (hterminal : 3 ≤ parameters.A 2)
    (layer : AtomLayer (M).data.layers.bounds) :
    (M).data.Definition320ClauseBAt (M).wellFormed layer ∧
      (M).data.Definition320ClauseDAt (M).wellFormed layer :=
  ⟨(M).toy_clauseB_of_exactF (candidate_exactF parameters hL m hcap₁ hcap₂ hterminal) layer,
    (M).toy_clauseD_of_exactF (candidate_exactF parameters hL m hcap₁ hcap₂ hterminal) layer⟩

/-- The initial-root condition uses the actual original bottom end and
links. Its H0 premise is empty for this candidate; no other line is constrained. -/
theorem candidate_initial_root_bottom_link_degree (line : (M).data.incidence.Line)
    (hline : (M).labels line ∈ initialLinkLabelSet M) :
    let bottom := (M).wellFormed.lineEndWellFormed.bottomEndOf line
    ((M).data.links.linksAtEnd bottom).card = 1 ∨
      ((M).data.links.linksAtEnd bottom).card = 2 := by
  rw [candidate_initialLinkLabelSet_empty] at hline
  exact (Finset.notMem_empty _ hline).elim

end
end Boltzmann.Molecule.ToyPathSequence
