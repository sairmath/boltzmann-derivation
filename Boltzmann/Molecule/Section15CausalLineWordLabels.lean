module

public import Boltzmann.Molecule.Section15CausalOpenGapGate
public import Boltzmann.HardSphere.Section15CausalCollisionCaps

/-!
# Exact physical labels on the original causal line word

Locked source: arXiv:2408.07818v3, Definitions 3.3, 3.7, 3.13 and
4.3, equation (4.2), printed pages 26--27, 29 and 35. An actual normalized
particle-line labeling relabels each ordered pair of the SAME finite word.
The graph isomorphism below uses exactly that vertex equivalence and keeps
every edge's original list position. Repeated pairs remain distinct edges.

Both source size readings, component membership and integer ranks are
transported by the proved graph-isomorphism gate theorem. Prefixes and
append operations commute with this actual pair map. The actual-history
client pulls back the original regular chronological word by the inverse
label map and proves its gate equivalence, without assuming a graph
cardinality coincidence, arbitrary word replacement or final cap bound.

No trajectory realization, layer oracle, physical coverage or agreement
with an unrelated prescribed flow is concluded. This is a carrier-exact
label bridge for the causal finite-history gate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} (labels : NormalizedLineLabeling M)

/-- The actual labeling on ordered distinct pairs, with its literal
inverse on both nominal line identities and physical particle labels. -/
def section15LinePairLabelEquiv :
    {pair : M.Line × M.Line // pair.1 ≠ pair.2} ≃
      {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2} where
  toFun pair := ⟨(labels pair.1.1, labels pair.1.2), labels.injective.ne pair.2⟩
  invFun pair :=
    ⟨(labels.symm pair.1.1, labels.symm pair.1.2), labels.symm.injective.ne pair.2⟩
  left_inv pair := by apply Subtype.ext; simp
  right_inv pair := by apply Subtype.ext; simp

/-- Relabel the SAME ordered word, preserving every event position. -/
def section15LineWordLabels
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    List {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2} :=
  word.map (section15LinePairLabelEquiv labels)

/-- Exact word length, used only to identify the original edge positions. -/
theorem section15LineWordLabels_length
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (section15LineWordLabels labels word).length = word.length := by
  simp [section15LineWordLabels]

/-- Reading the same position yields the same pair with its actual labels. -/
theorem section15LineWordLabels_get
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (index : Fin word.length) :
    (section15LineWordLabels labels word).get
        (Fin.cast (section15LineWordLabels_length labels word).symm index) =
      section15LinePairLabelEquiv labels (word.get index) := by
  simp [section15LineWordLabels, List.get_eq_getElem]

/-- The actual label map commutes with each literal strict prefix. -/
theorem section15LineWordLabels_take
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (length : ℕ) :
    section15LineWordLabels labels (word.take length) =
      (section15LineWordLabels labels word).take length := by
  simp [section15LineWordLabels]

/-- Appending original events commutes with the actual label map. -/
theorem section15LineWordLabels_append
    (first second : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    section15LineWordLabels labels (first ++ second) =
      section15LineWordLabels labels first ++ section15LineWordLabels labels second := by
  simp [section15LineWordLabels]

/-- Pull the SAME physical ordered word back to its nominal particle lines. -/
def section15PhysicalWordLines
    (word : List {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2}) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} :=
  word.map (section15LinePairLabelEquiv labels).symm

/-- Pullback followed by labeling recovers the entire original physical
word, including every position and each repeated pair. -/
theorem section15LineWordLabels_physicalWordLines
    (word : List {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2}) :
    section15LineWordLabels labels (section15PhysicalWordLines labels word) = word := by
  simp [section15LineWordLabels, section15PhysicalWordLines, List.map_map, Function.comp_def]

/-- Labeling followed by pullback recovers the entire original line word. -/
theorem section15PhysicalWordLines_lineWordLabels
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    section15PhysicalWordLines labels (section15LineWordLabels labels word) = word := by
  simp [section15LineWordLabels, section15PhysicalWordLines, List.map_map, Function.comp_def]

/-- The actual word-graph isomorphism: vertices are precisely the given
labels, and edges retain their original list positions under length casting. -/
def section15LineWordLabelGraphIso
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    FiniteUndirectedMultigraphIso (section15LineWordGraph word)
      (orderedPhysicalCollisionWordGraph (section15LineWordLabels labels word)) where
  vertexEquiv := labels
  edgeEquiv := finCongr (section15LineWordLabels_length labels word).symm
  endpoints_map index := by
    change Sym2.mk
        ((section15LineWordLabels labels word).get
          (Fin.cast (section15LineWordLabels_length labels word).symm index)).1.1
        ((section15LineWordLabels labels word).get
          (Fin.cast (section15LineWordLabels_length labels word).symm index)).1.2 =
      Sym2.map labels (Sym2.mk (word.get index).1.1 (word.get index).1.2)
    rw [section15LineWordLabels_get]
    rfl

/-- The vertex map is the ACTUAL supplied labeling, not a chosen bijection. -/
theorem section15LineWordLabelGraphIso_vertexEquiv
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (section15LineWordLabelGraphIso labels word).vertexEquiv = labels := rfl

/-- The edge map preserves the exact original event position. -/
theorem section15LineWordLabelGraphIso_edge_val
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (index : Fin word.length) :
    ((section15LineWordLabelGraphIso labels word).edgeEquiv index).val = index.val := rfl

/-- Both literal cap/rank readings agree at the two actually labeled
vertices, by component-level graph transport rather than total counts. -/
theorem section15LineWordPairEnabled_labels_iff
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (first second : M.Line) :
    section15LineWordPairEnabled reading Lambda Gamma word first second ↔
      Section15UnlayeredGraphGate
        (orderedPhysicalCollisionWordGraph (section15LineWordLabels labels word))
        reading Lambda Gamma (labels first) (labels second) :=
  section15UnlayeredGraphGate_iso_iff (section15LineWordLabelGraphIso labels word)
    reading Lambda Gamma first second

/-- The SAME original prefix under labeling computes exactly the physical
prefix gate; no terminal collision is inserted into the preceding word. -/
theorem section15LineWordPairEnabled_labels_take_iff
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (length : ℕ)
    (first second : M.Line) :
    section15LineWordPairEnabled reading Lambda Gamma (word.take length) first second ↔
      Section15UnlayeredGraphGate
        (orderedPhysicalCollisionWordGraph ((section15LineWordLabels labels word).take length))
        reading Lambda Gamma (labels first) (labels second) := by
  rw [section15LineWordPairEnabled_labels_iff labels,
    section15LineWordLabels_take labels word length]

/-- On a genuine regular history, pulling back its ORIGINAL strict-past
word gives the same original finite-history gate, with no word matching
or graph-invariant premise supplied. -/
theorem section15LineWordPairEnabled_actual_iff
    {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : M.Line) :
    section15LineWordPairEnabled reading Lambda Gamma
        (section15PhysicalWordLines labels regular.strictPastCollisionOrderedPairs) first second ↔
      regular.section15FiniteHistoryGate reading Lambda Gamma (labels first) (labels second) := by
  rw [section15LineWordPairEnabled_labels_iff labels,
    section15LineWordLabels_physicalWordLines]
  rfl

end

end Boltzmann.Molecule
