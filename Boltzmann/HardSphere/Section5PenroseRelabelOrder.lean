module

public import Boltzmann.HardSphere.Definition537PossibleOverlapRelabelEquiv

/-!
# The original physical overlap order inside one rooted component

Source: Proposition 5.10, proof part 4, pages 46--47, and Footnote 8.
The condition below concerns labels in one actual rooted component of F,
not all labels in the base C-molecule. The original possible-overlap map
is retained, including its orientation swap away from those components.
The comparison reads the original four-coordinate physical key.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

variable {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
  (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N)
  (F : Finset (Definition510PossibleOverlap base))

/-- Label order is required only inside each retained rooted F-component.
Different components and the discarded part have no mutual order constraint. -/
def Definition510RootedComponentLabelOrderPreserving : Prop :=
  ∀ (root : Definition510Root s) (first second : base.1.data.incidence.Line),
    base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed first ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root →
    base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed second ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root →
    definition510BaseLineLabeling base first < definition510BaseLineLabeling base second →
      sigma (definition510BaseLineLabeling base first) <
        sigma (definition510BaseLineLabeling base second)

private theorem internal_overlap_lines (root : Definition510Root s)
    (overlap : Definition510PossibleOverlap base)
    (internal : (definition510RootedTruncatedPenroseData base s_le_N).EdgeInternalTo
      ((definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root) overlap) :
    base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
        (base.1.data.incidence.lineOfEdge overlap.firstEdge) ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root ∧
    base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
        (base.1.data.incidence.lineOfEdge overlap.secondEdge) ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root := by
  obtain ⟨first, firstMem, second, secondMem, joins⟩ := internal
  have allEndpoints : ∀ cluster ∈ definition510PossibleOverlapEndpoints base overlap,
      cluster ∈ (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root := by
    intro cluster member
    change definition510PossibleOverlapEndpoints base overlap = Sym2.mk first second at joins
    rw [joins, Sym2.mem_iff] at member
    rcases member with rfl | rfl
    · exact firstMem
    · exact secondMem
  simpa only [definition510BaseClusterOfEdge_eq_clusterOfLine] using
    And.intro (allEndpoints _ (Sym2.mem_mk_left _ _))
      (allEndpoints _ (Sym2.mem_mk_right _ _))

variable (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (preserving : Definition510RootedComponentLabelOrderPreserving (sigma := sigma) base s_le_N F)

include preserving

private theorem label_lt_iff (root : Definition510Root s)
    (first second : base.1.data.incidence.Line)
    (firstMem : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed first ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root)
    (secondMem : base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed second ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root) :
    sigma (definition510BaseLineLabeling base first) < sigma (definition510BaseLineLabeling base second) ↔
      definition510BaseLineLabeling base first < definition510BaseLineLabeling base second := by
  constructor
  · intro less
    rcases lt_trichotomy (definition510BaseLineLabeling base first)
        (definition510BaseLineLabeling base second) with h | h | h
    · exact h
    · exact False.elim ((ne_of_lt less) (congrArg sigma h))
    · exact False.elim ((not_lt_of_gt (preserving root second first secondMem firstMem h)) less)
  · exact preserving root first second firstMem secondMem

/-- Internal original overlaps retain their actual two edges under the
original canonical reorientation map; no global label monotonicity is used. -/
theorem definition510PossibleOverlapRelabel_edges_of_componentOrder
    (root : Definition510Root s) (overlap : Definition510PossibleOverlap base)
    (internal : (definition510RootedTruncatedPenroseData base s_le_N).EdgeInternalTo
      ((definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root) overlap) :
    (definition510PossibleOverlapRelabelEquiv admissible base overlap).firstEdge = overlap.firstEdge ∧
      (definition510PossibleOverlapRelabelEquiv admissible base overlap).secondEdge = overlap.secondEdge := by
  have lines := internal_overlap_lines base s_le_N F root overlap internal
  have increasing := preserving root _ _ lines.1 lines.2 overlap.1.2
  have pair := definition57CanonicalPairReorient_val_pos overlap.1 increasing
  exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩

/-- The physical lexicographic comparison is preserved and reflected for
two possible overlaps internal to the SAME original rooted F-component.
Both edge-position coordinates are the original unchanged positions. -/
theorem definition510PossibleOverlapRelabel_lt_iff_of_componentOrder
    (root : Definition510Root s) (first second : Definition510PossibleOverlap base)
    (firstInternal : (definition510RootedTruncatedPenroseData base s_le_N).EdgeInternalTo
      ((definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root) first)
    (secondInternal : (definition510RootedTruncatedPenroseData base s_le_N).EdgeInternalTo
      ((definition510RootedTruncatedPenroseData base s_le_N).rootComponentVertices F root) second) :
    definition510PossibleOverlapRelabelEquiv admissible base first <
        definition510PossibleOverlapRelabelEquiv admissible base second ↔ first < second := by
  have firstEdges := definition510PossibleOverlapRelabel_edges_of_componentOrder
    base s_le_N F admissible preserving root first firstInternal
  have secondEdges := definition510PossibleOverlapRelabel_edges_of_componentOrder
    base s_le_N F admissible preserving root second secondInternal
  have firstLines := internal_overlap_lines base s_le_N F root first firstInternal
  have secondLines := internal_overlap_lines base s_le_N F root second secondInternal
  rw [definition510PossibleOverlap_lt_iff_key_lt, definition510PossibleOverlap_lt_iff_key_lt]
  unfold definition510PossibleOverlapOrderKey
  rw [firstEdges.1, firstEdges.2, secondEdges.1, secondEdges.2]
  change
    toLex (sigma (definition510BaseLineLabeling base (base.1.data.incidence.lineOfEdge first.firstEdge)),
      toLex (sigma (definition510BaseLineLabeling base (base.1.data.incidence.lineOfEdge first.secondEdge)),
        toLex (base.1.wellFormed.linePathWellFormed.edgePosition first.firstEdge,
          base.1.wellFormed.linePathWellFormed.edgePosition first.secondEdge))) <
    toLex (sigma (definition510BaseLineLabeling base (base.1.data.incidence.lineOfEdge second.firstEdge)),
      toLex (sigma (definition510BaseLineLabeling base (base.1.data.incidence.lineOfEdge second.secondEdge)),
        toLex (base.1.wellFormed.linePathWellFormed.edgePosition second.firstEdge,
          base.1.wellFormed.linePathWellFormed.edgePosition second.secondEdge))) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex, sigma.injective.eq_iff,
    label_lt_iff base s_le_N F preserving root _ _ firstLines.1 secondLines.1,
    label_lt_iff base s_le_N F preserving root _ _ firstLines.2 secondLines.2]

end

end Boltzmann.HardSphere
