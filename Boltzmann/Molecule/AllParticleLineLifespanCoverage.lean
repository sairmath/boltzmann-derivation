module

public import Boltzmann.Molecule.LayerLineAggregation

/-!
# All-particle-line lifespan coverage

Definition 3.1, printed pages 25--26, calls `[ell1[p] : ell2[p]]` the
lifespan of a particle line, while Table 3 on printed page 189 identifies it
with the time layers in which that particle is present.  Proposition 10.4(5),
printed pages 96--97, later uses explicitly that every particle line occurs
in at least one physical layer.  The local wording of Definition 3.1 does not
separately print `ell1[p] <= ell2[p]` for an atom-free line.

This module therefore records the all-line condition as a named boundary
instead of silently strengthening `LayerData.WellFormed`.  It quantifies over
the complete raw particle-line carrier, proves an exact equivalence between
endpoint order and occurrence in some physical layer, and derives the other
two line-occurrence assertions in Proposition 10.4(5) from the already stored
atom lifespan law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

namespace LayerData

variable {M : RawIncidence}

/-- Every raw particle-line identity has a nonempty physical lifespan.

Unlike `HasOrderedLifespans`, this quantifies over atom-free lines as well as
atom-bearing lines. -/
def AllParticleLinesHaveNonemptyLifespan (data : LayerData M) : Prop :=
  ∀ line : M.Line,
    (data.finishLayer line).Contains (data.startLayer line)

/-- A fixed particle line occurs in some physical layer exactly when its
finish endpoint contains its start layer. -/
theorem exists_lineOccursAt_iff_finishLayer_contains_startLayer
    (data : LayerData M) (line : M.Line) :
    (∃ layer : AtomLayer data.bounds, data.LineOccursAt line layer) ↔
      (data.finishLayer line).Contains (data.startLayer line) := by
  constructor
  · rintro ⟨layer, hstart, hfinish⟩
    rw [FinishLayer.contains_iff_le_endpointIndex] at hfinish ⊢
    exact hstart.trans hfinish
  · intro hcontains
    exact ⟨data.startLayer line, le_rfl, hcontains⟩

/-- Occurrence coverage is exactly the all-line nonempty-lifespan boundary,
with the complete line carrier retained on both sides. -/
theorem allParticleLinesHaveNonemptyLifespan_iff
    (data : LayerData M) :
    data.AllParticleLinesHaveNonemptyLifespan ↔
      ∀ line : M.Line,
        ∃ layer : AtomLayer data.bounds, data.LineOccursAt line layer := by
  constructor
  · intro hcoverage line
    exact
      (data.exists_lineOccursAt_iff_finishLayer_contains_startLayer line).mpr
        (hcoverage line)
  · intro hoccurs line
    exact
      (data.exists_lineOccursAt_iff_finishLayer_contains_startLayer line).mp
        (hoccurs line)

/-- A one-point physical interval automatically gives every particle line a
nonempty lifespan.  This is why Definition 3.20's single-layer `T` predicate
does not need an additional coverage field. -/
theorem allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi
    (data : LayerData M)
    (hbounds : data.bounds.ellLo = data.bounds.ellHi) :
    data.AllParticleLinesHaveNonemptyLifespan := by
  intro line
  cases hfinish : data.finishLayer line with
  | rootSentinel => trivial
  | physical finish =>
      change (data.startLayer line).1 ≤ finish.1
      have hstartUpper := AtomLayer.le_upper (data.startLayer line)
      have hfinishLower := AtomLayer.lower_le finish
      omega

/-- Proposition 10.4(5), second sentence: a line containing an atom occurs
in that atom's physical layer. -/
theorem lineOccursAt_atomLayer_of_atomOnLine
    (data : LayerData M) (h : data.WellFormed)
    {atom : M.Atom} {line : M.Line}
    (hon : M.AtomOnLine atom line) :
    data.LineOccursAt line (data.atomLayer atom) :=
  h.atomsWithinLifespans hon

/-- Proposition 10.4(5), third sentence: if one line contains atoms in two
ordered layers, it occurs in every physical layer between those two literal
atom layers, inclusively. -/
theorem lineOccursAt_of_between_atomLayers
    (data : LayerData M) (h : data.WellFormed)
    {first second : M.Atom} {line : M.Line}
    (hfirst : M.AtomOnLine first line)
    (hsecond : M.AtomOnLine second line)
    (layer : AtomLayer data.bounds)
    (hfirst_le : (data.atomLayer first).1 ≤ layer.1)
    (hle_second : layer.1 ≤ (data.atomLayer second).1) :
    data.LineOccursAt line layer := by
  have hfirstSpan := h.atomsWithinLifespans hfirst
  have hsecondSpan := h.atomsWithinLifespans hsecond
  refine ⟨hfirstSpan.1.trans hfirst_le, ?_⟩
  apply (FinishLayer.contains_iff_le_endpointIndex
    (data.finishLayer line) layer).mpr
  exact hle_second.trans
    ((FinishLayer.contains_iff_le_endpointIndex
      (data.finishLayer line) (data.atomLayer second)).mp hsecondSpan.2)

/-- All-line occurrence covers the complete raw line finset by the union of
the literal Definition-3.18 layer carriers. -/
theorem lineFinset_subset_biUnion_linesOccurringAt_of_allParticleLines
    (data : LayerData M)
    (hcoverage : data.AllParticleLinesHaveNonemptyLifespan) :
    M.lineFinset ⊆ Finset.univ.biUnion data.linesOccurringAt := by
  classical
  intro line _
  obtain ⟨layer, hoccurs⟩ :=
    (data.allParticleLinesHaveNonemptyLifespan_iff.mp hcoverage) line
  exact Finset.mem_biUnion.mpr
    ⟨layer, Finset.mem_univ _, (data.mem_linesOccurringAt layer line).mpr hoccurs⟩

/-- Under all-line coverage, the complete raw line finset is exactly the
union of the literal Definition-3.18 layer carriers.  The union is not
asserted disjoint: one line may occur in several consecutive layers. -/
theorem lineFinset_eq_biUnion_linesOccurringAt_of_allParticleLines
    (data : LayerData M)
    (hcoverage : data.AllParticleLinesHaveNonemptyLifespan) :
    M.lineFinset = Finset.univ.biUnion data.linesOccurringAt := by
  apply Finset.Subset.antisymm
  · exact
      data.lineFinset_subset_biUnion_linesOccurringAt_of_allParticleLines
        hcoverage
  · intro line _
    exact M.mem_lineFinset line

/-- With the named all-line boundary, the raw line count is bounded by the
sum of the complete per-layer occurring-line counts, with no invisible-line
remainder. -/
theorem lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
    (data : LayerData M)
    (hcoverage : data.AllParticleLinesHaveNonemptyLifespan) :
    M.lineCount ≤
      ∑ layer : AtomLayer data.bounds, (data.linesOccurringAt layer).card := by
  classical
  calc
    M.lineCount = M.lineFinset.card := (M.card_lineFinset).symm
    _ = (Finset.univ.biUnion data.linesOccurringAt).card := congrArg Finset.card
      (data.lineFinset_eq_biUnion_linesOccurringAt_of_allParticleLines
        hcoverage)
    _ ≤ ∑ layer : AtomLayer data.bounds,
        (data.linesOccurringAt layer).card := Finset.card_biUnion_le

end LayerData

end Boltzmann.Molecule
