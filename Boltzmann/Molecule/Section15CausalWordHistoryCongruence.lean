module

public import Boltzmann.Molecule.Section15CausalWordGate
public import Mathlib.Data.List.Forall2

/-!
# Causal decisions preserve every event while forgetting pair orientation

Source: arXiv:2408.07818v3, Definitions 3.7, 3.13 and 4.3,
printed pages 27, 29 and 35. Two preceding words may choose opposite
ordered witnesses of the same unordered physical collision. Each original
event position and every repeated-pair multiplicity must still agree.
The explicit graph isomorphism below fixes particle lines and event
positions, and transports the actual component decisions through it.

Consequently all causal gap and future-word gates agree for such pasts.
Appending an actual matching unordered collision preserves this relation;
neither equality of ordered pairs nor an arbitrary permutation of event
times is assumed. These are representation lemmas, not word rigidity or
physical realization statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Boltzmann.Combinatorics

noncomputable section

/-- The same unordered pair at EACH original event position. -/
def Section15SameUnorderedLineWord {M : RawIncidence}
    (first second : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) : Prop :=
  List.Forall₂ (fun left right =>
    Sym2.mk left.1.1 left.1.2 = Sym2.mk right.1.1 right.1.2) first second

theorem section15SameUnorderedLineWord_refl {M : RawIncidence}
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    Section15SameUnorderedLineWord word word := by
  induction word with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons rfl ih

/-- Append precisely one matching original event, retaining its identity. -/
theorem section15SameUnorderedLineWord_append_event {M : RawIncidence}
    {first second : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}}
    (same : Section15SameUnorderedLineWord first second)
    (left right : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (event : Sym2.mk left.1.1 left.1.2 = Sym2.mk right.1.1 right.1.2) :
    Section15SameUnorderedLineWord (first ++ [left]) (second ++ [right]) :=
  List.rel_append same (List.Forall₂.cons event List.Forall₂.nil)

/-- The literal graph isomorphism has identity vertex map and identical
event positions under the proved equality of word lengths. -/
def section15UnorderedLineWordGraphIso {M : RawIncidence}
    {first second : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}}
    (same : Section15SameUnorderedLineWord first second) :
    FiniteUndirectedMultigraphIso (section15LineWordGraph first)
      (section15LineWordGraph second) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := finCongr same.length_eq
  endpoints_map index := by
    change Sym2.mk (second.get (Fin.cast same.length_eq index)).1.1
        (second.get (Fin.cast same.length_eq index)).1.2 =
      Sym2.map (Equiv.refl M.Line) (Sym2.mk (first.get index).1.1 (first.get index).1.2)
    rw [Sym2.map_mk]
    have rightIndex : Fin.cast same.length_eq index =
        (⟨index.val, same.length_eq ▸ index.isLt⟩ : Fin second.length) := Fin.ext rfl
    have leftIndex : (⟨index.val, index.isLt⟩ : Fin first.length) = index := Fin.ext rfl
    rw [rightIndex]
    exact (same.get index.isLt (same.length_eq ▸ index.isLt)).symm.trans
      (by rw [leftIndex]; rfl)

/-- The original component-size and rank decision is unchanged, for
either explicit source size reading and every original pair. -/
theorem section15LineWordPairEnabled_congr_past {M : RawIncidence}
    {firstPast secondPast : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}}
    (same : Section15SameUnorderedLineWord firstPast secondPast)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : M.Line) :
    section15LineWordPairEnabled reading Lambda Gamma firstPast first second ↔
      section15LineWordPairEnabled reading Lambda Gamma secondPast first second :=
  section15UnlayeredGraphGate_iso_iff (section15UnorderedLineWordGraphIso same)
    reading Lambda Gamma first second

theorem section15CausalOpenGapGate_congr_past {M : RawIncidence} {d : ℕ}
    {firstPast secondPast : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}}
    (same : Section15SameUnorderedLineWord firstPast secondPast)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (epsilon start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    section15CausalOpenGapGate reading Lambda Gamma firstPast epsilon start stop phases ↔
      section15CausalOpenGapGate reading Lambda Gamma secondPast epsilon start stop phases := by
  simp only [section15CausalOpenGapGate,
    section15LineWordPairEnabled_congr_past same reading Lambda Gamma]

/-- The same future word and original phases are admitted independently
of the orientation used for each already matched physical collision. -/
theorem section15CausalWordGate_congr_past {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (he : 0 < epsilon) (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    {firstPast secondPast : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}}
    (same : Section15SameUnorderedLineWord firstPast secondPast)
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    section15CausalWordGate he reading Lambda Gamma word firstPast start stop phases ↔
      section15CausalWordGate he reading Lambda Gamma word secondPast start stop phases := by
  induction word generalizing firstPast secondPast start phases with
  | nil => exact section15CausalOpenGapGate_congr_past same reading Lambda Gamma epsilon start stop phases
  | cons pair word ih =>
      simp only [section15CausalWordGate,
        section15LineWordPairEnabled_congr_past same reading Lambda Gamma,
        section15CausalOpenGapGate_congr_past same reading Lambda Gamma,
        ih (section15SameUnorderedLineWord_append_event same pair pair rfl)]

end

end Boltzmann.Molecule
