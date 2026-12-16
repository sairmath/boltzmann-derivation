module

public import Boltzmann.Molecule.Cutting.ToyPathIsolated
public import Boltzmann.HardSphere.Equation588Definition57RootEmptyNonimplication

/-!
# The existing isolated free piece at one physical layer

The raw atom, port, edge, and line identities are exactly those of
`ToyPathIsolated.piece`. Only the layer data is specialized to the existing
singleton bounds constructor. Both lines finish at the root sentinel.

The labels are `offset + 1` and `offset + 2`, assigned by the actual original
line indices 3 and 4. Injectivity and both label witnesses are proved through
the existing source-line equivalence; no equicardinal identification is used.
This file supplies ordinary well-formed one-layer data, not exact F-membership.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathIsolated

open Boltzmann.HardSphere ToyLayerChainFixture

noncomputable section

/-- One physical layer on the unchanged, already constructed free piece. -/
def singleLayerLayers (k : ℕ) : LayerData piece where
  bounds := equation588RootedEmptyLineBounds k
  atomLayer _ := (equation588RootedEmptyLineBounds k).bottom
  startLayer _ := (equation588RootedEmptyLineBounds k).bottom
  finishLayer _ := .rootSentinel

theorem singleLayerLayers_wellFormed (k : ℕ) : (singleLayerLayers k).WellFormed := by
  constructor
  · intro _ _ _
    exact le_rfl
  · intro _ _ _
    exact ⟨le_rfl, trivial⟩

/-- Both original retained lines remain roots at the chosen single layer. -/
theorem singleLayerLayers_all_roots (k : ℕ) (line : piece.Line) :
    (singleLayerLayers k).IsRootLine line := rfl

/-- Reuse the same raw piece and its literal empty initial-link carrier. -/
abbrev singleLayerData (k : ℕ) : MoleculeData where
  incidence := piece
  layers := singleLayerLayers k
  links := data.links

theorem singleLayerData_wellFormed (k : ℕ) : (singleLayerData k).WellFormed :=
  ⟨linePath, twoTopPorts, twoBottomPorts, acyclic, singleLayerLayers_wellFormed k,
    ⟨fun first => Fin.elim0 first.val, fun link => Fin.elim0 link.val,
      fun link => Fin.elim0 link.val⟩⟩

/-- Positive labels computed from the retained original line indices. -/
def singleLayerLabels (offset : ℕ) : LineLabeling piece ℕ where
  toEmbedding :=
    ⟨fun line => offset + (((raw 2).toyFreeLineEquiv atoms line).1.val.val - 2), by
      intro first second heq
      apply (raw 2).toyFreeLine_injective atoms
      apply Identity.equivFin.injective
      apply Fin.ext
      have hfirst := line_source first
      have hsecond := line_source second
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfirst hsecond
      rcases hfirst with hfirst | hfirst <;>
        rcases hsecond with hsecond | hsecond <;>
        simp only [hfirst, hsecond] at heq ⊢ <;> norm_num at heq⟩

@[simp] theorem singleLayerLabels_apply (offset : ℕ) (line : piece.Line) :
    singleLayerLabels offset line =
      offset + (((raw 2).toyFreeLineEquiv atoms line).1.val.val - 2) := rfl

/-- Both displayed labels occur because both original source lines are retained. -/
theorem singleLayerLabels_labelSet (offset : ℕ) :
    (singleLayerLabels offset).labelSet = {offset + 1, offset + 2} := by
  ext label
  rw [(singleLayerLabels offset).mem_labelSet]
  constructor
  · rintro ⟨line, rfl⟩
    have hline := line_source line
    simp only [Finset.mem_insert, Finset.mem_singleton] at hline
    rcases hline with hline | hline <;>
      simp [singleLayerLabels_apply, hline]
  · intro hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl
    · have hmem : (⟨3⟩ : (raw 2).Line) ∈ (raw 2).toyFreePieceLines atoms := by
        rw [source_lines]
        simp
      let line := (raw 2).toyFreeLineEquiv atoms |>.symm ⟨⟨3⟩, hmem⟩
      refine ⟨line, ?_⟩
      simp [singleLayerLabels_apply, line]
    · have hmem : (⟨4⟩ : (raw 2).Line) ∈ (raw 2).toyFreePieceLines atoms := by
        rw [source_lines]
        simp
      let line := (raw 2).toyFreeLineEquiv atoms |>.symm ⟨⟨4⟩, hmem⟩
      refine ⟨line, ?_⟩
      simp [singleLayerLabels_apply, line]

/-- Every label is a root label, with the same two literal positive values. -/
theorem singleLayerLabels_rootLabelSet (k offset : ℕ) :
    (singleLayerLabels offset).rootLabelSet (singleLayerLayers k) =
      {offset + 1, offset + 2} := by
  rw [← singleLayerLabels_labelSet offset]
  ext label
  rw [(singleLayerLabels offset).mem_rootLabelSet,
    (singleLayerLabels offset).mem_labelSet]
  exact ⟨fun ⟨line, _, hline⟩ => ⟨line, hline⟩,
    fun ⟨line, hline⟩ => ⟨line, singleLayerLayers_all_roots k line, hline⟩⟩

/-- The same existing incidence with single-layer data and explicit labels. -/
def singleLayerMolecule (k offset : ℕ) : LabeledMolecule where
  data := singleLayerData k
  wellFormed := singleLayerData_wellFormed k
  labels := singleLayerLabels offset

/-- The ordinary Definition-5.7 one-layer carrier; positivity is explicit. -/
def oneLayer (k : ℕ) (hk : 1 ≤ k) (offset : ℕ) :
    Definition57OneLayerMolecule k where
  molecule := singleLayerMolecule k offset
  layer_positive := hk
  lowestLayer_eq := rfl
  highestLayer_eq := rfl

end

end Boltzmann.Molecule.ToyPathIsolated
