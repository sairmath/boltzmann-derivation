module

public import Boltzmann.Molecule.ExactDefinition320

/-!
# Exact adjacent-layer occurrence connectivity

Source: the full particle-line carrier and physical lifespans in
Definition 3.1, printed pages 25--26, the literal layer-line carrier in
Definition 3.18, and the same-line merge before (5.88), printed pages
57--58, of the locked arXiv:2408.07818v3 paper.

An occurrence retains its actual physical layer and actual raw particle
line in that layer. One directed step preserves that line and increases
the physical layer index by exactly one. The full generated equivalence
identifies exactly occurrences of the same raw line. Interval induction
uses the two GIVEN occurrences to derive every intermediate occurrence.

No all-particle lifespan coverage, molecule well-formedness, atom witness,
labeling, kernel, sequence, or desired quotient equivalence is assumed.
Atom-free occurring lines are retained. A line occurring in no layer
has no element of this occurrence carrier; no coverage of such lines is
claimed by the relation theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The exact dependent carrier of physical-layer particle occurrences. -/
abbrev LayerOccurrence (data : MoleculeData) :=
  Σ layer : AtomLayer data.layers.bounds, data.ExactLayerLine layer

/-- One literal adjacent-layer step along the same actual raw line. -/
def AdjacentLayerOccurrenceStep (data : MoleculeData)
    (first second : data.LayerOccurrence) : Prop :=
  first.2.1 = second.2.1 ∧ first.1.1 + 1 = second.1.1

/-- The exact lifespan interval contains every physical layer between
two given occurrences of the same raw line. -/
theorem layerOccurrence_mem_linesOccurringAt_of_between
    (data : MoleculeData) (first second : data.LayerOccurrence)
    (sameLine : first.2.1 = second.2.1)
    (layer : AtomLayer data.layers.bounds)
    (lower : first.1.1 ≤ layer.1) (upper : layer.1 ≤ second.1.1) :
    first.2.1 ∈ data.layers.linesOccurringAt layer := by
  have firstSpan := (data.layers.lineOccursAt_iff_endpointIndex first.2.1 first.1).mp
    ((data.layers.mem_linesOccurringAt first.1 first.2.1).mp first.2.2)
  have secondSpan := (data.layers.lineOccursAt_iff_endpointIndex second.2.1 second.1).mp
    ((data.layers.mem_linesOccurringAt second.1 second.2.1).mp second.2.2)
  apply (data.layers.mem_linesOccurringAt layer first.2.1).mpr
  apply (data.layers.lineOccursAt_iff_endpointIndex first.2.1 layer).mpr
  constructor
  · exact firstSpan.1.trans lower
  · rw [sameLine]
    exact upper.trans secondSpan.2

/-- The full equivalence closure of actual adjacent physical-layer
steps identifies exactly the occurrences with the same raw-line identity. -/
theorem layerOccurrenceEqvGen_iff_sameLine
    (data : MoleculeData) (first second : data.LayerOccurrence) :
    Relation.EqvGen (AdjacentLayerOccurrenceStep data) first second ↔
      first.2.1 = second.2.1 := by
  constructor
  · intro related
    induction related with
    | rel _ _ step => exact step.1
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond
  · intro sameLine
    have ordered : ∀ (distance : ℕ) (lower upper : data.LayerOccurrence),
        lower.1.1 ≤ upper.1.1 →
        upper.1.1 - lower.1.1 = distance →
        lower.2.1 = upper.2.1 →
        Relation.EqvGen (AdjacentLayerOccurrenceStep data) lower upper := by
      intro distance
      induction distance with
      | zero =>
          intro lower upper layerLe difference lineEqual
          have layerEqual : lower.1 = upper.1 := Subtype.ext (by omega)
          have occurrenceEqual : lower = upper := by
            rcases lower with ⟨lowerLayer, lowerLine⟩
            rcases upper with ⟨upperLayer, upperLine⟩
            dsimp only at layerEqual lineEqual
            subst upperLayer
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext lineEqual))
          subst upper
          exact Relation.EqvGen.refl _
      | succ distance ih =>
          intro lower upper layerLe difference lineEqual
          have strict : lower.1.1 < upper.1.1 := by omega
          let nextLayer : AtomLayer data.layers.bounds :=
            ⟨lower.1.1 + 1, Finset.mem_Icc.mpr
              ⟨(AtomLayer.lower_le lower.1).trans (Nat.le_succ _),
                (Nat.succ_le_iff.mpr strict).trans (AtomLayer.le_upper upper.1)⟩⟩
          have nextMember : lower.2.1 ∈ data.layers.linesOccurringAt nextLayer :=
            layerOccurrence_mem_linesOccurringAt_of_between data
              lower upper lineEqual nextLayer (Nat.le_succ _)
              (Nat.succ_le_iff.mpr strict)
          let middle : data.LayerOccurrence := ⟨nextLayer, ⟨lower.2.1, nextMember⟩⟩
          apply Relation.EqvGen.trans _ middle _
          · exact Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩
          · apply ih middle upper
            · exact Nat.succ_le_iff.mpr strict
            · change upper.1.1 - (lower.1.1 + 1) = distance
              omega
            · exact lineEqual
    rcases Nat.le_total first.1.1 second.1.1 with increasing | decreasing
    · exact ordered _ first second increasing rfl sameLine
    · exact Relation.EqvGen.symm _ _
        (ordered _ second first decreasing rfl sameLine.symm)

end

end Boltzmann.Molecule.MoleculeData
