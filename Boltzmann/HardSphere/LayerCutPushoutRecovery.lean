module

public import Boltzmann.HardSphere.LayerCutTaggedOccurrences

/-!
# Exact interface quotient and inherited kernel of the actual cut sequence

The actual label-preserving adjacent matching is proved to join exactly
the consecutive occurrences of one original raw line. This identifies
the two directed generators before taking their equivalence closures.
The resulting explicit quotient equivalence, followed by the original
source-exact all-line lifespan coverage, recovers every original raw line.
Original label injectivity then proves the FULL inherited-label kernel
for this actual cut sequence; it is not assumed for arbitrary sequences.

Source: Definitions 3.1, 3.18 and 3.20, pages 25--26 and 31--32, and
the literal interface preceding (5.88), pages 57--58. This is line-carrier
recovery, not full incidence reassembly or coarse class descent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- The genuine adjacent label matching is exactly an adjacent physical
occurrence step on the same original raw line, in BOTH directions. -/
theorem layerCutInterfaceStep_iff_occurrenceStep
    (first second : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    Equation588TaggedLineInterfaceStep
        (layerCutExactRegularSequence parameters ell M representative) first second ↔
      M.data.AdjacentLayerOccurrenceStep
        (layerCutTaggedLineEquivOccurrence parameters ell M representative first)
        (layerCutTaggedLineEquivOccurrence parameters ell M representative second) := by
  let sequence := layerCutExactRegularSequence parameters ell M representative
  let bridge := layerCutTaggedLineEquivOccurrence parameters ell M representative
  have labelsSame (left right : Equation588TaggedLine sequence)
      (same : (bridge left).2.1 = (bridge right).2.1) :
      equation588TaggedLineLabel sequence left = equation588TaggedLineLabel sequence right := by
    rw [layerCutTaggedLineEquivOccurrence_label,
      layerCutTaggedLineEquivOccurrence_label]
    exact congrArg M.labels same
  constructor
  · intro step
    refine ⟨?_, ?_⟩
    · apply M.labels.injective
      exact (layerCutTaggedLineEquivOccurrence_label
        parameters ell M representative first).symm.trans
        (step.label_eq.trans (layerCutTaggedLineEquivOccurrence_label
          parameters ell M representative second))
    · rcases step with ⟨current, next, successor, root, rfl, rfl⟩
      exact successor
  · intro step
    rcases first with ⟨current, firstLine⟩
    rcases second with ⟨next, secondLine⟩
    have successor : current.1 + 1 = next.1 := step.2
    let currentLayer := layerCutSourcePhysicalLayer parameters ell M representative current
    let nextLayer := layerCutSourcePhysicalLayer parameters ell M representative next
    let originalFirst := (M.data.layerCutLineEquivIdentity currentLayer).symm firstLine
    let originalSecond := (M.data.layerCutLineEquivIdentity nextLayer).symm secondLine
    have same : originalFirst.1 = originalSecond.1 := step.1
    have currentOccurs : M.data.layers.LineOccursAt originalFirst.1 currentLayer :=
      (M.data.layers.mem_linesOccurringAt currentLayer originalFirst.1).mp originalFirst.2
    have nextOccurs : M.data.layers.LineOccursAt originalFirst.1 nextLayer := by
      rw [same]
      exact (M.data.layers.mem_linesOccurringAt nextLayer originalSecond.1).mp originalSecond.2
    have crossing : M.data.layers.LineCrossesAt originalFirst.1 currentLayer :=
      (M.data.lineCrossesAt_iff_occursAt_and_occursAt_next currentLayer nextLayer
        successor originalFirst.1).mpr ⟨currentOccurs, nextOccurs⟩
    have root : (sequence.pieces current).1.data.layers.IsRootLine firstLine := by
      have named := (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed currentLayer
        (M.data.layerCutInitialLinkCount currentLayer) originalFirst).mpr crossing
      change (sequence.pieces current).1.data.layers.IsRootLine
        (M.data.layerCutLineEquivIdentity currentLayer
          ((M.data.layerCutLineEquivIdentity currentLayer).symm firstLine)) at named
      rwa [Equiv.apply_symm_apply] at named
    have matching :
        (sequence.interfaceLineEquiv current next successor ⟨firstLine, root⟩).1 = secondLine := by
      apply (sequence.pieces next).1.labels.injective
      exact (sequence.interfaceLineEquiv_label current next successor ⟨firstLine, root⟩).trans
        (labelsSame ⟨current, firstLine⟩ ⟨next, secondLine⟩ same)
    refine ⟨current, next, successor, ⟨firstLine, root⟩, rfl, ?_⟩
    exact Sigma.ext rfl (heq_of_eq matching.symm)

private theorem cutEqvGen_map {source target : Type*}
    {sourceRelation : source → source → Prop} {targetRelation : target → target → Prop}
    (map : source → target)
    (preserves : ∀ first second, sourceRelation first second → targetRelation (map first) (map second))
    {first second : source} (connected : Relation.EqvGen sourceRelation first second) :
    Relation.EqvGen targetRelation (map first) (map second) := by
  induction connected with
  | rel first second adjacent => exact Relation.EqvGen.rel _ _ (preserves first second adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ firstIH secondIH => exact Relation.EqvGen.trans _ _ _ firstIH secondIH

/-- The entire actual interface equivalence closure is exactly the
original occurrence closure, with all intermediate occurrences retained. -/
theorem layerCutInterfaceEqvGen_iff_occurrenceEqvGen
    (first second : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    Relation.EqvGen
        (Equation588TaggedLineInterfaceStep
          (layerCutExactRegularSequence parameters ell M representative)) first second ↔
      Relation.EqvGen (M.data.AdjacentLayerOccurrenceStep)
        (layerCutTaggedLineEquivOccurrence parameters ell M representative first)
        (layerCutTaggedLineEquivOccurrence parameters ell M representative second) := by
  let bridge := layerCutTaggedLineEquivOccurrence parameters ell M representative
  constructor
  · exact cutEqvGen_map bridge
      (fun left right => (layerCutInterfaceStep_iff_occurrenceStep
        parameters ell M representative left right).mp)
  · intro connected
    have reflects : ∀ left right, M.data.AdjacentLayerOccurrenceStep left right →
        Equation588TaggedLineInterfaceStep
          (layerCutExactRegularSequence parameters ell M representative)
          (bridge.symm left) (bridge.symm right) := by
      intro left right adjacent
      apply (layerCutInterfaceStep_iff_occurrenceStep parameters ell M representative _ _).mpr
      simpa only [bridge, Equiv.apply_symm_apply] using adjacent
    have result := cutEqvGen_map bridge.symm reflects connected
    simpa only [bridge, Equiv.symm_apply_apply] using result

/-- Explicit equivalence of the actual interface pushout and the complete
original adjacent-occurrence quotient; no extra gluing rule is introduced. -/
def layerCutPushoutLineEquivOccurrenceQuotient :
    Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative) ≃
      M.data.LayerOccurrenceQuotient :=
  Quotient.congr (layerCutTaggedLineEquivOccurrence parameters ell M representative)
    (layerCutInterfaceEqvGen_iff_occurrenceEqvGen parameters ell M representative)

/-- The quotient equivalence maps every actual tagged representative to
its own original occurrence class. -/
@[simp] theorem layerCutPushoutLineEquivOccurrenceQuotient_mk
    (line : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    layerCutPushoutLineEquivOccurrenceQuotient parameters ell M representative
        (equation588PushoutLineMk
          (layerCutExactRegularSequence parameters ell M representative) line) =
      M.data.layerOccurrenceMk
        (layerCutTaggedLineEquivOccurrence parameters ell M representative line) := rfl

/-- The actual cut-sequence pushout recovers ALL original raw lines.
The supplied source-exact representative itself supplies the needed lifespan coverage. -/
def layerCutPushoutLineEquivOriginalLine :
    Equation588PushoutLine (layerCutExactRegularSequence parameters ell M representative) ≃
      M.data.incidence.Line :=
  (layerCutPushoutLineEquivOccurrenceQuotient parameters ell M representative).trans
    (M.data.layerOccurrenceQuotientEquivLine representative.allParticleLinesHaveNonemptyLifespan)

/-- Every tagged line recovers its exact original raw owner, not its label. -/
@[simp] theorem layerCutPushoutLineEquivOriginalLine_mk
    (line : Equation588TaggedLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    layerCutPushoutLineEquivOriginalLine parameters ell M representative
        (equation588PushoutLineMk
          (layerCutExactRegularSequence parameters ell M representative) line) =
      (layerCutTaggedLineEquivOccurrence parameters ell M representative line).2.1 := rfl

/-- The FULL inherited-label kernel holds for this actual source-derived
cut sequence, proved from original label injection and exact occurrence connectivity. -/
theorem layerCutExactRegularSequence_inheritedLabelKernelExact :
    Equation588InheritedLabelKernelExact
      (layerCutExactRegularSequence parameters ell M representative) := by
  intro first second sameLabel
  apply (layerCutInterfaceEqvGen_iff_occurrenceEqvGen
    parameters ell M representative first second).mpr
  apply (M.data.layerOccurrenceEqvGen_iff_sameLine _ _).mpr
  apply M.labels.injective
  exact (layerCutTaggedLineEquivOccurrence_label
    parameters ell M representative first).symm.trans
    (sameLabel.trans (layerCutTaggedLineEquivOccurrence_label
      parameters ell M representative second))

end

end Boltzmann.HardSphere
