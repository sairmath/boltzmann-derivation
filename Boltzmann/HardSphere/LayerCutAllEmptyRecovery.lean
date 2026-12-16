module

public import Boltzmann.HardSphere.LayerCutOccurrenceFibers
public import Boltzmann.HardSphere.LayerCutEmptyOccurrences

/-!
# All-empty actual pushout lines are exactly original atom-free lines

The complete owner-occurrence fiber permits construction of the actual
occurrence at EVERY original incident atom's physical layer. Thus all
actual occurrences are empty exactly when the recovered original raw
line has no atom. The proof keeps every occurring layer and never infers
pointwise emptiness from a total atom count. Restricting the full line
equivalence then recovers the entire all-empty line carrier.

Source: Definitions 3.1 and 3.18, printed pages 25--27 and 31, and the
all-empty branch of the layer merge preceding (5.88), pages 57--58.
No nonempty-line, no-empty-piece, edge-count or reassembly premise is used.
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

/-- Every actual occurrence of an owner is empty iff its recovered
original particle line is truly atom-free. The reverse coverage of all
physical occurrences is supplied by the complete owner-fiber equivalence. -/
theorem layerCut_allOccurrencesEmpty_iff_atomFree
    (owner : Equation588PushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    Equation588PushoutLineAllOccurrencesEmpty
        (layerCutExactRegularSequence parameters ell M representative) owner ↔
      ¬ ∃ atom : M.data.incidence.Atom, M.data.incidence.AtomOnLine atom
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner) := by
  constructor
  · intro allEmpty
    rintro ⟨atom, onLine⟩
    let layer := M.data.layers.atomLayer atom
    let line := M.data.exactLayerLineOfAtomOnLine M.wellFormed layer atom rfl
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative owner) onLine
    let sourceOccurrence : {occurrence : M.data.LayerOccurrence // occurrence.2.1 =
        layerCutPushoutLineEquivOriginalLine parameters ell M representative owner} :=
      ⟨⟨layer, line⟩, rfl⟩
    let occurrence := (layerCutOwnerOccurrenceEquiv parameters ell M representative owner).symm
      sourceOccurrence
    have mapped :
        layerCutTaggedLineEquivOccurrence parameters ell M representative occurrence.1 =
          sourceOccurrence.1 :=
      congrArg Subtype.val ((layerCutOwnerOccurrenceEquiv
        parameters ell M representative owner).apply_symm_apply sourceOccurrence)
    have noAtom := (layerCutOccurrence_empty_iff parameters ell M representative occurrence).mp
      (allEmpty occurrence)
    rw [mapped] at noAtom
    exact noAtom ⟨atom, (M.data.layers.mem_atomsAt layer atom).mpr rfl, onLine⟩
  · intro noAtom occurrence
    apply (layerCutOccurrence_empty_iff parameters ell M representative occurrence).mpr
    rintro ⟨atom, _, onLine⟩
    apply noAtom
    refine ⟨atom, ?_⟩
    rwa [layerCutOwnerOccurrenceEquiv_rawLine parameters ell M representative owner occurrence]
      at onLine

/-- The entire all-empty pushout-line carrier is equivalent to all
original atom-free raw lines, not an equal-cardinality replacement. -/
def layerCutAllEmptyLineEquivOriginalAtomFreeLine :
    Equation588AllEmptyPushoutLine
        (layerCutExactRegularSequence parameters ell M representative) ≃
      {line : M.data.incidence.Line //
        ¬ ∃ atom : M.data.incidence.Atom, M.data.incidence.AtomOnLine atom line} :=
  (layerCutPushoutLineEquivOriginalLine parameters ell M representative).subtypeEquiv
    (layerCut_allOccurrencesEmpty_iff_atomFree parameters ell M representative)

/-- Restricting the all-empty branch preserves the full recovered raw owner. -/
@[simp] theorem layerCutAllEmptyLineEquivOriginalAtomFreeLine_val
    (line : Equation588AllEmptyPushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    (layerCutAllEmptyLineEquivOriginalAtomFreeLine parameters ell M representative line).1 =
      layerCutPushoutLineEquivOriginalLine parameters ell M representative line.1 := rfl

/-- The recovered original owner has its own genuine empty end; no
literal empty occurrence is substituted for an original edge identity. -/
theorem layerCutAllEmptyLine_originalBottomEnd_empty
    (line : Equation588AllEmptyPushoutLine
      (layerCutExactRegularSequence parameters ell M representative)) :
    M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf
        (layerCutPushoutLineEquivOriginalLine parameters ell M representative line.1)).1 =
      .emptyEnd :=
  ((equation588_formsEmptyParticleLinePath_iff_atomFree M.data.incidence
    M.wellFormed.linePathWellFormed _).mpr
      ((layerCut_allOccurrencesEmpty_iff_atomFree parameters ell M representative line.1).mp
        line.2)).1

end

end Boltzmann.HardSphere
