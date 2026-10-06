module

public import Boltzmann.HardSphere.LayerCutAllEmptyEdgeRecovery
public import Boltzmann.HardSphere.LayerCutCandidateLinkRecovery
public import Boltzmann.HardSphere.Equation588CandidateRawIncidence

/-!
# Complete actual candidate empty-edge recovery

A surviving literal edge cannot be empty: its actual piece path would
make its source owner atom-free and hence its bottom end empty, contrary
to the defining nonempty occurrence. Compression slots are bonds. Thus
the complete empty-form slot carrier is exactly the all-empty branch.
The explicit finite edge naming transports this to every actual candidate
empty edge. For actual cuts the complete original empty-edge equivalence
then preserves original raw owners and literal all-empty slot names.

Source: Definition 3.1(1b),(2), printed pages 25--27, and the all-empty
branch of (5.87)--(5.88), pages 57--58. No full edge isomorphism, port
kernel, original atom-free exclusion or count comparison is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem survivingTaggedEdge_not_empty
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {H : Finset ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge : Equation588SurvivingTaggedEdge sequence) :
    equation588TaggedEdgeForm sequence edge.1 ≠ .emptyEnd := by
  intro empty
  rcases edge with ⟨⟨k, edge⟩, survives⟩
  let piece := (sequence.pieces k).1
  have noAtom := originalEmptyEdge_owner_atomFree piece.data.incidence
    piece.wellFormed.linePathWellFormed ⟨edge, empty⟩
  exact survives.1
    (((equation588_formsEmptyParticleLinePath_iff_atomFree piece.data.incidence
      piece.wellFormed.linePathWellFormed (piece.data.incidence.lineOfEdge edge)).mpr noAtom).1)

/-- Only the literal all-empty branch has empty form; the complete slot
carrier, not merely the ports of a slot, is classified here. -/
theorem equation588GlobalEdgeSlot_empty_iff_allEmpty
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {H : Finset ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (slot : Equation588GlobalEdgeSlot sequence) :
    equation588GlobalEdgeSlotForm sequence slot = .emptyEnd ↔
      ∃ line : Equation588AllEmptyPushoutLine sequence, slot = Sum.inr (Sum.inr line) := by
  constructor
  · intro empty
    rcases slot with source | bond | line
    · exact False.elim (survivingTaggedEdge_not_empty sequence source empty)
    · exact False.elim (EdgeForm.noConfusion empty)
    · exact ⟨line, rfl⟩
  · rintro ⟨line, rfl⟩
    rfl

/-- The entire all-empty owner carrier is equivalent to every actual
empty-form mathematical slot, with its literal double-sum insertion. -/
def equation588AllEmptyLineEquivEmptySlot
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {H : Finset ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    Equation588AllEmptyPushoutLine sequence ≃
      {slot : Equation588GlobalEdgeSlot sequence // equation588GlobalEdgeSlotForm sequence slot = .emptyEnd} := by
  refine Equiv.ofBijective (fun line => ⟨Sum.inr (Sum.inr line), rfl⟩) ⟨?_, ?_⟩
  · intro first second same
    exact Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val same))
  · intro slot
    obtain ⟨line, same⟩ := (equation588GlobalEdgeSlot_empty_iff_allEmpty sequence slot.1).mp slot.2
    exact ⟨line, Subtype.ext same.symm⟩

/-- Every actual candidate raw empty edge corresponds to exactly one
all-empty owner through the explicit finite edge representation bridge. -/
def equation588CandidateEmptyEdgeEquivAllEmptyLine
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {H : Finset ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    {edge : (equation588CandidateRawIncidence sequence).Edge //
      (equation588CandidateRawIncidence sequence).edgeForm edge = .emptyEnd} ≃
        Equation588AllEmptyPushoutLine sequence :=
  ((equation588AllEmptyLineEquivEmptySlot sequence).trans
    ((equation588GlobalEdgeSlotEquivIdentity sequence).subtypeEquiv fun slot => by
      rw [equation588CandidateRawIncidence_edgeForm_naming])).symm

/-- The inverse is exactly the committed raw name of the all-empty slot. -/
@[simp] theorem equation588CandidateEmptyEdgeEquivAllEmptyLine_symm_val
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {H : Finset ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588AllEmptyPushoutLine sequence) :
    ((equation588CandidateEmptyEdgeEquivAllEmptyLine sequence).symm line).1 =
      equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inr (Sum.inr line)) := rfl

/-- The complete raw empty-edge equivalence preserves the actual raw
owner, through the existing full pushout-line naming equivalence. -/
theorem equation588CandidateEmptyEdgeEquivAllEmptyLine_owner
    {parameters : Proposition325Parameters} {ell : PositiveCumulantLayerIndex parameters.L}
    {H : Finset ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge : {edge : (equation588CandidateRawIncidence sequence).Edge //
      (equation588CandidateRawIncidence sequence).edgeForm edge = .emptyEnd}) :
    (equation588CandidateRawIncidence sequence).lineOfEdge edge.1 =
      equation588PushoutLineEquivIdentity sequence
        (equation588CandidateEmptyEdgeEquivAllEmptyLine sequence edge).1 := by
  obtain ⟨line, rfl⟩ := (equation588CandidateEmptyEdgeEquivAllEmptyLine sequence).symm.surjective edge
  rw [Equiv.apply_symm_apply, equation588CandidateEmptyEdgeEquivAllEmptyLine_symm_val,
    equation588CandidateRawIncidence_lineOfEdge_naming, equation588GlobalEdgeSlotOwner_allEmpty]

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- ALL actual cut-candidate empty edges recover ALL original empty edges,
not an equal-cardinality surrogate or a chosen proper subcarrier. -/
def layerCutCandidateEmptyEdgeEquivOriginal :
    {edge : (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).Edge //
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).edgeForm edge = .emptyEnd} ≃
      {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd} :=
  (equation588CandidateEmptyEdgeEquivAllEmptyLine
    (layerCutExactRegularSequence parameters ell M representative)).trans
      (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative)

/-- On the literal all-empty raw slot, recovery is exactly the proved
original unique-empty-end name of that same owner. -/
@[simp] theorem layerCutCandidateEmptyEdgeEquivOriginal_allEmpty
    (line : Equation588AllEmptyPushoutLine (layerCutExactRegularSequence parameters ell M representative)) :
    (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative
      ((equation588CandidateEmptyEdgeEquivAllEmptyLine
        (layerCutExactRegularSequence parameters ell M representative)).symm line)).1 =
      (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative line).1 := by
  change (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative
    ((equation588CandidateEmptyEdgeEquivAllEmptyLine _)
      ((equation588CandidateEmptyEdgeEquivAllEmptyLine _).symm line))).1 = _
  rw [Equiv.apply_symm_apply]

/-- Recovery commutes with the complete actual candidate-to-original raw
line map, retaining owner identity also on the zero-port edge branch. -/
theorem layerCutCandidateEmptyEdgeEquivOriginal_owner
    (edge : {edge : (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).Edge //
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).edgeForm edge = .emptyEnd}) :
    M.data.incidence.lineOfEdge
        (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative edge).1 =
      layerCutCandidateRawLineEquiv parameters ell M representative
        ((equation588CandidateRawIncidence
          (layerCutExactRegularSequence parameters ell M representative)).lineOfEdge edge.1) := by
  change M.data.incidence.lineOfEdge
    (layerCutAllEmptyLineEquivOriginalEmptyEdge parameters ell M representative
      (equation588CandidateEmptyEdgeEquivAllEmptyLine _ edge)).1 = _
  rw [layerCutAllEmptyLineEquivOriginalEmptyEdge_owner,
    equation588CandidateEmptyEdgeEquivAllEmptyLine_owner]
  change _ = layerCutPushoutLineEquivOriginalLine parameters ell M representative
    ((equation588PushoutLineEquivIdentity _).symm (equation588PushoutLineEquivIdentity _ _))
  rw [Equiv.symm_apply_apply]

/-- The recovered original edge has its actual empty-end form. -/
@[simp] theorem layerCutCandidateEmptyEdgeEquivOriginal_form
    (edge : {edge : (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).Edge //
      (equation588CandidateRawIncidence
        (layerCutExactRegularSequence parameters ell M representative)).edgeForm edge = .emptyEnd}) :
    M.data.incidence.edgeForm
      (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative edge).1 = .emptyEnd :=
  (layerCutCandidateEmptyEdgeEquivOriginal parameters ell M representative edge).2

end

end Boltzmann.HardSphere
