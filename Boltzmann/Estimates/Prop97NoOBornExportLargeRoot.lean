module

public import Boltzmann.Estimates.Prop97C12ErrorFinaleExport
public import Boltzmann.Estimates.Prop97NoOBornExportBase

/-!
# The no-O-born trace export: the large-root UP word

Locked arXiv:2408.07818v3: Proposition 9.7 (printed pp. 84–85), Proposition
12.3 (the large-root branch) and the end of Section 13.5 (the `F^err` finale,
part (a), printed p. 169).

The large-root UP word deletes nothing (`largeRootWord`: the identity deletion
prefix on its single original branch), so no deletion creates an empty end.
Twins, in the namespace `Proposition97Qualified.NoOBorn`, of

* `c12_largeRoot_output_export` (both families of a qualified member), and
* `errorFinale_normalizedOutput_export` (part (a) of the `F^err` finale),

with the same proofs and the trace conjunct
`∀ β, (output.word.trace β).SplicesNoEmptyEnd` added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified.NoOBorn

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97ErrorFinale Boltzmann.HardSphere.Proposition97LargeRoot

noncomputable section

/-- **The large-root Output with the lower no-weak export and no O-born empty
end**: the UP word has no `{33B}` component and deletes nothing. -/
theorem c12_largeRoot_output_export (constants : CombinationConstants) {d : ℕ}
    (hbase : 2 ≤ constants.caseBase)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {source : InitialGainMolecule} (member : QualifiedMember parameters family source)
    (hlarge : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ))
    {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : QualifiedSourceInput source family d epsilon) :
    ∃ output : Output constants.toConstants input,
      Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output ∧
        ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
  obtain ⟨bounded, qual⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  have noB : ∀ leaf : Leaf (largeRootWord (d := d) input.full epsilon P),
      ∀ X ∈ outputMolecule (largeRootWord (d := d) input.full epsilon P) leaf,
        ¬ X.IsThirtyThreeB := by
    intro leaf X member
    rw [qualified_outputMolecule input.full P leaf] at member
    exact c12_not_thirtyThreeB_of_shape
      (source.molecule.data.incidence.largeRoot_upRunPieces_shape
        source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
        (source.molecule.data.incidence.isRegular_of_isFull input.full)
        source.molecule.wellFormed.atomsHaveTwoTopPorts
        source.molecule.wellFormed.atomsHaveTwoBottomPorts qual.noTwoOvSegments
        (source.molecule.data.incidence.largeRoot_noCTopFixedEnd_of_isFull input.full)
        P.run.run X member)
  have traces : ∀ β, ((largeRootWord (d := d) input.full epsilon P).trace β).SplicesNoEmptyEnd :=
    fun _ => ODeletionPrefix.splicesNoEmptyEnd_done _ _
  cases family with
  | regular =>
      have hF : source.ExactIsFRepresentative parameters := bounded
      have hlinks : RegularLinkQualification source := qual.regularLinks
      let output : Output constants.toConstants input :=
        { word := largeRootWord (d := d) input.full epsilon P
          legal := fun leaf => largeRootWord_legal input.full P leaf
          leafCount := qualified_leafCount constants.toConstants hbase hlog input P
          classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
          paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
          estimate := fun leaf => by
            obtain ⟨hb, hcount⟩ := qualified_regular_count source hF input qual.noTwoOvSegments
              hlinks.atMostTwo P leaf
            exact largeRoot_nineFiftyOne_regular_of_count input.dimension constants.cTwelve_pos
              hthirteen hlarge hb hcount }
      exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output noB, traces⟩
  | error =>
      have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
      have hstar := largeRoot_cTwelve_le_cStar_mul_cThirteen constants.cTwelve_pos
        constants.cStar_one hthirteen
      let output : Output constants.toConstants input :=
        { word := largeRootWord (d := d) input.full epsilon P
          legal := fun leaf => largeRootWord_legal input.full P leaf
          leafCount := qualified_leafCount constants.toConstants hbase hlog input P
          classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
          paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
          estimate := fun leaf => by
            have hb := qualified_error_count source hE input P leaf
            exact largeRoot_nineFiftyOne_error_of_count input.dimension constants.cTwelve_pos
              constants.cThirteen_pos hstar hlarge hb }
      exact ⟨output, c12_lowerNoWeakExport_of_noThirtyThreeB output noB, traces⟩

/-- **Part (a) on a normalized `F^err` candidate, with the export and no O-born
empty end**: the UP word of the large root has no `{33B}` component and deletes
nothing. -/
theorem errorFinale_normalizedOutput_export (constants : Constants)
    (hbase : 2 ≤ constants.caseBase) {parameters : MoleculeData.Definition320Parameters}
    {source : InitialGainMolecule} (member : Proposition97NormalizedError.Member parameters source)
    (hsmall : (source.definition71Rho : ℝ) ≤
      constants.cStar * constants.cThirteen * (rootCard source : ℝ))
    {d : ℕ} {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : Proposition97NormalizedError.SourceInput source d epsilon) :
    ∃ output : Proposition97NormalizedError.Output constants input,
      NormalizedErrorLowerNoWeakExport output ∧
        ∀ β, (output.word.trace β).SplicesNoEmptyEnd := by
  obtain ⟨⟨bounded, qual⟩, _links⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
  have hd : 1 ≤ d := le_trans (by norm_num) input.dimension
  have noB : ∀ leaf : Leaf (largeRootWord (d := d) input.full epsilon P),
      ∀ X ∈ outputMolecule (largeRootWord (d := d) input.full epsilon P) leaf,
        ¬ X.IsThirtyThreeB := by
    intro leaf X piece
    rw [qualified_outputMolecule input.full P leaf] at piece
    exact c12_not_thirtyThreeB_of_shape
      (source.molecule.data.incidence.largeRoot_upRunPieces_shape
        source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
        (source.molecule.data.incidence.isRegular_of_isFull input.full)
        source.molecule.wellFormed.atomsHaveTwoTopPorts
        source.molecule.wellFormed.atomsHaveTwoBottomPorts qual.noTwoOvSegments
        (source.molecule.data.incidence.largeRoot_noCTopFixedEnd_of_isFull input.full)
        P.run.run X piece)
  have traces : ∀ β, ((largeRootWord (d := d) input.full epsilon P).trace β).SplicesNoEmptyEnd :=
    fun _ => ODeletionPrefix.splicesNoEmptyEnd_done _ _
  let output : Proposition97NormalizedError.Output constants input :=
    { word := largeRootWord (d := d) input.full epsilon P
      legal := fun leaf => largeRootWord_legal input.full P leaf
      leafCount := qualified_leafCount constants hbase hlog input.toQualifiedSourceInput P
      classified := fun leaf =>
        qualified_classified input.toQualifiedSourceInput qual.noTwoOvSegments P leaf
      paidOnce := fun leaf => qualified_gainPaidOnce input.toQualifiedSourceInput P leaf
      estimate := fun leaf =>
        errorFinale_nineFiftyOne_of_count hd constants.cThirteen_pos hsmall
          (qualified_error_count source hE input.toQualifiedSourceInput P leaf) }
  exact ⟨output, normalizedErrorLowerNoWeakExport_of_noThirtyThreeB output noB, traces⟩

end

end Boltzmann.HardSphere.Proposition97Qualified.NoOBorn
