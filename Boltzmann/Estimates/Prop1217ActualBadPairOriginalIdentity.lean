module

public import Boltzmann.Estimates.Prop1217ActualNearBadThirtyThreeCount
public import Boltzmann.Molecule.ActualODeletionPrefixReaders

/-!
# Original identities of the actual bad 33A output pairs

Transport the atoms of the actual free-output tally through the literal
cut-output atom equivalence and the actual O-deletion prefix embedding.
The resulting finite family consists of pairwise disjoint two-element
subsets of the original source molecule. Its cardinal is exactly the
bad count in the actual factor bound, not an assumed exceptional budget.

Primitivity, strong degeneracy and the original Reduction 1 budget are
not claimed here; they must be proved for the relevant subfamily.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section

private theorem distinct_pieces_disjoint {M : RawIncidence}
    (T : M.proposition1217Tally) {sa sb : Finset M.Atom × Finset M.Atom}
    (first : sa ∈ T.steps) (second : sb ∈ T.steps) (different : sa ≠ sb) :
    Disjoint sa.2 sb.2 := by
  rcases q1217_tally_steps_compare T first second different with
    ⟨_order, apart⟩ | ⟨_order, apart⟩
  · exact apart.mono_right (T.piece_subset sb second)
  · exact (apart.mono_right (T.piece_subset sa first)).symm

/-- The original-source bad-pair family is produced by the actual cut
and prefix maps. No original-pair identification or disjointness is an input. -/
theorem q1217_actual_bad33A_original_pair_family
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (selection : Finset N.data.incidence.Atom) {d : ℕ}
    (D : N.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed selection true).incidence.proposition1217Tally) :
    let free := generalCutOutputData N.data N.wellFormed selection true
    let decode := fun atom : free.incidence.Atom =>
      trace.retainedAtomEmbedding ((generalCutOutputAtomEquiv N.data N.wellFormed selection true atom).val)
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed selection true D
    let actual := q1217_actual_tally_splittingData nativeD T
    let bad := fun sa : Finset free.incidence.Atom × Finset free.incidence.Atom =>
      free.incidence.PieceIsThirtyThreeA sa.1 sa.2 ∧ ¬ free.incidence.IsGoodPiece sa.1 sa.2 actual
    ∃ pairs : Finset (Finset M.data.incidence.Atom),
      pairs.card = T.steps.countP (fun sa => decide (bad sa)) ∧
      (∀ pair ∈ pairs, pair.card = 2) ∧
      (∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) ∧
      (∀ pair, pair ∈ pairs ↔ ∃ sa ∈ T.steps, bad sa ∧ pair = sa.2.image decode) := by
  intro free decode nativeD actual bad
  let selected := T.steps.filter (fun sa => decide (bad sa))
  let pairs := selected.toFinset.image (fun sa => sa.2.image decode)
  have injective : Function.Injective decode := by
    intro first second same
    exact (generalCutOutputAtomEquiv N.data N.wellFormed selection true).injective
      (Subtype.ext (trace.retainedAtomEmbedding.injective same))
  have selectedMember {sa : Finset free.incidence.Atom × Finset free.incidence.Atom}
      (member : sa ∈ selected.toFinset) : sa ∈ T.steps ∧ bad sa := by
    simpa only [selected, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using member
  have imageApart {sa sb : Finset free.incidence.Atom × Finset free.incidence.Atom}
      (first : sa ∈ selected.toFinset) (second : sb ∈ selected.toFinset) (different : sa ≠ sb) :
      Disjoint (sa.2.image decode) (sb.2.image decode) := by
    rw [Finset.disjoint_left]
    intro atom inFirst inSecond
    obtain ⟨a, aMem, eqA⟩ := Finset.mem_image.mp inFirst
    obtain ⟨b, bMem, eqB⟩ := Finset.mem_image.mp inSecond
    have same := injective (eqA.trans eqB.symm)
    subst b
    exact Finset.disjoint_left.mp
      (distinct_pieces_disjoint T (selectedMember first).1 (selectedMember second).1 different) aMem bMem
  have imageInjective : Set.InjOn (fun sa : Finset free.incidence.Atom × Finset free.incidence.Atom =>
      sa.2.image decode) selected.toFinset := by
    intro sa first sb second same
    by_contra different
    obtain ⟨a, aMem⟩ := proposition1217_pieceIsElementary_nonempty
      (T.elementary sa (selectedMember first).1)
    have inFirst : decode a ∈ sa.2.image decode := Finset.mem_image_of_mem decode aMem
    have inSecond : decode a ∈ sb.2.image decode := by
      change sa.2.image decode = sb.2.image decode at same
      rw [← same]
      exact inFirst
    exact Finset.disjoint_left.mp (imageApart first second different) inFirst inSecond
  refine ⟨pairs, ?_, ?_, ?_, ?_⟩
  · change (selected.toFinset.image (fun sa => sa.2.image decode)).card = _
    rw [Finset.card_image_of_injOn imageInjective,
      List.toFinset_card_of_nodup (T.steps_nodup.filter _)]
    exact List.countP_eq_length_filter.symm
  · intro pair member
    obtain ⟨sa, inSelected, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨n, n', different, same, _rest⟩ := (selectedMember inSelected).2.1.1
    rw [Finset.card_image_of_injective _ injective, same, Finset.card_pair different]
  · intro first firstMem second secondMem different
    obtain ⟨sa, saMem, rfl⟩ := Finset.mem_image.mp firstMem
    obtain ⟨sb, sbMem, rfl⟩ := Finset.mem_image.mp secondMem
    exact imageApart saMem sbMem (fun same => different (congrArg (fun x => x.2.image decode) same))
  · intro pair
    constructor
    · intro member
      obtain ⟨sa, inSelected, same⟩ := Finset.mem_image.mp member
      exact ⟨sa, (selectedMember inSelected).1, (selectedMember inSelected).2, same.symm⟩
    · rintro ⟨sa, inSteps, isBad, rfl⟩
      apply Finset.mem_image_of_mem
      simpa only [selected, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] using And.intro inSteps isBad

end
end Boltzmann.HardSphere
