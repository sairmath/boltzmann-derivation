module

public import Boltzmann.Estimates.Prop1217ActualRefinedPairIdentity

/-!
# The exact original family of bad 33A pairs after actual refinement

The family is constructed by filtering the actual final component list.
Sound supplies disjointness; legal-cut lineage identifies each pair with
one original tally step, then the same free-output/prefix embedding maps it
back to the original physical source. The family cardinal equals the real
final bad-component count. No exception budget or strong degeneracy is
assumed or concluded from the mere negation of uniform goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section

/-- The remaining bad33A family belongs to the original physical source,
with exact count and faithful original-step identities after ANY actual
legal refinement. In particular the finite batch20 history is admissible. -/
theorem q1217_actual_refined_bad33A_original_pair_family
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (selection : Finset N.data.incidence.Atom) {d : ℕ}
    (D : (generalCutOutputData N.data N.wellFormed selection true).incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed selection true).incidence.proposition1217Tally)
    (whole : T.start = Finset.univ)
    (regular : (generalCutOutputData N.data N.wellFormed selection true).incidence.IsRegular)
    (gain : InitialGainSet (generalCutOutputData N.data N.wellFormed selection true))
    (ctx : GoodnessContext d (generalCutOutputData N.data N.wellFormed selection true).incidence)
    (history : OperationTree (generalCutOutputData N.data N.wellFormed selection true).incidence
      (Definition94Variables d (generalCutOutputData N.data N.wellFormed selection true).incidence))
    (branch : history.Branch) (legal : branch.Legal ⟨q1217TallyComponents T, ctx.restriction⟩) :
    let free := generalCutOutputData N.data N.wellFormed selection true
    let output := branch.run ⟨q1217TallyComponents T, ctx.restriction⟩
    let actualCtx : GoodnessContext d free.incidence := { ctx with restriction := output.restriction }
    let decode := fun atom : free.incidence.Atom => trace.retainedAtomEmbedding
      ((generalCutOutputAtomEquiv N.data N.wellFormed selection true atom).val)
    let bad := (Finset.univ : Finset (Fin output.molecule.length)).filter fun i =>
      (output.molecule[i.val]).IsThirtyThreeA ∧
        ¬ InitialGainGoodness.Component.IsGood gain actualCtx (output.molecule.take i.val)
          (output.molecule[i.val])
    ∃ pairs : Finset (Finset M.data.incidence.Atom),
      pairs.card = bad.card ∧
      (∀ pair ∈ pairs, pair.card = 2) ∧
      (∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) ∧
      (∀ pair, pair ∈ pairs ↔ ∃ i ∈ bad,
        pair = (output.molecule[i.val]).atoms.image decode) ∧
      (∀ i ∈ bad, ∃ sa ∈ T.steps,
        (output.molecule[i.val]).atoms = sa.2 ∧
        (output.molecule[i.val]).atoms.image decode = sa.2.image decode) := by
  intro free output actualCtx decode bad
  let pairs := bad.image fun i => (output.molecule[i.val]).atoms.image decode
  have sound : output.molecule.Sound :=
    (q1217_actual_history_sound D T whole).2 history branch ctx.restriction legal
  have injective : Function.Injective decode := by
    intro first second equal
    exact (generalCutOutputAtomEquiv N.data N.wellFormed selection true).injective
      (Subtype.ext (trace.retainedAtomEmbedding.injective equal))
  have two (i : Fin output.molecule.length) (member : i ∈ bad) :
      (output.molecule[i.val]).atoms.card = 2 := by
    obtain ⟨⟨n, n', different, atoms, _⟩, _⟩ := (Finset.mem_filter.mp member).2.1
    rw [atoms, Finset.card_pair different]
  have imageApart (i j : Fin output.molecule.length) (different : i ≠ j) :
      Disjoint ((output.molecule[i.val]).atoms.image decode)
        ((output.molecule[j.val]).atoms.image decode) := by
    rw [Finset.disjoint_left]
    intro atom inFirst inSecond
    obtain ⟨a, aMem, aEq⟩ := Finset.mem_image.mp inFirst
    obtain ⟨b, bMem, bEq⟩ := Finset.mem_image.mp inSecond
    have same := injective (aEq.trans bEq.symm)
    subst b
    exact Finset.disjoint_left.mp
      (sound.disjoint i.val j.val (fun h => different (Fin.ext h))
        (output.molecule[i.val]) (output.molecule[j.val])
        (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem j.isLt)) aMem bMem
  have pairInjective : Set.InjOn (fun i : Fin output.molecule.length =>
      (output.molecule[i.val]).atoms.image decode) bad := by
    intro i first j _second same
    change (output.molecule[i.val]).atoms.image decode =
      (output.molecule[j.val]).atoms.image decode at same
    by_contra different
    obtain ⟨a, belongs⟩ := Finset.card_pos.mp (by rw [two i first]; omega)
    have inFirst : decode a ∈ (output.molecule[i.val]).atoms.image decode :=
      Finset.mem_image_of_mem decode belongs
    have inSecond : decode a ∈ (output.molecule[j.val]).atoms.image decode := by
      rw [← same]
      exact inFirst
    exact Finset.disjoint_left.mp (imageApart i j different) inFirst inSecond
  refine ⟨pairs, Finset.card_image_of_injOn pairInjective, ?_, ?_, ?_, ?_⟩
  · intro pair member
    obtain ⟨i, inBad, rfl⟩ := Finset.mem_image.mp member
    exact (Finset.card_image_of_injective _ injective).trans (two i inBad)
  · intro first firstMem second secondMem different
    obtain ⟨i, _inBadI, rfl⟩ := Finset.mem_image.mp firstMem
    obtain ⟨j, _inBadJ, rfl⟩ := Finset.mem_image.mp secondMem
    exact imageApart i j (fun same => different (congrArg
      (fun k : Fin output.molecule.length => (output.molecule[k.val]).atoms.image decode) same))
  · intro pair
    constructor
    · intro member
      obtain ⟨i, inBad, same⟩ := Finset.mem_image.mp member
      exact ⟨i, inBad, same.symm⟩
    · rintro ⟨i, inBad, rfl⟩
      exact Finset.mem_image_of_mem _ inBad
  · intro i inBad
    obtain ⟨sa, inSteps, same, image, _card⟩ := q1217_actual_refined_pair_original_source
      M N trace selection T regular ctx.restriction history branch legal
      (output.molecule[i.val]) (List.getElem_mem i.isLt) (two i inBad)
    exact ⟨sa, inSteps, same, image⟩

end
end Boltzmann.HardSphere
