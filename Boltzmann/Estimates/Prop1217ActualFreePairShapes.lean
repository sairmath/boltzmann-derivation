module

public import Boltzmann.Estimates.Prop1217ActualFreeBondShapes

/-!
# Produce actual free-branch ThirtyThreeA pieces

Both original pair atoms and their bond are lifted literally. The extra
Two test uses exactly the original deletion with the first pair atom
inserted into it, so the native state is the same state with that atom
erased. No fresh execution or assumed native paired shape is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual free branch has ThirtyThreeA exactly when the same
original decoded piece does, including its intermediate erase. -/
theorem q1217_actual_free_thirtyThreeA_iff
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ B : Finset F.incidence.Atom, B ⊆ V →
      (F.incidence.PieceIsThirtyThreeA V B ↔ M.PieceIsThirtyThreeA (Finset.univ \ D) (B.image decode)) := by
  intro M F atoms decode V B contained
  constructor
  · exact p1218_actual_free_thirtyThreeA data wf regular A D inside B contained
  · intro shape
    have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
    have liftPair (x y : M.Atom) (different : x ≠ y) (pair : B.image decode = {x, y}) :
        ∃ m ∈ B, ∃ n ∈ B, m ≠ n ∧ B = {m, n} ∧ decode m = x ∧ decode n = y := by
      have xMember : x ∈ B.image decode := by rw [pair]; simp
      have yMember : y ∈ B.image decode := by rw [pair]; simp
      obtain ⟨m, mMember, mDecoded⟩ := Finset.mem_image.mp xMember
      obtain ⟨n, nMember, nDecoded⟩ := Finset.mem_image.mp yMember
      refine ⟨m, mMember, n, nMember, ?_, ?_, mDecoded, nDecoded⟩
      · intro same
        exact different (mDecoded.symm.trans ((congrArg decode same).trans nDecoded))
      · apply Finset.image_injective injective
        rw [pair, Finset.image_insert, Finset.image_singleton, mDecoded, nDecoded]
    have nativeThirty : F.incidence.PieceIsThirtyThree V B := by
      obtain ⟨x, y, different, pair, bond, xDegree, yDegree⟩ := shape.1
      obtain ⟨m, mMember, n, nMember, nativeDifferent, nativePair, mDecoded, nDecoded⟩ :=
        liftPair x y different pair
      refine ⟨m, n, nativeDifferent, nativePair, ?_, ?_, ?_⟩
      · apply (q1217_actual_free_piece_bond_iff data wf A D inside B m n
          mMember nMember nativeDifferent).mpr
        change M.PieceBondBetween (Finset.univ \ D) (B.image decode) (decode m) (decode n)
        rwa [mDecoded, nDecoded]
      · have degree : F.incidence.pieceDegree V B m = M.pieceDegree (Finset.univ \ D) (B.image decode) (decode m) :=
          q1217_actual_free_piece_degree data wf regular A D inside B contained m mMember
        rw [mDecoded] at degree
        exact degree.trans xDegree
      · have degree : F.incidence.pieceDegree V B n = M.pieceDegree (Finset.univ \ D) (B.image decode) (decode n) :=
          q1217_actual_free_piece_degree data wf regular A D inside B contained n nMember
        rw [nDecoded] at degree
        exact degree.trans yDegree
    obtain ⟨x, y, different, pair, two⟩ := shape.2
    obtain ⟨m, mMember, n, nMember, nativeDifferent, nativePair, mDecoded, nDecoded⟩ :=
      liftPair x y different pair
    let deleted := insert (decode m) D
    have deletedInside : deleted ⊆ A :=
      Finset.insert_subset (of_decide_eq_true (atoms m).property) inside
    have nativeState : (Finset.univ.filter (fun b : F.incidence.Atom => decode b ∉ deleted)) = V.erase m := by
      ext b
      simp only [deleted, V, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or, Finset.mem_erase, injective.eq_iff]
    have originalState : Finset.univ \ deleted = (Finset.univ \ D).erase x := by
      ext b
      simp only [deleted, mDecoded, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
      tauto
    have surviving : ({n} : Finset F.incidence.Atom) ⊆
        Finset.univ.filter (fun b => decode b ∉ deleted) := by
      rw [nativeState]
      apply Finset.singleton_subset_iff.mpr
      exact Finset.mem_erase.mpr ⟨Ne.symm nativeDifferent, contained nMember⟩
    have originalTwo : M.PieceIsTwo (Finset.univ \ deleted) (({n} : Finset F.incidence.Atom).image decode) := by
      rw [originalState, Finset.image_singleton, nDecoded]
      exact ⟨y, rfl, two⟩
    have nativeTwo := (q1217_actual_free_singleton_shapes data wf regular A deleted deletedInside {n} surviving).1 originalTwo
    change F.incidence.PieceIsTwo (Finset.univ.filter (fun b => decode b ∉ deleted)) {n} at nativeTwo
    rw [nativeState] at nativeTwo
    obtain ⟨a, one, atAtom⟩ := nativeTwo
    have same : n = a := Finset.singleton_injective one
    subst a
    exact ⟨nativeThirty, m, n, nativeDifferent, nativePair, atAtom⟩

end Boltzmann.HardSphere
