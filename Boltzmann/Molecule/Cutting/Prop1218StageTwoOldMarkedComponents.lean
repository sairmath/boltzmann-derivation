module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoGoodComponents

/-!
# Old marked components after removing their good closure

Fix the old state `S`, lower carrier `L`, region `A`, and old degree-three
carrier `G`. The good classes are classes of the original restricted
ov-component quotient, not individual marked atoms. Every other old class
has a representative outside the good closure `B`.

For any smaller state `T`, its restricted components on `G \ B` map back
to old components on `G`: a surviving ov-adjacency is an old adjacency.
Together with the good classes, these components surject onto all old
classes. This proves the required counting direction even when deleting
segments splits an old class. No old/new component bijection is assumed.

This finite quotient statement does not assert that `G \ B` survives in
`T`, or that it is the entire final marked carrier. Those are separate
facts of the actual single-component suffix. No execution, forest, or
numerical certificate is an input here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Good old classes and components of the remaining old marked carrier
in a smaller state cover all old marked classes. State restriction can
split classes, so the conclusion is the corresponding counting bound. -/
theorem p1218_goodClosure_oldComponentNumber_le
    {S T L A : Finset M.Atom} (hTS : T ⊆ S) :
    M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S L) ≤
      (M.proposition1218StageTwoGoodComponents S L A).card +
        M.proposition1218OvComponentNumber T
          (M.proposition1218StageTwoDegreeThree S L \
            M.proposition1218StageTwoGoodClosure S L A) := by
  classical
  let G := M.proposition1218StageTwoDegreeThree S L
  let B := M.proposition1218StageTwoGoodClosure S L A
  let K := G \ B
  let good := M.proposition1218StageTwoGoodComponents S L A
  have toG : K ⊆ G := Finset.sdiff_subset
  have stateLift {a b : M.AtomIn K}
      (path : M.proposition1218SameOvComponentWithin T K a b) :
      M.proposition1218SameOvComponentWithin S K a b := by
    induction path with
    | rel _ _ adjacent =>
        rcases adjacent with forward | backward
        · exact Relation.EqvGen.rel _ _ (Or.inl (p1218_ovParentIn_mono hTS forward))
        · exact Relation.EqvGen.rel _ _ (Or.inr (p1218_ovParentIn_mono hTS backward))
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let lift : M.proposition1218OvComponent T K → M.proposition1218OvComponent S G :=
    Quotient.map (fun a => ⟨a.1, toG a.2⟩)
      (fun _ _ path => M.proposition1218_sameOvComponentWithin_mono S toG
        (stateLift path))
  let cover : ↥good ⊕ M.proposition1218OvComponent T K →
      M.proposition1218OvComponent S G := Sum.elim Subtype.val lift
  have surjective : Function.Surjective cover := by
    intro component
    obtain ⟨g, rfl⟩ := Quotient.exists_rep component
    by_cases member : M.proposition1218AtomOvComponent S G g ∈ good
    · exact ⟨Sum.inl ⟨_, member⟩, rfl⟩
    · have notRemoved : g.1 ∉ B := by
        intro removed
        apply member
        apply (p1218_goodComponents_iff_goodHull g).mpr
        change g.1 ∈ A ∪ M.proposition1218StageTwoGoodHull S L A at removed
        rcases Finset.mem_union.mp removed with inside | hull
        · exact p1218_goodSeed_subset_hull S L A
            ((p1218_mem_goodSeed S L A g.1).mpr ⟨g.2, Or.inl inside⟩)
        · exact hull
      exact ⟨Sum.inr (M.proposition1218AtomOvComponent T K
        ⟨g.1, Finset.mem_sdiff.mpr ⟨g.2, notRemoved⟩⟩), rfl⟩
  have goodCard : Nat.card ↥good = good.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe good
  have bound := Nat.card_le_card_of_surjective cover surjective
  simpa only [Nat.card_sum, goodCard, proposition1218OvComponentNumber,
    G, B, K, good] using bound

end Boltzmann.Molecule.RawIncidence
