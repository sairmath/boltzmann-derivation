module

public import Boltzmann.Estimates.Prop1217Remark102FreeReplaySingletons
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOriginalGoodCount

/-!
# The real Remark 10.2 count survives the same whole replay

The none-band tally contains no 33B or 44 pieces. Singleton witnesses use
literal phases and generated chronological history; original Reduction 1
handles 33A. Count the actual mapped prefix inside the same complete whole
tally, with arbitrary remaining steps and without changing original links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Every actual none-band good step remains good in its literal whole
prefix. The inequality is between actual List.countP values. -/
theorem q1217_actual_free_remark102_goodCount
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ V →
        data.incidence.PieceIsThirtyThreeA V B → data.incidence.IsGoodPiece V B D) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let nativeBase := p1218_actual_output_splittingData data wf A true D
    ∀ (nativeT : free.incidence.proposition1217Tally)
      (T : data.incidence.proposition1217Tally)
      (tail : List (Finset data.incidence.Atom × Finset data.incidence.Atom)),
      nativeT.thirtyThreeBCount = 0 → nativeT.fortyFourCount = 0 →
      T.steps = nativeT.steps.map
        (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ++ tail →
      ∀ (links : free.incidence.Edge → free.incidence.Edge → Prop)
        (originalLinks : data.incidence.Edge → data.incidence.Edge → Prop),
        (∀ p q : free.incidence.Port,
          links (free.incidence.portEdge p) (free.incidence.portEdge q) →
          originalLinks
            (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true p).val)
            (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true q).val)) →
        q1217Remark102GoodCount nativeBase nativeT links ≤ q1217Remark102GoodCount D T originalLinks := by
  intro free atoms decode nativeBase nativeT T tail noB no44 steps links originalLinks linkReads
  unfold q1217Remark102GoodCount
  rw [steps, List.countP_append, List.countP_map]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  apply List.countP_mono_left
  intro sa recorded counted
  have good := of_decide_eq_true counted
  let E := A \ sa.1.image decode
  have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E)) = sa.1 := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  apply decide_eq_true
  change q1217Remark102IsGoodPiece data.incidence (Finset.univ \ E) (sa.2.image decode)
    (q1217_actual_tally_splittingData D T) originalLinks
  rcases good with three | pairA | pairB | fortyFour | four
  · apply Or.inl
    have transported := q1217_actual_free_remark102_goodThree data wf regular A E Finset.sdiff_subset
      convex D nativeT T tail steps links originalLinks linkReads sa.2
    rw [state] at transported
    exact transported three
  · have originalA := p1218_actual_free_thirtyThreeA data wf regular A E Finset.sdiff_subset sa.2
    rw [state] at originalA
    have shape := originalA (nativeT.piece_subset sa recorded) pairA.1
    have contained : sa.2.image decode ⊆ Finset.univ \ E := by
      intro a member
      obtain ⟨b, inPiece, rfl⟩ := Finset.mem_image.mp member
      have alive : b ∈ Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ E) :=
        state.symm ▸ nativeT.piece_subset sa recorded inPiece
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp alive).2⟩
    have originalGood := reductionOne _ (Finset.subset_univ _) _ contained shape
    have physical : data.incidence.GoodThirtyThreeA (Finset.univ \ E) (sa.2.image decode) D := by
      by_contra absent
      exact data.incidence.not_isNormalPiece_of_isGoodPiece originalGood (Or.inr (Or.inr ⟨shape, absent⟩))
    exact Or.inr (Or.inl physical)
  · exact False.elim ((List.countP_eq_zero.mp noB sa recorded) (decide_eq_true pairB.1))
  · exact False.elim ((List.countP_eq_zero.mp no44 sa recorded) (decide_eq_true fortyFour.1))
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    have transported := q1217_actual_free_remark102_goodFour data wf regular A E Finset.sdiff_subset
      convex D nativeT T tail steps links originalLinks linkReads sa.2
    rw [state] at transported
    exact transported four

end Boltzmann.HardSphere
