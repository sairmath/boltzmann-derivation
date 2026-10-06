module

public import Boltzmann.Molecule.Cutting.Prop122Three
public import Boltzmann.Molecule.Cutting.InitialGainBottomCapacity
public import Boltzmann.Molecule.Cutting.Prop1217InitialGainLedger
public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Original gain capacity on the same complete physical tally

The half-band consumer uses the actual complete tally selected before all
physical configurations. Telescope the raw recorded surviving sets directly;
no second UP execution is selected. Every selected bottom end is then charged
to its actual singleton, pair, or original EMPTY identity. Two and 33A retain
their literal costs. This does not bound the whole rank or fixed-side gains,
and does not assert the final corrected-rho inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem single_step_sigma {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (inside : A ⊆ S)
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨
      M.PieceIsFour S A ∨ M.PieceIsThirtyThreeA S A) :
    M.sigmaTwo (S \ A) - M.sigmaTwo S =
      2 * ((if M.PieceIsTwo S A then 1 else 0 : ℤ) +
        (if M.PieceIsThirtyThreeA S A then 1 else 0 : ℤ) -
        (if M.PieceIsFour S A then 1 else 0 : ℤ)) := by
  rcases shape with two | three | four | pair
  · obtain ⟨n, atoms, degree⟩ := two
    have twoDegree := degree.1
    have member : n ∈ S := inside (by rw [atoms]; simp)
    have value : M.degreeIn S n = 2 := by
      rw [← M.pieceDegree_eq_degreeIn path regular (show n ∈ A by rw [atoms]; simp)]
      exact twoDegree
    have notPair : ¬ M.PieceIsThirtyThreeA S A := by
      intro pair
      have count := M.card_eq_two_of_pieceIsThirtyThree pair.1
      simp [atoms] at count
    have notFour : ¬ M.PieceIsFour S A := by
      rintro ⟨m, other, four⟩
      have same : m = n := Finset.singleton_injective (other.symm.trans atoms)
      subst m
      omega
    have step := M.sigmaTwo_erase path acyclic regular noTwo member
    have isTwo : M.PieceIsTwo S A := ⟨n, atoms, degree⟩
    simp only [ite_eq_left isTwo, ite_eq_right notPair, ite_eq_right notFour]
    rw [atoms, Finset.sdiff_singleton_eq_erase]
    omega
  · obtain ⟨n, atoms, degree⟩ := three
    have member : n ∈ S := inside (by rw [atoms]; simp)
    have value : M.degreeIn S n = 3 := by
      rw [← M.pieceDegree_eq_degreeIn path regular (show n ∈ A by rw [atoms]; simp)]
      exact degree
    have notTwo : ¬ M.PieceIsTwo S A := by
      rintro ⟨m, other, two⟩
      have same : m = n := Finset.singleton_injective (other.symm.trans atoms)
      subst m
      have twoDegree := two.1
      omega
    have notPair : ¬ M.PieceIsThirtyThreeA S A := by
      intro pair
      have count := M.card_eq_two_of_pieceIsThirtyThree pair.1
      simp [atoms] at count
    have notFour : ¬ M.PieceIsFour S A := by
      rintro ⟨m, other, four⟩
      have same : m = n := Finset.singleton_injective (other.symm.trans atoms)
      subst m
      omega
    have step := M.sigmaTwo_erase path acyclic regular noTwo member
    simp only [ite_eq_right notTwo, ite_eq_right notPair, ite_eq_right notFour]
    rw [atoms, Finset.sdiff_singleton_eq_erase]
    omega
  · obtain ⟨n, atoms, degree⟩ := four
    have member : n ∈ S := inside (by rw [atoms]; simp)
    have value : M.degreeIn S n = 4 := by
      rw [← M.pieceDegree_eq_degreeIn path regular (show n ∈ A by rw [atoms]; simp)]
      exact degree
    have notTwo : ¬ M.PieceIsTwo S A := by
      rintro ⟨m, other, two⟩
      have same : m = n := Finset.singleton_injective (other.symm.trans atoms)
      subst m
      have twoDegree := two.1
      omega
    have notPair : ¬ M.PieceIsThirtyThreeA S A := by
      intro pair
      have count := M.card_eq_two_of_pieceIsThirtyThree pair.1
      simp [atoms] at count
    have step := M.sigmaTwo_erase path acyclic regular noTwo member
    have isFour : M.PieceIsFour S A := ⟨n, atoms, degree⟩
    simp only [ite_eq_right notTwo, ite_eq_right notPair, ite_eq_left isFour]
    rw [atoms, Finset.sdiff_singleton_eq_erase]
    omega
  · have count := M.card_eq_two_of_pieceIsThirtyThree pair.1
    have notTwo : ¬ M.PieceIsTwo S A := by
      intro two
      have one := M.card_eq_one_of_pieceIsTwo two
      omega
    have notFour : ¬ M.PieceIsFour S A := by
      rintro ⟨n, atoms, _⟩
      simp [atoms] at count
    have step := M.sigmaTwo_sdiff_thirtyThreeA path acyclic regular noTwo inside pair
    simp only [ite_eq_right notTwo, ite_eq_left pair, ite_eq_right notFour]
    omega

private theorem recorded_sigma {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) :
    ∀ (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom),
      steps.IsChain (fun first second => second.1 = first.1 \ first.2) →
      (∀ sa ∈ steps, sa.2 ⊆ sa.1) →
      (∀ sa ∈ steps.head?, sa.1 = start) →
      (∀ sa ∈ steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) →
      M.sigmaTwo (M.proposition1217Remaining start steps) - M.sigmaTwo start =
        2 * (((steps.countP fun sa => decide (M.PieceIsTwo sa.1 sa.2)) : ℤ) +
          ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℤ) -
          ((steps.countP fun sa => decide (M.PieceIsFour sa.1 sa.2)) : ℤ)) := by
  intro steps
  induction steps with
  | nil => intro start _ _ _ _; simp [proposition1217Remaining]
  | cons first rest ih =>
      intro start chain inside head shapes
      have same : first.1 = start := head first (by simp)
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have restInside : ∀ sa ∈ rest, sa.2 ⊆ sa.1 :=
        fun sa member => inside sa (List.mem_cons_of_mem _ member)
      have restHead : ∀ sa ∈ rest.head?, sa.1 = start \ first.2 := by
        intro sa member
        rw [link sa member, same]
      have restShapes : ∀ sa ∈ rest, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 :=
        fun sa member => shapes sa (List.mem_cons_of_mem _ member)
      have later := ih (start \ first.2) tail restInside restHead restShapes
      have step := single_step_sigma path acyclic regular noTwo
        (inside first List.mem_cons_self) (shapes first List.mem_cons_self)
      rw [same] at step
      change M.sigmaTwo (M.proposition1217Remaining (start \ first.2) rest) -
        M.sigmaTwo start = _
      simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      rw [same]
      split_ifs at step ⊢ <;> omega

private theorem pair_gain_capacity {data : MoleculeData}
    (wf : data.WellFormed) (gain : InitialGainSet data)
    (first second : data.incidence.Atom) :
    (InitialGainAllocation.onAtoms gain {first, second}).card ≤ 4 := by
  have union : InitialGainAllocation.onAtoms gain {first, second} =
      InitialGainAllocation.onAtoms gain {first} ∪ InitialGainAllocation.onAtoms gain {second} := by
    rw [← InitialGainAllocation.onAtoms_union]
    congr 1
  rw [union]
  exact (Finset.card_union_le _ _).trans
    (by have left := InitialGainBottomCapacity.card_at_atom_le_two gain wf first
        have right := InitialGainBottomCapacity.card_at_atom_le_two gain wf second
        omega)

private theorem weighted_count {α : Type*} (steps : List α) (predicate : α → Prop) (cost : ℕ) :
    (∑ i : Fin steps.length, if predicate (List.get steps i) then cost else 0) =
      cost * steps.countP (fun item => decide (predicate item)) := by
  induction steps with
  | nil => simp
  | cons first rest ih =>
      change (∑ i : Fin (rest.length + 1),
        if predicate (List.get (first :: rest) i) then cost else 0) =
          cost * (first :: rest).countP (fun item => decide (predicate item))
      rw [Fin.sum_univ_succ]
      change ((if predicate first then cost else 0) +
        ∑ i : Fin rest.length, if predicate (List.get rest i) then cost else 0) =
          cost * (first :: rest).countP (fun item => decide (predicate item))
      rw [ih]
      by_cases paid : predicate first <;>
        simp [paid, Nat.mul_add, Nat.add_comm]

private theorem atom_gain_sum {data : MoleculeData} (gain : InitialGainSet data)
    (T : data.incidence.proposition1217Tally) (whole : T.start = Finset.univ) :
    (InitialGainAllocation.onAtoms gain Finset.univ).card ≤
      ∑ i : Fin T.steps.length,
        (InitialGainAllocation.onAtoms gain (List.get T.steps i).2).card := by
  have hasIndex (bottom : InitialGainAllocation.onAtoms gain Finset.univ) :
      ∃ i : Fin T.steps.length,
        bottom.val ∈ InitialGainAllocation.onAtoms gain (List.get T.steps i).2 := by
    have inStart : bottom.val ∈ InitialGainAllocation.onAtoms gain T.start := by
      rw [whole]
      exact bottom.property
    obtain ⟨sa, member, paid⟩ := InitialGainAllocation.q1217_payment_has_step gain T bottom.val inStart
    obtain ⟨index, bound, atIndex⟩ := List.mem_iff_getElem.mp member
    refine ⟨⟨index, bound⟩, ?_⟩
    rw [List.get_eq_getElem, atIndex]
    exact paid
  choose index paid using hasIndex
  let embedding : InitialGainAllocation.onAtoms gain Finset.univ →
      Σ i : Fin T.steps.length,
        {bottom // bottom ∈ InitialGainAllocation.onAtoms gain (List.get T.steps i).2} :=
    fun bottom => ⟨index bottom, ⟨bottom.val, paid bottom⟩⟩
  have injective : Function.Injective embedding := by
    intro first second equal
    exact Subtype.ext (congrArg (fun item : Σ i : Fin T.steps.length,
      {bottom // bottom ∈ InitialGainAllocation.onAtoms gain
        (List.get T.steps i).2} => item.2.val) equal)
  have bound := Fintype.card_le_of_injective embedding injective
  simpa only [Fintype.card_coe, Fintype.card_sigma] using bound

private theorem empty_gain_capacity {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence) :
    (InitialGainAllocation.onEmpty gain).card ≤
      (data.incidence.edgeFinset.filter fun edge =>
        InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx edge).card := by
  apply Finset.card_le_card_of_injOn (fun bottom => bottom.val)
  · intro bottom member
    obtain ⟨marked, empty⟩ := (InitialGainAllocation.mem_onEmpty gain bottom).mp member
    exact Finset.mem_filter.mpr ⟨data.incidence.mem_edgeFinset _,
      InitialGainGoodness.Component.good_empty_of_gain gain ctx empty ⟨bottom, marked, rfl⟩⟩
  · intro first _ second _ same
    exact Subtype.ext same

private theorem positions_weight {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (T : data.incidence.proposition1217Tally) :
    (∑ i : Fin T.steps.length,
      if i.val ∈ q1217ActualRefinementGoodPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩ then 2 else 0) =
      2 * (q1217ActualRefinementGoodPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩).card := by
  let positions := q1217ActualRefinementGoodPositions gain ctx
    ⟨q1217TallyComponents T, ctx.restriction⟩
  have bound (index : ℕ) (member : index ∈ positions) : index < T.steps.length := by
    have inRange := (Finset.mem_filter.mp member).1
    simpa only [q1217TallyComponents, List.length_map] using Finset.mem_range.mp inRange
  have cards : (Finset.univ.filter fun i : Fin T.steps.length => i.val ∈ positions).card =
      positions.card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i member
      exact (Finset.mem_filter.mp member).2
    · intro first _ second _ equal
      exact Fin.ext equal
    · intro index member
      exact ⟨⟨index, bound index member⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, member⟩, rfl⟩
  change (∑ i : Fin T.steps.length, if i.val ∈ positions then 2 else 0) = 2 * positions.card
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul, cards]
  omega

private theorem step_gain_capacity {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (T : data.incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (i : Fin T.steps.length) :
    (InitialGainAllocation.onAtoms gain (List.get T.steps i).2).card ≤
      (if i.val ∈ q1217ActualRefinementGoodPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩ then 2 else 0) +
      (if data.incidence.PieceIsTwo (List.get T.steps i).1
        (List.get T.steps i).2 then 2 else 0) +
      (if data.incidence.PieceIsThirtyThreeA (List.get T.steps i).1
        (List.get T.steps i).2 then 4 else 0) := by
  let sa := List.get T.steps i
  have member : sa ∈ T.steps := List.getElem_mem i.isLt
  have goodOfMarked
      (shape : data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2)
      (paid : (InitialGainAllocation.onAtoms gain sa.2).Nonempty) :
      i.val ∈ q1217ActualRefinementGoodPositions gain ctx
        ⟨q1217TallyComponents T, ctx.restriction⟩ := by
    let X := (CutComponent.remainderOf data.incidence sa.1).piece sa.2
    have actual : (q1217TallyComponents T)[i.val]? = some X := by
      rw [q1217TallyComponents, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
      rfl
    have componentShape : X.IsThree ∨ X.IsFour := shape.elim
      (fun three => Or.inl ((CutComponent.piece_remainderOf_isThree_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr three))
      (fun four => Or.inr ((CutComponent.piece_remainderOf_isFour_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr four))
    have marked := (InitialGainAllocation.hasGainAt_iff_nonempty gain sa.2).mpr paid
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, X, actual, Or.inr ⟨componentShape, marked⟩⟩
    simpa only [q1217TallyComponents, List.length_map] using i.isLt
  change (InitialGainAllocation.onAtoms gain sa.2).card ≤ _
  rcases shapes sa member with two | three | four | pair
  · have isTwo := two
    obtain ⟨n, atoms, _⟩ := two
    have capacity : (InitialGainAllocation.onAtoms gain sa.2).card ≤ 2 := by
      rw [atoms]
      exact InitialGainBottomCapacity.card_at_atom_le_two gain wf n
    split_ifs <;> omega
  · have isThree := three
    obtain ⟨n, atoms, _⟩ := three
    have capacity : (InitialGainAllocation.onAtoms gain sa.2).card ≤ 2 := by
      rw [atoms]
      exact InitialGainBottomCapacity.card_at_atom_le_two gain wf n
    by_cases paid : (InitialGainAllocation.onAtoms gain sa.2).Nonempty
    · have good := goodOfMarked (Or.inl isThree) paid
      simp only [ite_eq_left good]
      split_ifs <;> omega
    · have zero := Finset.not_nonempty_iff_eq_empty.mp paid
      rw [zero, Finset.card_empty]
      omega
  · have isFour := four
    obtain ⟨n, atoms, _⟩ := four
    have capacity : (InitialGainAllocation.onAtoms gain sa.2).card ≤ 2 := by
      rw [atoms]
      exact InitialGainBottomCapacity.card_at_atom_le_two gain wf n
    by_cases paid : (InitialGainAllocation.onAtoms gain sa.2).Nonempty
    · have good := goodOfMarked (Or.inr isFour) paid
      simp only [ite_eq_left good]
      split_ifs <;> omega
    · have zero := Finset.not_nonempty_iff_eq_empty.mp paid
      rw [zero, Finset.card_empty]
      omega
  · have isPair := pair
    obtain ⟨_, first, second, _, atoms, _⟩ := pair
    have capacity : (InitialGainAllocation.onAtoms gain sa.2).card ≤ 4 := by
      rw [atoms]
      exact pair_gain_capacity wf gain first second
    split_ifs <;> omega

/-- The SAME whole tally supplies the sigma identity and the literal gain
capacity, including original EMPTY marks. Its normal Two/33A and rank debts
remain visible for the qualified corrected-rho consumer. -/
theorem q1217_actual_whole_tally_gain_capacity
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) (gain : InitialGainSet data)
    (T : data.incidence.proposition1217Tally) (whole : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (d : ℕ) (ctx : GoodnessContext d data.incidence) :
    let two := T.steps.countP fun sa => decide (data.incidence.PieceIsTwo sa.1 sa.2)
    let pair := T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    let good := (q1217ActualRefinementGoodPositions gain ctx
      ⟨q1217TallyComponents T, ctx.restriction⟩).card
    let empty := (data.incidence.edgeFinset.filter fun edge =>
      InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx edge).card
    (two : ℤ) + (pair : ℤ) = (T.fourCount : ℤ) +
      data.incidence.recollisionNumber wf.bondOrientation Finset.univ -
        (data.incidence.bondComponentNumber Finset.univ : ℤ) ∧
    gain.ends.card ≤ 2 * good + 2 * two + 4 * pair + empty := by
  intro two pair good empty
  have balance := recorded_sigma wf.linePathWellFormed wf.parentAcyclic regular noTwo
    T.steps T.start T.chain T.piece_subset T.head shapes
  rw [T.complete, data.incidence.sigmaTwo_empty, whole] at balance
  have initial := data.incidence.sigmaTwo_univ wf.linePathWellFormed
  have degrees : (∑ atom : data.incidence.Atom, data.incidence.degreeIn Finset.univ atom) =
      4 * (Finset.univ : Finset data.incidence.Atom).card := by
    have degree (atom : data.incidence.Atom) : data.incidence.degreeIn Finset.univ atom = 4 := by
      rw [data.incidence.degreeIn_univ_eq_degree wf.linePathWellFormed wf.parentAcyclic]
      exact (data.incidence.forall_degree_eq_four_iff_isFull wf.linePathWellFormed
        wf.parentAcyclic wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts).mpr full atom
    simp only [degree, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp [Nat.mul_comm]
  rw [degrees] at initial
  have rank : data.incidence.recollisionNumber wf.bondOrientation Finset.univ =
      (data.incidence.bondCount : ℤ) - (Finset.univ : Finset data.incidence.Atom).card +
        (data.incidence.bondComponentNumber Finset.univ : ℤ) := by
    unfold recollisionNumber
    rw [data.incidence.bondNumberWithin_univ]
  constructor
  · dsimp only [two, pair, proposition1217Tally.fourCount, proposition1217Run.fourCount] at *
    push_cast at initial
    omega
  · have perStep := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      step_gain_capacity wf regular gain ctx T shapes i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, positions_weight,
      weighted_count T.steps
        (fun sa : Finset data.incidence.Atom × Finset data.incidence.Atom =>
          data.incidence.PieceIsTwo sa.1 sa.2) 2,
      weighted_count T.steps
        (fun sa : Finset data.incidence.Atom × Finset data.incidence.Atom =>
          data.incidence.PieceIsThirtyThreeA sa.1 sa.2) 4] at perStep
    have atoms := (atom_gain_sum gain T whole).trans perStep
    have emptyBound := empty_gain_capacity gain ctx
    have partition : gain.ends.card = (InitialGainAllocation.onEmpty gain).card +
        (InitialGainAllocation.onAtoms gain Finset.univ).card := by
      rw [← InitialGainAllocation.empty_union_allAtoms gain,
        Finset.card_union_of_disjoint (InitialGainAllocation.disjoint_empty_atoms gain wf _)]
    dsimp only [two, pair, good, empty]
    omega

end
end Boltzmann.HardSphere

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The same complete tally pays its atom marks at its own corrected-good,
Two and 33A positions, and retains exactly its marked EMPTY debt. The whole
selection density consumer sends these marks to the same qualified leaf's
good-EMPTY set, without reflecting unmarked native EMPTY goodness. -/
theorem q1217_actual_whole_tally_marked_gain_capacity
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (gain : InitialGainSet data)
    (T : data.incidence.proposition1217Tally) (whole : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (d : ℕ) (ctx : GoodnessContext d data.incidence) :
    let two := T.steps.countP fun sa => decide (data.incidence.PieceIsTwo sa.1 sa.2)
    let pair := T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    let good := (q1217ActualRefinementGoodPositions gain ctx
      ⟨q1217TallyComponents T, ctx.restriction⟩).card
    gain.ends.card ≤ 2 * good + 2 * two + 4 * pair +
      (InitialGainAllocation.onEmpty gain).card := by
  intro two pair good
  have perStep := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    step_gain_capacity wf regular gain ctx T shapes i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, positions_weight,
    weighted_count T.steps
      (fun sa : Finset data.incidence.Atom × Finset data.incidence.Atom =>
        data.incidence.PieceIsTwo sa.1 sa.2) 2,
    weighted_count T.steps
      (fun sa : Finset data.incidence.Atom × Finset data.incidence.Atom =>
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2) 4] at perStep
  have atoms := (atom_gain_sum gain T whole).trans perStep
  have partition : gain.ends.card = (InitialGainAllocation.onEmpty gain).card +
      (InitialGainAllocation.onAtoms gain Finset.univ).card := by
    rw [← InitialGainAllocation.empty_union_allAtoms gain,
      Finset.card_union_of_disjoint (InitialGainAllocation.disjoint_empty_atoms gain wf _)]
  dsimp only [two, pair, good]
  omega

end
end Boltzmann.HardSphere
