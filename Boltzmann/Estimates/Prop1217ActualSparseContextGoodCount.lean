module

public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Estimates.Prop1217ActualUniformWitnessGood
public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCells

/-!
# Sparse original witnesses count actual support-wide good components

Each occupied slot names a distinct recorded step with one original
witness on the whole restriction.  Map that step to its actual list
index.  Its witness gives Definition 9.4 goodness there, and slot
distinctness makes the index map injective.  Thus the sparse count is
bounded by the actual analytic good-component count of this SAME tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Distinct occupied uniform witness slots inject into actual
Definition 9.4 good-component indices, with the same history and support. -/
theorem q1217_actual_sparse_count_le_context_good {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : M.Port, D.initialLink (M.portEdge p) (M.portEdge q) →
      LinksEdges ctx.links (M.portEdge p) (M.portEdge q))
    (layers : ∀ n : M.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    {k : ℕ} (code : q1217ActualSparseWitnessCode T k) (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217SparseWitnessAdmissible D T code z) :
    q1217SparseWitnessCount code ≤ ctx.goodCount (q1217TallyComponents T) := by
  let occupied := Finset.univ.filter (fun slot : Fin k => code slot ≠ none)
  have hasWitness (slot : occupied) :
      ∃ (step : T.steps.toFinset) (w : q1217GoodWitness M), code slot.val = some (step, w) := by
    have present : code slot.val ≠ none := (Finset.mem_filter.mp slot.property).2
    cases value : code slot.val with
    | none => exact (present value).elim
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  choose step witness selected using hasWitness
  have hasIndex (slot : occupied) :
      ∃ j : ℕ, j < T.steps.length ∧ T.steps[j]? = some (step slot).val := by
    obtain ⟨j, bound, value⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (step slot).property)
    exact ⟨j, bound, by rw [List.getElem?_eq_getElem bound, value]⟩
  choose position positionBound positionAt using hasIndex
  let indices := (List.range (q1217TallyComponents T).length).filter fun j =>
    decide (∃ X, (q1217TallyComponents T)[j]? = some X ∧
      ctx.IsGood ((q1217TallyComponents T).take j) X)
  have inIndices (slot : occupied) : position slot ∈ indices.toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · simpa only [q1217TallyComponents, List.length_map] using positionBound slot
    · let sa := (step slot).val
      have shape := p1218_lower_finish_noExceptional (shapes sa (List.mem_toFinset.mp (step slot).property))
      have good := q1217_actual_uniform_witness_good path acyclic regular D T ctx epsilon links layers
        (positionAt slot) shape.1 shape.2 (witness slot) nonempty
        (fun z member => (uniform z member).2 slot.val (step slot) (witness slot) (selected slot))
      simp only [decide_eq_true_eq]
      refine ⟨(CutComponent.remainderOf M sa.1).piece sa.2, ?_, good⟩
      rw [q1217TallyComponents, List.getElem?_map, positionAt slot]
      rfl
  let embedding : occupied → indices.toFinset := fun slot => ⟨position slot, inIndices slot⟩
  have injective : Function.Injective embedding := by
    intro first second same
    have samePosition : position first = position second := congrArg Subtype.val same
    have firstAt := positionAt first
    rw [samePosition] at firstAt
    have sameStep : step first = step second :=
      Subtype.ext (Option.some.inj (firstAt.symm.trans (positionAt second)))
    obtain ⟨z, member⟩ := nonempty
    apply Subtype.ext
    apply (uniform z member).1 first.val second.val (step first) (witness first) (witness second)
      (selected first)
    rw [sameStep]
    exact selected second
  have bound := Fintype.card_le_of_injective embedding injective
  have finiteBound : occupied.card ≤ indices.toFinset.card := by
    simpa only [Fintype.card_coe] using bound
  have nodup : indices.Nodup := List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup nodup] at finiteBound
  exact finiteBound

end Boltzmann.HardSphere
