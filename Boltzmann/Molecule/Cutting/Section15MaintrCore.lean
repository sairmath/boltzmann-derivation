module

public import Boltzmann.Molecule.Cutting.ToyMainLower
public import Boltzmann.Molecule.Cutting.ToyCutMainExecution
public import Boltzmann.Molecule.Section15Transversal

/-!
# Section 15: the literal MAINTRUP central cutting procedure

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(3)--(4), page 184,
with the explicitly referenced Definition 13.12(4)--(5),(8), page 163.
The original base `A`, upper closure `U`, and current surviving carrier are
retained. Upper pairs are never split. Greedy `{33}`/`{343}` repair uses the
existing Section 11 actions, including the triple's ordered refinement.

Every legal step strictly removes atoms, so a finite maximal trace exists.
Maximal does not mean complete: the printed final step chooses degree three
only. Full degree-four base components can obstruct it unless the source
context excludes them. No degree-four fallback is inserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Literal central source steps. Repairs have priority precisely while the
current base is nonproper; lower singleton cuts begin only after `U` is gone. -/
inductive Section15MaintrCoreStep (M : RawIncidence) (A U : Finset M.Atom) :
    Finset M.Atom → ToyMainAction M → Finset M.Atom → Prop
  | upperSingle {S : Finset M.Atom} {n : M.Atom} :
      M.ToyProper S (S ∩ A) → M.IsLowestIn (S ∩ U) n →
      ¬ M.ToyLowerThreeNeighbor S A n →
      Section15MaintrCoreStep M A U S (.upperSingle n) (S \ {n})
  | upperPair {S : Finset M.Atom} {n p : M.Atom} :
      M.ToyProper S (S ∩ A) → M.IsLowestIn (S ∩ U) n →
      p ∈ S ∩ A → M.BondAdjacent n p → M.degreeIn S p = 3 →
      Section15MaintrCoreStep M A U S (.upperPair n p) (S \ {n, p})
  | repair {S : Finset M.Atom} {op : ToyGreedyAction M} :
      ¬ M.ToyProper S (S ∩ A) → op.Legal S A →
      Section15MaintrCoreStep M A U S (.lowerGreedy op) (S \ op.atoms)
  | finalSingle {S : Finset M.Atom} {n : M.Atom} :
      M.ToyProper S (S ∩ A) → S ∩ U = ∅ → n ∈ S ∩ A → M.degreeIn S n = 3 →
      Section15MaintrCoreStep M A U S (.lowerSingle n) (S \ {n})

theorem Section15MaintrCoreStep.remaining_eq {M : RawIncidence}
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T) : T = S \ op.atoms := by
  cases step <;> rfl

/-- Every macro is nonempty and consists only of surviving central atoms. -/
theorem Section15MaintrCoreStep.atoms_subset {M : RawIncidence}
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T) : op.atoms ⊆ S ∩ (A ∪ U) := by
  cases step with
  | upperSingle _ lowest _ =>
      exact Finset.singleton_subset_iff.mpr
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp lowest.1).1,
          Finset.mem_union_right _ (Finset.mem_inter.mp lowest.1).2⟩)
  | upperPair _ lowest member _ _ =>
      apply Finset.insert_subset_iff.mpr
      refine ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp lowest.1).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp lowest.1).2⟩,
        Finset.singleton_subset_iff.mpr ?_⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1,
        Finset.mem_union_left _ (Finset.mem_inter.mp member).2⟩
  | repair _ legal =>
      intro a ha
      have member := legal.atoms_subset ha
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1,
        Finset.mem_union_left _ (Finset.mem_inter.mp member).2⟩
  | finalSingle _ _ member _ =>
      exact Finset.singleton_subset_iff.mpr
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1,
          Finset.mem_union_left _ (Finset.mem_inter.mp member).2⟩)

theorem Section15MaintrCoreStep.atoms_nonempty {M : RawIncidence}
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T) : op.atoms.Nonempty := by
  cases step with
  | upperSingle | upperPair | finalSingle => simp [ToyMainAction.atoms]
  | @repair action _ _ => cases action <;> simp [ToyMainAction.atoms, ToyGreedyAction.atoms]

/-- No bookkeeping or nondecreasing control loop is present. -/
theorem Section15MaintrCoreStep.card_lt {M : RawIncidence}
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T) : T.card < S.card := by
  rw [step.remaining_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
  obtain ⟨n, member⟩ := step.atoms_nonempty
  exact ⟨n, (Finset.mem_inter.mp (step.atoms_subset member)).1,
    fun remains => (Finset.mem_sdiff.mp remains).2 member⟩

/-- Each entry retains its real pre-state, macro cut, and ordered refinement. -/
inductive Section15MaintrCoreRun (M : RawIncidence) (A U : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × ToyMainAction M) → Finset M.Atom → Prop
  | nil (S : Finset M.Atom) : Section15MaintrCoreRun M A U S [] S
  | cons {S T V : Finset M.Atom} {op : ToyMainAction M}
      {steps : List (Finset M.Atom × ToyMainAction M)} :
      M.Section15MaintrCoreStep A U S op T → M.Section15MaintrCoreRun A U T steps V →
      Section15MaintrCoreRun M A U S ((S, op) :: steps) V

/-- Definition 15.9's original fixed upper-closure specialization. -/
abbrev Section15MaintrUpCoreStep (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  M.Section15MaintrCoreStep A (M.section15XPlus orientation A)

/-- The original-identity MAINTRUP central trace, with `X⁺(A)` fixed before
any cuts rather than recomputed from a same-cardinality surrogate. -/
abbrev Section15MaintrUpCoreRun (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :=
  M.Section15MaintrCoreRun A (M.section15XPlus orientation A)

/-- Exact original-carrier fold used by the actual complete-molecule replay. -/
theorem Section15MaintrCoreRun.remaining_fold {M : RawIncidence}
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T) :
    (steps.map Prod.snd).foldl (fun R op => R \ op.atoms) S = T := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [← step.remaining_eq]
      exact ih

theorem Section15MaintrCoreRun.remaining_subset {M : RawIncidence}
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T) : T ⊆ S := by
  induction run with
  | nil => exact Finset.Subset.refl _
  | cons step _ ih =>
      apply ih.trans
      rw [step.remaining_eq]
      exact Finset.sdiff_subset

/-- Outside the two original central regions, every original atom survives. -/
theorem Section15MaintrCoreRun.outside_survives {M : RawIncidence}
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T) : S \ (A ∪ U) ⊆ T := by
  induction run with
  | nil => exact Finset.sdiff_subset
  | cons step _ ih =>
      intro a ha
      apply ih
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp ha).2⟩
      rw [step.remaining_eq]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1, fun cut =>
        (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp (step.atoms_subset cut)).2⟩

theorem Section15MaintrCoreRun.length_add_card_le {M : RawIncidence}
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T) : steps.length + T.card ≤ S.card := by
  induction run with
  | nil => simp
  | cons step _ ih =>
      have smaller := step.card_lt
      simp only [List.length_cons]
      omega

/-- Literal absence of a next source step. It is not defined as completion. -/
def Section15MaintrCoreTerminal (M : RawIncidence) (A U S : Finset M.Atom) : Prop :=
  ∀ op T, ¬ M.Section15MaintrCoreStep A U S op T

/-- A finite maximal actual trace always exists, without a source progress
or source completion assumption. A full residual component may remain. -/
theorem section15MaintrCore_exists_terminal (M : RawIncidence)
    (A U S : Finset M.Atom) :
    ∃ steps T, M.Section15MaintrCoreRun A U S steps T ∧ M.Section15MaintrCoreTerminal A U T := by
  by_cases progress : ∃ op T, M.Section15MaintrCoreStep A U S op T
  · obtain ⟨op, T, step⟩ := progress
    have smaller := step.card_lt
    obtain ⟨steps, V, tail, terminal⟩ := M.section15MaintrCore_exists_terminal A U T
    exact ⟨(S, op) :: steps, V, .cons step tail, terminal⟩
  · exact ⟨[], S, .nil S, fun op T step => progress ⟨op, T, step⟩⟩
termination_by S.card

/-- A chosen literal maximal trace; its final base is not declared empty. -/
def section15MaintrCoreExecution (M : RawIncidence) (A U S : Finset M.Atom) :
    List (Finset M.Atom × ToyMainAction M) × Finset M.Atom :=
  let existsRun := M.section15MaintrCore_exists_terminal A U S
  ⟨Classical.choose existsRun, Classical.choose (Classical.choose_spec existsRun)⟩

theorem section15MaintrCoreExecution_spec (M : RawIncidence) (A U S : Finset M.Atom) :
    M.Section15MaintrCoreRun A U S (M.section15MaintrCoreExecution A U S).1
      (M.section15MaintrCoreExecution A U S).2 ∧
      M.Section15MaintrCoreTerminal A U (M.section15MaintrCoreExecution A U S).2 :=
  Classical.choose_spec (Classical.choose_spec (M.section15MaintrCore_exists_terminal A U S))

/-- Exact complete-molecule replay, preserving unsplit upper pairs and the
existing greedy triple refinement rather than modifying the source algorithm. -/
def section15MaintrCore_actual_replay (M : RawIncidence) (allC : M.IsCMolecule)
    {A U S T : Finset M.Atom} {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult T :=
  run.remaining_fold ▸ M.toyCutMainActions allC S data wf stateMap (steps.map Prod.snd)

end

end Boltzmann.Molecule.RawIncidence
