module

public import Boltzmann.Molecule.FiniteCollisionReachabilityNullImage

/-!
# Combining genuine collision paths on an actual finite line partition

Each local C-step embeds as the SAME two-line update of the global phases.
Concatenating the finitely many disjoint local paths therefore gives a
genuine global finite collision path, even when different components have
equal collision clocks. No global admissible trajectory or time ordering
is required by this reachability relation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

variable {ι : Type*} {global : RawIncidence}
  (components : ι → RawIncidence)
  (partition : (Σ component, (components component).Line) ≃ global.Line)
  {d : ℕ} {epsilon : ℝ}

private def assemble
    (phases : ∀ component, Definition73LinePhaseConfiguration d (components component)) :
    Definition73LinePhaseConfiguration d global :=
  fun line => phases (partition.symm line).1 (partition.symm line).2

private theorem assemble_apply
    (phases : ∀ component, Definition73LinePhaseConfiguration d (components component))
    (component : ι) (line : (components component).Line) :
    assemble components partition phases (partition ⟨component, line⟩) = phases component line := by
  exact congrArg (fun point : Σ component, (components component).Line => phases point.1 point.2)
    (partition.symm_apply_apply ⟨component, line⟩)

private theorem step_on_component
    (phases : ∀ component, Definition73LinePhaseConfiguration d (components component))
    (component : ι)
    {before after : Definition73LinePhaseConfiguration d (components component)}
    (step : Definition73ActualCollisionStep epsilon before after) :
    Definition73ActualCollisionStep epsilon
      (assemble components partition (Function.update phases component before))
      (assemble components partition (Function.update phases component after)) := by
  obtain ⟨first, second, different, time, incoming, contact, rfl⟩ := step
  have globalDifferent : partition ⟨component, first⟩ ≠ partition ⟨component, second⟩ := by
    intro same
    exact different (eq_of_heq (Sigma.mk.inj (partition.injective same)).2)
  refine ⟨partition ⟨component, first⟩, partition ⟨component, second⟩,
    globalDifferent, time, ?_, ?_, ?_⟩
  · simpa only [assemble_apply, Function.update_self] using incoming
  · simpa only [assemble_apply, Function.update_self] using contact
  · funext line
    obtain ⟨⟨owner, localLine⟩, rfl⟩ := partition.surjective line
    by_cases ownerEq : owner = component
    · subst owner
      by_cases firstEq : localLine = first
      · subst localLine
        simp only [assemble_apply, Function.update_self, Function.update_of_ne different,
          Function.update_of_ne globalDifferent]
      · by_cases secondEq : localLine = second
        · subst localLine
          simp only [assemble_apply, Function.update_self]
        · have globalFirst : partition ⟨component, localLine⟩ ≠ partition ⟨component, first⟩ := by
            intro same
            exact firstEq (eq_of_heq (Sigma.mk.inj (partition.injective same)).2)
          have globalSecond : partition ⟨component, localLine⟩ ≠ partition ⟨component, second⟩ := by
            intro same
            exact secondEq (eq_of_heq (Sigma.mk.inj (partition.injective same)).2)
          simp only [assemble_apply, Function.update_self, Function.update_of_ne firstEq,
            Function.update_of_ne secondEq, Function.update_of_ne globalFirst,
            Function.update_of_ne globalSecond]
    · have globalFirst : partition ⟨owner, localLine⟩ ≠ partition ⟨component, first⟩ := by
        intro same
        exact ownerEq (congrArg Sigma.fst (partition.injective same))
      have globalSecond : partition ⟨owner, localLine⟩ ≠ partition ⟨component, second⟩ := by
        intro same
        exact ownerEq (congrArg Sigma.fst (partition.injective same))
      simp only [assemble_apply, Function.update_of_ne ownerEq,
        Function.update_of_ne globalFirst, Function.update_of_ne globalSecond]

private theorem path_on_component
    (phases : ∀ component, Definition73LinePhaseConfiguration d (components component))
    (component : ι)
    {before after : Definition73LinePhaseConfiguration d (components component)}
    (path : Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) before after) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (assemble components partition (Function.update phases component before))
      (assemble components partition (Function.update phases component after)) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail (step_on_component components partition phases component step)

/-- Genuine finite collision paths on every block of an actual finite line
partition combine into a genuine path on ALL original global lines. -/
theorem definition73ActualCollision_reflTransGen_of_partition
    [Fintype ι]
    (before after : Definition73LinePhaseConfiguration d global)
    (paths : ∀ component : ι,
      Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
        (fun line => before (partition ⟨component, line⟩))
        (fun line => after (partition ⟨component, line⟩))) :
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) before after := by
  let initial := fun component line => before (partition ⟨component, line⟩)
  let final := fun component line => after (partition ⟨component, line⟩)
  let mixed := fun (done : Finset ι) component =>
    if component ∈ done then final component else initial component
  have finitePath (done : Finset ι) :
      Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
        (assemble components partition initial) (assemble components partition (mixed done)) := by
    induction done using Finset.induction_on with
    | empty =>
        have same : mixed ∅ = initial := by funext component; simp only [mixed, Finset.notMem_empty, ↓reduceIte]
        rw [same]
    | @insert component done absent ih =>
        have start : Function.update (mixed done) component (initial component) = mixed done := by
          apply Function.update_eq_self_iff.mpr
          simp only [mixed, absent, ↓reduceIte]
        have finish : Function.update (mixed done) component (final component) =
            mixed (insert component done) := by
          funext owner
          by_cases same : owner = component
          · subst owner
            simp only [Function.update_self, mixed, Finset.mem_insert_self, ↓reduceIte]
          · simp only [Function.update_of_ne same, mixed, Finset.mem_insert, same, false_or]
        have next := path_on_component components partition (mixed done) component (paths component)
        rw [start, finish] at next
        exact ih.trans next
  have start : assemble components partition initial = before := by
    funext line
    exact congrArg before (partition.apply_symm_apply line)
  have finish : assemble components partition (mixed Finset.univ) = after := by
    funext line
    simp only [assemble, mixed, Finset.mem_univ, ↓reduceIte, final]
    exact congrArg after (partition.apply_symm_apply line)
  simpa only [start, finish] using finitePath Finset.univ

end
end Boltzmann.Molecule
