module

public import Boltzmann.HardSphere.Section5ActualPossibleOverlapChronology
public import Mathlib.Data.Fintype.Sort

/-!
# The original overlap schedule from actual contact times

On one full-input conull set, every interacting finite selection has an
original Definition-5.10 schedule increasing in its genuine contact times.
Those times are interior and independent of every context or time choice.
The schedule is a proof witness on the original selected set, not a new
index in the Penrose sum. Realization by a mixed molecule is a separate
construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Injective actual contact clocks enumerate their existing finite carrier
in increasing time order. The lifted order remains local to the proof. -/
theorem exists_increasingContactEnumeration {α : Type*} [Fintype α]
    (times : α → ℝ≥0) (injective : Function.Injective times) :
    ∃ ordered : Fin (Fintype.card α) ≃ α, StrictMono (times ∘ ordered) := by
  letI : LinearOrder α := LinearOrder.lift' times injective
  let ordered := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨ordered.toEquiv, fun _ _ before => ordered.strictMono before⟩

private theorem sortedOriginalSchedule
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base))
    (times : Definition510PossibleOverlap base → ℝ≥0)
    (injective : Set.InjOn times G) :
    ∃ schedule : Definition510OverlapSchedule base G,
      schedule.orderedOverlaps.Pairwise (fun first second => times first < times second) := by
  have subtypeInjective : Function.Injective (fun overlap : G => times overlap.1) := by
    intro first second equal
    exact Subtype.ext (injective first.2 second.2 equal)
  obtain ⟨ordered, increasing⟩ := exists_increasingContactEnumeration (fun overlap : G => times overlap.1) subtypeInjective
  let entries : List (Definition510PossibleOverlap base) := List.ofFn (fun index => (ordered index).1)
  have nodup : entries.Nodup :=
    List.nodup_ofFn.mpr (Subtype.val_injective.comp ordered.injective)
  have covers : entries.toFinset = G := by
    ext overlap
    simp only [entries, List.mem_toFinset, List.mem_ofFn]
    constructor
    · rintro ⟨index, equal⟩
      exact equal ▸ (ordered index).2
    · intro member
      exact ⟨ordered.symm ⟨overlap, member⟩, congrArg Subtype.val (ordered.apply_symm_apply _)⟩
  refine ⟨⟨entries, nodup, covers⟩, List.pairwise_ofFn.mpr ?_⟩
  intro first second before
  exact increasing before

/-- Every finite selection of genuine interactions, on actual component
BODY support, has the paper's original schedule in strict contact-time
order. The same conull set works before ALL selections and witnesses.
The final clause makes its times independent of any chosen edge context. -/
theorem ae_exists_actualOverlapSchedule
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base)),
        (∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) →
        ∃ (times : Definition510PossibleOverlap base → ℝ≥0)
          (schedule : Definition510OverlapSchedule base G),
          (∀ overlap ∈ G,
            EdgePrecollisionAt (canonicalOverlapContext base witnesses overlap)
              (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) (times overlap) ∧
            times overlap ∈ Set.Ioo 0 tau.1) ∧
          schedule.orderedOverlaps.Pairwise (fun first second => times first < times second) ∧
          (∀ overlap ∈ G,
            ∀ (context : EdgeContext hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base overlap) initial)
              (time : ℝ≥0),
              EdgePrecollisionAt context (componentEdge base overlap.firstEdge)
                (componentEdge base overlap.secondEdge) time → time = times overlap) := by
  have interior := ae_all_iff.mpr (fun overlap : Definition510PossibleOverlap base =>
    ae_edgePrecollisionAt_mem_Ioo hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base overlap))
  have unique := ae_all_iff.mpr (fun overlap : Definition510PossibleOverlap base =>
    ae_edgePrecollisionAt_time_unique hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base overlap))
  filter_upwards [ae_possibleOverlap_contact_time_injective base hd positive Lambda Gamma tau,
    interior, unique] with initial different interior unique
  intro witnesses G interactions
  have existsTime : ∀ overlap : Definition510PossibleOverlap base, ∃ time : ℝ≥0,
      overlap ∈ G → EdgePrecollisionAt (canonicalOverlapContext base witnesses overlap)
        (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) time := by
    intro overlap
    by_cases member : overlap ∈ G
    · obtain ⟨context, interaction⟩ := interactions overlap member
      obtain ⟨time, contact⟩ := interaction.naturalOverlap
      exact ⟨time, fun _ => (edgePrecollisionAt_context_iff context
        (canonicalOverlapContext base witnesses overlap) _ _ _).mp contact⟩
    · exact ⟨0, fun absurd => False.elim (member absurd)⟩
  choose times contacts using existsTime
  have injective : Set.InjOn times G := by
    intro first firstMember second secondMember equal
    exact different witnesses first second
      (canonicalOverlapContext base witnesses first) (canonicalOverlapContext base witnesses second)
      (times first) (times second) (contacts first firstMember) (contacts second secondMember) equal
  obtain ⟨schedule, sorted⟩ := sortedOriginalSchedule base G times injective
  refine ⟨times, schedule, ?_, sorted, ?_⟩
  · intro overlap member
    exact ⟨contacts overlap member, interior overlap _ _ _ _ (contacts overlap member)⟩
  · intro overlap member context time contact
    exact unique overlap context (canonicalOverlapContext base witnesses overlap) _ _ _ _
      contact (contacts overlap member)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
