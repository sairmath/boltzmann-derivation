module

public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceThreeRun
public import Boltzmann.Estimates.Prop1217SelectedOriginalChoiceThreeAssembly
public import Boltzmann.Estimates.Prop1217OriginalPairFamilyComponents
public import Boltzmann.Estimates.Prop1217OriginalLayerSelectedFamily

/-!
# One original Choice3 Run for the completed primitive pair family

Partition the original physical family into its original layer components.
The actual completed component producer supplies one original Run for each
fiber. Those same Runs are reindexed by their literal carriers and assembled
using the actual SELECT family and terminal proofs. The final Run pays the
whole original family in the original singleton physical context, with the
unchanged Gamma loss and at most one Four per selected original component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem original_component_carrier_injective
    (M : RawIncidence) (L : Finset M.Atom) :
    Function.Injective (M.componentOfClass L) := by
  intro c c' same
  have here : (Quotient.out c).val ∈ M.componentOfClass L c :=
    (M.mem_componentOfClass L c _).mpr
      ⟨(Quotient.out c).property, Quotient.out_eq c⟩
  have there : (Quotient.out c).val ∈ M.componentOfClass L c' := same ▸ here
  obtain ⟨_inside, first⟩ := (M.mem_componentOfClass L c _).mp here
  obtain ⟨_inside', last⟩ := (M.mem_componentOfClass L c' _).mp there
  exact first.symm.trans last

/-- An original primitive strong family on one actual completed layer
produces a single normal original Run. Its own component list pays the
family, and its own Four count is bounded by the actual selected count. -/
theorem q1217_completed_original_family_choice_three_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (agree : D.AgreesOnSegments)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family, N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
      (GoodnessContext.mk D.eps {((fun e => (D.x e, D.v e)), D.t)} N.data.links N.data.layers :
        GoodnessContext d N.data.incidence).ChoiceThreePortPair pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    let L := N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)
    let Component := N.data.incidence.BondComponent L
    let carrier := N.data.incidence.componentOfClass L
    let ctx : GoodnessContext d N.data.incidence :=
      ⟨D.eps, {((fun e => (D.x e, D.v e)), D.t)}, N.data.links, N.data.layers⟩
    ∃ (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom))
      (R : N.data.incidence.proposition1217Run),
      family.card = ∑ c ∈ selected, (fiber c).card ∧
      (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
        ∀ pr ∈ fiber c, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) ∧
      (∀ pr ∈ family, ∃ c ∈ selected, pr ∈ fiber c) ∧
      (∀ c c', c ≠ c' → Disjoint (fiber c) (fiber c')) ∧
      let G := selected.image carrier
      G.card = selected.card ∧
      N.data.incidence.proposition1218StageThreeSelectFamily Finset.univ L G ∧
      N.data.incidence.proposition1218StageThreeSelectTerminal Finset.univ L G ∧
      R.start = Finset.univ ∧ R.remaining = Finset.univ \ G.biUnion id ∧
      R.fourCount ≤ selected.card ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ G.biUnion id) ∧
      (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
        N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
        N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ R.steps,
        ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
        ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
        ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
        ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
      family.card ≤ ctx.goodCount (R.steps.map
        (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
          (2 * parameters.recollisionCap + 2) * selected.card := by
  classical
  intro L Component carrier ctx
  let source := N.data.incidence
  let piece := fun sa : Finset source.Atom × Finset source.Atom =>
    (CutComponent.remainderOf source sa.1).piece sa.2
  let loss := 2 * parameters.recollisionCap + 2
  obtain ⟨selected, fiber, cardinal, owners, covers, disjoint⟩ :=
    q1217_original_pair_family_components N.data N.wellFormed
      (AtomLayer.cast trace.bounds_eq layer) family onLayer (fun pr mem => (evidence pr mem).2.1)
  have localRuns (c : Component) : ∃ Q : source.proposition1217Run, c ∈ selected →
      Q.start = Finset.univ ∧ Q.remaining = Finset.univ \ carrier c ∧ Q.fourCount ≤ 1 ∧
      (∀ sa ∈ Q.steps, sa.2 ⊆ carrier c) ∧
      (∀ sa ∈ Q.steps, source.PieceIsTwo sa.1 sa.2 ∨ source.PieceIsThree sa.1 sa.2 ∨
        source.PieceIsFour sa.1 sa.2 ∨ source.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ Q.steps, (piece sa).IsTwo ∨ (piece sa).IsThree ∨
        (piece sa).IsFour ∨ (piece sa).IsThirtyThreeA) ∧
      (fiber c).card ≤ ctx.goodCount (Q.steps.map piece) + loss := by
    by_cases hc : c ∈ selected
    · obtain ⟨_T, Q, _tStart, _noB, _no44, _tFour, _contextFour,
        qStart, qEnd, _steps, _four, qFour, qCuts, qRaw, qNormal, _credit, count, _operation⟩ :=
        q1217_completed_original_component_choice_three_run M N member chosen trace completed
          layer present c regular full noTwo D agree (fiber c) (owners c hc).2.2
          (fun pr mem => evidence pr ((owners c hc).2.1 mem))
          (fun pr mem pr' mem' different => apart pr ((owners c hc).2.1 mem)
            pr' ((owners c hc).2.1 mem') different)
      refine ⟨Q, fun _ => ⟨qStart, qEnd, qFour, qCuts, qRaw, qNormal, ?_⟩⟩
      simpa only [piece, loss, Nat.add_assoc] using count
    · exact ⟨source.p1218_emptyRun Finset.univ, fun member => (hc member).elim⟩
  choose runs runFacts using localRuns
  let G := selected.image carrier
  have injective : Function.Injective carrier := original_component_carrier_injective source L
  have cardG : G.card = selected.card := Finset.card_image_of_injective selected injective
  have selectFamily := q1217_original_layer_selected_selectFamily N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) selected
  have selectTerminal := q1217_original_layer_selected_selectTerminal N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) selected
  have owner (A : Finset source.Atom) (hA : A ∈ G) :
      ∃ c : Component, c ∈ selected ∧ carrier c = A := Finset.mem_image.mp hA
  let Q : Finset source.Atom → source.proposition1217Run := fun A =>
    if hA : A ∈ G then runs (Classical.choose (owner A hA))
    else source.p1218_emptyRun Finset.univ
  have recorded (c : Component) (hc : c ∈ selected) : Q (carrier c) = runs c := by
    have hA : carrier c ∈ G := Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have same : Classical.choose (owner (carrier c) hA) = c :=
      injective (Classical.choose_spec (owner (carrier c) hA)).2
    simp only [Q, dite_eq_left hA, same]
  let f := fun A : Finset source.Atom => (Q A).fourCount
  let g := fun A : Finset source.Atom => ctx.goodCount ((Q A).steps.map piece)
  obtain ⟨R, rStart, rEnd, rFour, rCuts, rRaw, rNormal, rCredit⟩ :=
    q1217_selected_original_choice_three_assembly N.wellFormed.linePathWellFormed
      selectFamily selectTerminal ctx Q f g (by
        intro A hA
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨qStart, qEnd, _qFour, qCuts, qRaw, qNormal, _count⟩ := runFacts c hc
        refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
        · simpa only [← recorded c hc] using qStart
        · simpa only [← recorded c hc] using qEnd
        · simpa only [← recorded c hc] using qCuts
        · simpa only [← recorded c hc] using qRaw
        · simpa only [← recorded c hc, piece] using qNormal)
  have fourBound : G.sum f ≤ selected.card := by
    calc
      G.sum f ≤ ∑ A ∈ G, 1 := Finset.sum_le_sum (by
        intro A hA
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
        simpa only [f, recorded c hc] using (runFacts c hc).2.2.1)
      _ = G.card := by simp
      _ = selected.card := cardG
  have sumScores : G.sum g = ∑ c ∈ selected, g (carrier c) :=
    Finset.sum_image injective.injOn
  have familyBound : family.card ≤ G.sum g + loss * selected.card := by
    calc
      family.card = ∑ c ∈ selected, (fiber c).card := cardinal
      _ ≤ ∑ c ∈ selected, (g (carrier c) + loss) := Finset.sum_le_sum (by
        intro c hc
        simpa only [g, recorded c hc] using (runFacts c hc).2.2.2.2.2.2)
      _ = (∑ c ∈ selected, g (carrier c)) + loss * selected.card := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ = G.sum g + loss * selected.card := by rw [sumScores]
  refine ⟨selected, fiber, R, cardinal, owners, covers, disjoint, ?_⟩
  intro _G
  exact ⟨cardG, selectFamily, selectTerminal, rStart, rEnd, rFour.trans_le fourBound,
    rCuts, rRaw, rNormal, familyBound.trans (Nat.add_le_add_right rCredit _)⟩

end Boltzmann.HardSphere
