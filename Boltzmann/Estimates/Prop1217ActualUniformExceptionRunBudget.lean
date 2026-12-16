module

public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRun
public import Boltzmann.Estimates.Prop1217ActualUniformChoiceThreeRun
public import Boltzmann.Estimates.Prop1217SelectedOriginalChoiceThreeAssembly
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamily
public import Boltzmann.Estimates.Prop1217OriginalExceptionNumericAbsorption

/-!
# SAME original family Runs on a whole physical cell

On a nonempty original support, one actual state supplies only the
geometric Choice1 Run construction. Its selected components, pair fibers
and literal ledger are retained, and the SAME chosen pairs receive their
original uniform port certificates again. No singleton good count is
transported to the whole cell.

The uniform component Choice3 producer pays these SAME fibers in the
whole original context. Terminal SELECT assembles one original normal
Run, with the unchanged completed-layer Gamma loss. The actual free-output
consumer reads the NEW corrected bad indices on its native cell and the
literal original-state preimage of that cell. Empty original supports
remain an explicit branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Two actual original Runs for one uniform physical family, sharing
the SAME selected components and the original Choice1 pair ledger. -/
structure ActualUniformOriginalChoice13Runs
    (data : MoleculeData) (L : Finset data.incidence.Atom) {d : ℕ}
    (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence))
    (family : Finset (data.incidence.Atom × data.incidence.Atom)) (gamma : ℕ) where
  selected : Finset (data.incidence.BondComponent L)
  fiber : data.incidence.BondComponent L → Finset (data.incidence.Atom × data.incidence.Atom)
  pair : data.incidence.BondComponent L → data.incidence.Atom × data.incidence.Atom
  oneParts : data.incidence.BondComponent L → data.incidence.proposition1217Run
  ledger : List (data.incidence.BondComponent L × Finset data.incidence.Atom)
  one : data.incidence.proposition1217Run
  three : data.incidence.proposition1217Run
  fiberCardinality : family.card = ∑ c ∈ selected, (fiber c).card
  fiberOwners : ∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
    ∀ pr ∈ fiber c, pr.1 ∈ data.incidence.componentOfClass L c ∧
      pr.2 ∈ data.incidence.componentOfClass L c
  fiberCovers : ∀ pr ∈ family, ∃ c ∈ selected, pr ∈ fiber c
  fiberDisjoint : ∀ c c', c ≠ c' → Disjoint (fiber c) (fiber c')
  pairFacts : ∀ c ∈ selected,
    pair c ∈ fiber c ∧
    data.incidence.ActualUniformStrongPairPorts D support (pair c).1 (pair c).2 ∧
    data.incidence.PrimitivePair data.layers (pair c).1 (pair c).2 ∧
    (oneParts c).start = Finset.univ ∧
    (oneParts c).remaining = Finset.univ \ data.incidence.componentOfClass L c ∧
    (oneParts c).fourCount = 0 ∧
    (oneParts c).steps.head? = some (Finset.univ, {(pair c).1, (pair c).2}) ∧
    data.incidence.PieceIsFortyFour Finset.univ {(pair c).1, (pair c).2} ∧
    (oneParts c).steps.countP
      (fun sa => decide (data.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
    (∀ sa ∈ (oneParts c).steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
      data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
    (∀ sa ∈ (oneParts c).steps, sa.2 ⊆ data.incidence.componentOfClass L c)
  carrierCardinality : (selected.image (data.incidence.componentOfClass L)).card = selected.card
  selectFamily : data.incidence.proposition1218StageThreeSelectFamily Finset.univ L
    (selected.image (data.incidence.componentOfClass L))
  selectTerminal : data.incidence.proposition1218StageThreeSelectTerminal Finset.univ L
    (selected.image (data.incidence.componentOfClass L))
  ledgerComponents : (ledger.map Prod.fst).toFinset = selected
  ledgerNodup : (ledger.map Prod.fst).Nodup
  ledgerMasks : ∀ entry ∈ ledger, entry.1 ∈ selected ∧
    entry.2 ⊆ ((selected.image (data.incidence.componentOfClass L)).erase
      (data.incidence.componentOfClass L entry.1)).biUnion id
  oneStart : one.start = Finset.univ
  oneEnd : one.remaining = Finset.univ \
    (selected.image (data.incidence.componentOfClass L)).biUnion id
  oneFour : one.fourCount = 0
  oneCount : one.steps.countP
    (fun sa => decide (data.incidence.PieceIsFortyFour sa.1 sa.2)) = selected.card
  oneSteps : one.steps = ledger.flatMap (fun entry =>
    (oneParts entry.1).steps.map (fun sa => (sa.1 \ entry.2, sa.2)))
  oneCuts : ∀ sa ∈ one.steps,
    sa.2 ⊆ (selected.image (data.incidence.componentOfClass L)).biUnion id
  oneRaw : ∀ sa ∈ one.steps,
    (data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∨
      data.incidence.PieceIsFortyFour sa.1 sa.2
  oneNormal : ∀ sa ∈ one.steps,
    (((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∨
      ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFortyFour
  heads : ∀ entry ∈ ledger,
    data.incidence.ActualUniformStrongPairPorts D support (pair entry.1).1 (pair entry.1).2 ∧
    data.incidence.PrimitivePair data.layers (pair entry.1).1 (pair entry.1).2 ∧
    (Finset.univ \ entry.2, {(pair entry.1).1, (pair entry.1).2}) ∈ one.steps ∧
    data.incidence.PieceIsFortyFour (Finset.univ \ entry.2)
      {(pair entry.1).1, (pair entry.1).2} ∧
    ((CutComponent.remainderOf data.incidence (Finset.univ \ entry.2)).piece
      {(pair entry.1).1, (pair entry.1).2}).IsFortyFour
  threeStart : three.start = Finset.univ
  threeEnd : three.remaining = Finset.univ \
    (selected.image (data.incidence.componentOfClass L)).biUnion id
  threeFour : three.fourCount ≤ selected.card
  threeCuts : ∀ sa ∈ three.steps,
    sa.2 ⊆ (selected.image (data.incidence.componentOfClass L)).biUnion id
  threeRaw : ∀ sa ∈ three.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
    data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
    data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  threeNormal : ∀ sa ∈ three.steps,
    ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsTwo ∨
    ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThree ∨
    ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsFour ∨
    ((CutComponent.remainderOf data.incidence sa.1).piece sa.2).IsThirtyThreeA
  familyBound : family.card ≤
    (GoodnessContext.mk D.eps support data.links data.layers : GoodnessContext d data.incidence).goodCount
      (three.steps.map (fun sa =>
        (CutComponent.remainderOf data.incidence sa.1).piece sa.2)) +
      (2 * gamma + 2) * selected.card
  localGain : upsilon d ^ 2 /
    (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ))) * (family.card : ℝ) ≤
    max (upsilon d / 2 * (selected.card : ℝ))
      (proposition1217Gain d
        ((GoodnessContext.mk D.eps support data.links data.layers : GoodnessContext d data.incidence).goodCount
          (three.steps.map (fun sa =>
            (CutComponent.remainderOf data.incidence sa.1).piece sa.2))) three.fourCount)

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

/-- Construct both original Runs on the SAME selected components.
The actual reference state is used only for Choice1's geometric replay;
all Choice3 credit and all retained pair certificates use the whole cell. -/
theorem q1217_uniform_completed_original_family_choice13_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    support = ∅ ∨ Nonempty
      (ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
        D support family parameters.recollisionCap) := by
  classical
  by_cases live : support.Nonempty
  · obtain ⟨z, hz⟩ := live
    let D₀ := q1217PhysicalStateData D z
    have pointEvidence : ∀ pr ∈ family,
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D₀ pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        (GoodnessContext.mk D₀.eps {((fun e => (D₀.x e, D₀.v e)), D₀.t)}
          N.data.links N.data.layers : GoodnessContext d N.data.incidence).ChoiceThreePortPair
            pr.1 pr.2 := by
      intro pr mem
      obtain ⟨certificate, primitive⟩ := evidence pr mem
      have evaluated := certificate.atState z hz
      exact ⟨q1217_actual_strong_pair_ports_strongly_degenerate
          N.data N.wellFormed regular D₀ primitive evaluated,
        primitive, q1217_actual_strong_pair_ports_choice_three N.data D₀ evaluated⟩
    obtain ⟨selected, fiber, pair, oneParts, ledger, one,
      cardinal, owners, covers, disjoint, oneFacts,
      cardG, selectFamily, selectTerminal, ledgerSet, ledgerNodup, masks,
      oneStart, oneEnd, oneFour, oneCount, oneSteps, oneCuts, oneRaw, oneNormal, oldHeads⟩ :=
      q1217_completed_original_family_choice_one_run M N member trace layer
        regular full noTwo D₀ family onLayer pointEvidence
    let L := N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)
    let Component := N.data.incidence.BondComponent L
    let carrier := N.data.incidence.componentOfClass L
    let source := N.data.incidence
    let ctx : GoodnessContext d source := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let piece := fun sa : Finset source.Atom × Finset source.Atom =>
      (CutComponent.remainderOf source sa.1).piece sa.2
    let loss := 2 * parameters.recollisionCap + 2
    let G := selected.image carrier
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
          q1217_uniform_completed_original_component_choice_three_run M N member chosen
            trace completed layer present c regular full noTwo D support constant
            (fiber c) (owners c hc).2.2
            (fun pr mem => evidence pr ((owners c hc).2.1 mem))
            (fun pr mem pr' mem' different => apart pr ((owners c hc).2.1 mem)
              pr' ((owners c hc).2.1 mem') different)
        refine ⟨Q, fun _ => ⟨qStart, qEnd, qFour, qCuts, qRaw, qNormal, ?_⟩⟩
        simpa only [piece, loss, Nat.add_assoc] using count
      · exact ⟨source.p1218_emptyRun Finset.univ, fun member => (hc member).elim⟩
    choose runs runFacts using localRuns
    have injective : Function.Injective carrier := original_component_carrier_injective source L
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
    obtain ⟨three, threeStart, threeEnd, threeFour, threeCuts, threeRaw, threeNormal, credit⟩ :=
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
    have count : family.card ≤ ctx.goodCount (three.steps.map piece) + loss * selected.card :=
      familyBound.trans (Nat.add_le_add_right credit _)
    have four : three.fourCount ≤ selected.card := threeFour.trans_le fourBound
    have numeric := q1217_choice13_local_gain_numeric d parameters.recollisionCap
      family.card selected.card (ctx.goodCount (three.steps.map piece)) three.fourCount count four
    refine Or.inr ⟨{
      selected := selected
      fiber := fiber
      pair := pair
      oneParts := oneParts
      ledger := ledger
      one := one
      three := three
      fiberCardinality := cardinal
      fiberOwners := owners
      fiberCovers := covers
      fiberDisjoint := disjoint
      pairFacts := ?_
      carrierCardinality := cardG
      selectFamily := selectFamily
      selectTerminal := selectTerminal
      ledgerComponents := ledgerSet
      ledgerNodup := ledgerNodup
      ledgerMasks := masks
      oneStart := oneStart
      oneEnd := oneEnd
      oneFour := oneFour
      oneCount := oneCount
      oneSteps := oneSteps
      oneCuts := oneCuts
      oneRaw := oneRaw
      oneNormal := oneNormal
      heads := ?_
      threeStart := threeStart
      threeEnd := threeEnd
      threeFour := four
      threeCuts := threeCuts
      threeRaw := threeRaw
      threeNormal := threeNormal
      familyBound := count
      localGain := numeric }⟩
    · intro c hc
      obtain ⟨prMember, _strong, primitive, _singletonChoiceThree,
        start, finished, partFour, head, shape, partCount, tail, cuts⟩ := oneFacts c hc
      exact ⟨prMember, (evidence (pair c) ((owners c hc).2.1 prMember)).1,
        primitive, start, finished, partFour, head, shape, partCount, tail, cuts⟩
    · intro entry member
      have hc := (masks entry member).1
      have prMember := (oneFacts entry.1 hc).1
      obtain ⟨certificate, primitive⟩ := evidence (pair entry.1) ((owners entry.1 hc).2.1 prMember)
      exact ⟨certificate, primitive, oldHeads entry member⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp live)

end
end Boltzmann.HardSphere
