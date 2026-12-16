module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerSmallBottomChoiceTwoRootLedger
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerLiteralComplementTail
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudget
public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoWord

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
noncomputable section

theorem c12_recLarge_same_owner_small_bottom_choice_two_completion_expense
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {d : ℕ} {epsilon : ℝ}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let S : Finset M.Atom := Finset.univ \ Y
    let D := R.atomsThinIio bot
    let U := S \ D
    let Nzbot := M.p1211ComponentNumber A X
    let positive := C12ChoiceTwo.positiveClusters source.molecule one
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    ∃ roots : Finset (source.molecule.data.ExactLayerCluster one),
      roots ⊆ positive ∧ roots.card = Nzbot ∧
      ∃ C : C12ChoiceTwo.Chain N.data epsilon
          (C12ChoiceTwo.physicalSupport input trace) Finset.univ ∅,
        Fintype.card C.Q = (positive \ roots).card ∧
        r ≤ (parameters.recollisionCap : ℝ) *
          ((Fintype.card C.Q : ℝ) + (roots.card : ℝ)) ∧
        (roots.card : ℝ) < K.cFive⁻¹ * r ∧
        C.fourTotal + GoodnessContext.emptyEndCount M ≤
          roots.card + M.bondComponentNumber U +
            source.molecule.data.layers.rootLineNumber + trace.stepCount
:= by
  intro M R bot X A Y S D U Nzbot positive r
  have ledger := c12_recLarge_same_owner_small_bottom_choice_two_root_ledger
    source N trace member input one forest L K indices actual smallBottom
  dsimp only at ledger
  rcases ledger with ⟨_count, _region, roots, subset, _injective, _image,
    rootCard, _union, Cprefix, prefixFour, prefixCard, credit, small⟩
  have tail := c12_recLarge_same_selected_owner_complement_tail
    source N trace one L parameters.recollisionCap K indices actual
    member.2.noTwoOvSegments bot
  dsimp only at tail
  rcases tail with ⟨T, startRead, _noThirtyThreeB, _noFortyFour, shapes,
    _componentShapes, _fourRead, fourBound, _run⟩
  let badFull : Finset (M.BondComponent Finset.univ) :=
    Finset.univ.filter fun c =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c,
        M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ S
  have badFullLe : badFull.card ≤ M.bondComponentNumber Finset.univ := by
    calc
      badFull.card ≤ (Finset.univ : Finset (M.BondComponent Finset.univ)).card :=
        Finset.card_le_card (by intro c _member; exact Finset.mem_univ c)
      _ = M.bondComponentNumber Finset.univ := by
        simp only [Finset.card_univ, bondComponentNumber]
  have globalBudget : M.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount M ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount :=
    q97_qualified_prefix_component_empty_budget parameters family source member trace
  have tailFour : T.fourCount ≤ M.bondComponentNumber U + badFull.card := fourBound
  have tailBudget : T.fourCount + GoodnessContext.emptyEndCount M ≤
      M.bondComponentNumber U + source.molecule.data.layers.rootLineNumber +
        trace.stepCount := by
    omega
  have remainingRead : T.toproposition1217Run.remaining = ∅ := T.complete
  let suffixRaw : C12ChoiceTwo.Chain N.data epsilon
      (C12ChoiceTwo.physicalSupport input trace)
      T.toproposition1217Run.start T.toproposition1217Run.remaining :=
    C12ChoiceTwo.Chain.ofRun T.toproposition1217Run shapes
  let suffix : C12ChoiceTwo.Chain N.data epsilon
      (C12ChoiceTwo.physicalSupport input trace) S ∅ :=
    (suffixRaw.castSource startRead).castTarget remainingRead
  have suffixFour : suffix.fourTotal = T.fourCount := by
    change suffixRaw.fourTotal = T.fourCount
    exact C12ChoiceTwo.Chain.fourTotal_ofRun T.toproposition1217Run shapes
  have suffixCard : Fintype.card suffix.Q = 0 := by
    change Fintype.card suffixRaw.Q = 0
    exact C12ChoiceTwo.Chain.card_ofRun T.toproposition1217Run shapes
  let C := Cprefix.append suffix
  have Cfour : C.fourTotal = Cprefix.fourTotal + T.fourCount := by
    change (Cprefix.append suffix).fourTotal = _
    rw [C12ChoiceTwo.Chain.fourTotal_append, suffixFour]
  have Ccard : Fintype.card C.Q = Fintype.card Cprefix.Q := by
    change Fintype.card (Cprefix.append suffix).Q = _
    rw [C12ChoiceTwo.Chain.card_append, suffixCard, Nat.add_zero]
  refine ⟨roots, subset, rootCard, C, Ccard.trans prefixCard, ?_, small, ?_⟩
  · simpa only [Ccard] using credit
  · omega


/-- The same completion expense from the source facts it reads: NoTwo,
Clause B, nonempty lifespans and the recollision caps of `one`. -/
theorem c12_recLarge_same_owner_small_bottom_choice_two_completion_expense_of_facts
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {d : ℕ} {epsilon : ℝ}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (input : QualifiedSourceInput source family d epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let S : Finset M.Atom := Finset.univ \ Y
    let D := R.atomsThinIio bot
    let U := S \ D
    let Nzbot := M.p1211ComponentNumber A X
    let positive := C12ChoiceTwo.positiveClusters source.molecule one
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    ∃ roots : Finset (source.molecule.data.ExactLayerCluster one),
      roots ⊆ positive ∧ roots.card = Nzbot ∧
      ∃ C : C12ChoiceTwo.Chain N.data epsilon
          (C12ChoiceTwo.physicalSupport input trace) Finset.univ ∅,
        Fintype.card C.Q = (positive \ roots).card ∧
        r ≤ (parameters.recollisionCap : ℝ) *
          ((Fintype.card C.Q : ℝ) + (roots.card : ℝ)) ∧
        (roots.card : ℝ) < K.cFive⁻¹ * r ∧
        C.fourTotal + GoodnessContext.emptyEndCount M ≤
          roots.card + M.bondComponentNumber U +
            source.molecule.data.layers.rootLineNumber + trace.stepCount
:= by
  intro M R bot X A Y S D U Nzbot positive r
  have ledger := c12_recLarge_same_owner_small_bottom_choice_two_root_ledger_of_facts
    source N trace sourceNoTwo input one caps forest L K indices actual smallBottom
  dsimp only at ledger
  rcases ledger with ⟨_count, _region, roots, subset, _injective, _image,
    rootCard, _union, Cprefix, prefixFour, prefixCard, credit, small⟩
  have tail := c12_recLarge_same_selected_owner_complement_tail
    source N trace one L parameters.recollisionCap K indices actual
    sourceNoTwo bot
  dsimp only at tail
  rcases tail with ⟨T, startRead, _noThirtyThreeB, _noFortyFour, shapes,
    _componentShapes, _fourRead, fourBound, _run⟩
  let badFull : Finset (M.BondComponent Finset.univ) :=
    Finset.univ.filter fun c =>
      (∀ a ∈ M.toyBondComponentAtoms Finset.univ c,
        M.degreeIn Finset.univ a = 4) ∧
      M.toyBondComponentAtoms Finset.univ c ⊆ S
  have badFullLe : badFull.card ≤ M.bondComponentNumber Finset.univ := by
    calc
      badFull.card ≤ (Finset.univ : Finset (M.BondComponent Finset.univ)).card :=
        Finset.card_le_card (by intro c _member; exact Finset.mem_univ c)
      _ = M.bondComponentNumber Finset.univ := by
        simp only [Finset.card_univ, bondComponentNumber]
  have globalBudget : M.bondComponentNumber Finset.univ + GoodnessContext.emptyEndCount M ≤
      source.molecule.data.layers.rootLineNumber + trace.stepCount :=
    (q97_actual_prefix_component_empty_growth trace).trans
      (Nat.add_le_add_right (source.molecule.data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber
        source.molecule.wellFormed clauseB lifespans) trace.stepCount)
  have tailFour : T.fourCount ≤ M.bondComponentNumber U + badFull.card := fourBound
  have tailBudget : T.fourCount + GoodnessContext.emptyEndCount M ≤
      M.bondComponentNumber U + source.molecule.data.layers.rootLineNumber +
        trace.stepCount := by
    omega
  have remainingRead : T.toproposition1217Run.remaining = ∅ := T.complete
  let suffixRaw : C12ChoiceTwo.Chain N.data epsilon
      (C12ChoiceTwo.physicalSupport input trace)
      T.toproposition1217Run.start T.toproposition1217Run.remaining :=
    C12ChoiceTwo.Chain.ofRun T.toproposition1217Run shapes
  let suffix : C12ChoiceTwo.Chain N.data epsilon
      (C12ChoiceTwo.physicalSupport input trace) S ∅ :=
    (suffixRaw.castSource startRead).castTarget remainingRead
  have suffixFour : suffix.fourTotal = T.fourCount := by
    change suffixRaw.fourTotal = T.fourCount
    exact C12ChoiceTwo.Chain.fourTotal_ofRun T.toproposition1217Run shapes
  have suffixCard : Fintype.card suffix.Q = 0 := by
    change Fintype.card suffixRaw.Q = 0
    exact C12ChoiceTwo.Chain.card_ofRun T.toproposition1217Run shapes
  let C := Cprefix.append suffix
  have Cfour : C.fourTotal = Cprefix.fourTotal + T.fourCount := by
    change (Cprefix.append suffix).fourTotal = _
    rw [C12ChoiceTwo.Chain.fourTotal_append, suffixFour]
  have Ccard : Fintype.card C.Q = Fintype.card Cprefix.Q := by
    change Fintype.card (Cprefix.append suffix).Q = _
    rw [C12ChoiceTwo.Chain.card_append, suffixCard, Nat.add_zero]
  refine ⟨roots, subset, rootCard, C, Ccard.trans prefixCard, ?_, small, ?_⟩
  · simpa only [Ccard] using credit
  · omega

end
end Boltzmann.HardSphere.Proposition97Qualified
