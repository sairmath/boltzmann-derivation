module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerLiteralComplementDirections
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext

/-!
# Complete the same selected literal complement

The direction producer supplies the current UP/DOWN entry conditions on
exactly the original complement. The existing physical mixed execution
then constructs one complete original tally. Its recorded pieces produce
a legal tail after the literal original prefix, with unchanged restriction.

The Four charge retains both original source terms. Numeric absorption,
J1 gain and assembly of the final whole word remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
theorem c12_recLarge_same_selected_owner_complement_tail
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one L Gamma K indices)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (plus : ThinLayer N.data.layers.bounds) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot plus
    let Y := M.p1211MarkedUnion A X
    let S : Finset M.Atom := Finset.univ \ Y
    let D := R.atomsThinIio bot
    let U := S \ D
    ∃ T : M.proposition1217Tally,
      T.start = S ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ C ∈ q1217TallyComponents T,
        C.IsTwo ∨ C.IsThree ∨ C.IsFour ∨ C.IsThirtyThreeA) ∧
      GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
      T.fourCount ≤ M.bondComponentNumber U +
        (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
          (∀ a ∈ M.toyBondComponentAtoms Finset.univ c,
            M.degreeIn Finset.univ a = 4) ∧
          M.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      ∀ (d : ℕ) (prefix_ : M.CutMolecule)
        (restriction : Set (Definition73RealAssociatedVariables d M)),
        let tree := OperationTree.ofCuts M (Definition73RealAssociatedVariables d M)
          (T.steps.map Prod.snd) prefix_.length
        let branch := OperationTree.branchOfCuts M (Definition73RealAssociatedVariables d M)
          (T.steps.map Prod.snd) prefix_.length
        let state : OperationTree.State M (Definition73RealAssociatedVariables d M) :=
          ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨prefix_ ++ q1217TallyComponents T, restriction⟩ := by
  classical
  intro M R bot X A Y S D U
  have regular : M.IsRegular := M.isRegular_of_isFull actual.full
  have noTwo : M.NoTwoOvSegments := q1218_actual_prefix_noTwo trace sourceNoTwo
  obtain ⟨_downInside, inside, _partition, _apart, _remaining, noTop, noBottom⟩ :=
    c12_recLarge_same_selected_owner_complement_directions
      source N trace one L Gamma K indices actual plus
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT,
      _upOriginal, _downOriginal, _fixedT, T,
      _upRun, _upEmpty, _upStart, _recorded, _downRun, _downEmpty, _downStart, _downFour,
      _pStart, _pEnd, _pSteps, _qStart, _qSteps, _fixedStart, _fixedSteps, _fixedFour,
      _fixedNoB, _fixedNo44, start, _originalSteps, _originalFour, noB, no44, cost, shapes⟩ :=
    q1215_actual_current_up_down_source_tally N.data N.wellFormed regular noTwo
      S U inside noTop noBottom
  refine ⟨T, start, noB, no44, shapes, ?_, ?_, cost, ?_⟩
  · intro C member
    obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp member
    rcases shapes sa inSteps with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff M
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff M
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff M
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff M
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr pairA)))
  · exact q1217_actual_tally_context_four_count N.wellFormed.linePathWellFormed
      N.wellFormed.parentAcyclic regular T
  · intro d prefix_ restriction
    have tail := q1217_actual_tally_operation_after_prefix
      (Definition73RealAssociatedVariables d M) T prefix_ restriction
    simpa only [start] using tail

end Boltzmann.HardSphere.Proposition97Qualified
