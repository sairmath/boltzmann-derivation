module

public import Boltzmann.Estimates.Prop1215OptionTwoActualInnerTally
public import Boltzmann.Estimates.Prop1215OptionTwoActualOuterTally

/-!
# One original complete tally for the actual Option 2 execution

Construct the actual inner component chronology and terminal UP, and the
actual complementary outer UP/DOWN. Their literal free-first composition
is a single complete original tally. Four is charged to original G and
the three original source component budgets; no native tally is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The original Option 2 geometry produces a complete original tally
by literal replay of its two actual branches, with exact additive Four
count and the three original source charges. This does not yet assert a
physical weak-gain bound or the per-original-V-atom shape condition. -/
theorem q1215_option2_actual_complete_tally_source_cost
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let free := generalCutOutputData data wf first true
    let fixed := generalCutOutputData data wf first false
    let freeAtoms := generalCutOutputAtomEquiv data wf first true
    let fixedAtoms := generalCutOutputAtomEquiv data wf first false
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    ∃ (inner : free.incidence.proposition1217Tally) (outer : fixed.incidence.proposition1217Tally)
        (P : data.incidence.proposition1217Run) (Q T : data.incidence.proposition1217Tally),
      inner.start = Finset.univ ∧ outer.start = Finset.univ ∧
      P.start = Finset.univ ∧ P.remaining = firstᶜ ∧
      P.steps = inner.steps.map (fun sa => (Finset.univ \ (first \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      Q.start = firstᶜ ∧ Q.steps = outer.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
      T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
      T.fourCount = inner.fourCount + outer.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ data.incidence.definition1214LayerG hbond R lower upper Y +
        data.incidence.bondComponentNumber (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) +
        data.incidence.bondComponentNumber (R.atomsThinIoi upper) +
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  intro hbond first free fixed freeAtoms fixedAtoms freeDecode fixedDecode
  obtain ⟨_U, _last, _W, _entries, _upSteps, _upFin, _upT, inner,
      _uWhole, _uLower, _execution, _wWhole, _wLower, _wUpper, _entryShapes, _fourSum,
      _upRun, _upFinish, _upStart, _upRecorded, innerStart, _innerCost, innerNoB, innerNo44, innerBudget⟩ :=
    q1215_option2_actual_inner_tally_source_cost data wf regular noTwo full R empty ordered
      lower upper loHi Y yMiddle forest
  have same : firstᶜᶜ = first := by ext a; simp
  have outerResult := q1215_option2_actual_outer_tally data wf regular noTwo full R empty ordered lower upper loHi Y
  dsimp only at outerResult
  rw [same] at outerResult
  obtain ⟨_outerUpSteps, _outerUpFin, _outerUpT, _downFin, _t, _f, _p, _downT,
      _outerP, _outerQ, outer, sourceOuter,
      _upRun, _upFinish, _upStart, _upRecorded, _downRun, _downFinish, _downStart, _downFour,
      _pStart, _pEnd, _pSteps, _qStart, _qSteps, outerStart, _outerSteps, _cost, outerNoB, outerNo44,
      _sourceStart, _sourceSteps, sourceFour, _sourceNoB, _sourceNo44, outerBudget, _sourceShapes⟩ := outerResult
  have composition := q1215_actual_cut_tallies_compose_no_exceptional data wf regular firstᶜ
  dsimp only at composition
  rw [same] at composition
  obtain ⟨P, Q, T, pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44, shapes⟩ :=
    composition inner outer innerStart innerNoB innerNo44 outerStart outerNoB outerNo44
  refine ⟨inner, outer, P, Q, T, innerStart, outerStart,
    pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44, ?_, shapes⟩
  rw [cost, ← sourceFour]
  have outerCost : sourceOuter.fourCount ≤ data.incidence.bondComponentNumber (R.atomsThinIoi upper) +
      (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
        data.incidence.toyBondComponentAtoms Finset.univ c ⊆ firstᶜ)).card := by
    convert outerBudget using 1
    congr 1
  omega

end Boltzmann.HardSphere
