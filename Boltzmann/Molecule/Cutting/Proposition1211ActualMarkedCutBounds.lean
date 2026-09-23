import Boltzmann.Molecule.Cutting.Proposition1210MarkedCutNoTwo
import Boltzmann.Molecule.Cutting.Proposition1210MarkedCutMultigraph
import Boltzmann.Molecule.Cutting.Proposition1210ActualFourCount
import Boltzmann.Molecule.Cutting.Proposition1210MarkedSubset

/-!
# Proposition 12.11's two actual marked-cut bounds

The Proposition 12.10 molecule is the real standalone free output of the
cut of `p1211MarkedUnion`.  Its two subsets are the decoded thin upper and
lower parts, and its `p1210Hypotheses` record is built from the original
well-formed, full and NoTwo data and the proved thin-split lemmas.

One complete legal UP run is chosen.  Its actual `{4}` atoms and actual
`{33A}` pieces are the two real count variables in (12.21).  The numerical
inequalities are proved on that same run and passed to `p1211_1221`; neither
the target hypotheses, a count conclusion, nor the run is an input.

-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The true marked free output satisfies Proposition 12.10's complete
hypothesis record.  `full` is the printed original source condition and
`noTwo` is Proposition 10.4(2), not a target-output assumption. -/
theorem p1211MarkedFreeOutput_p1210Hypotheses
    (data : MoleculeData) (wf : data.WellFormed)
    (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (Rf : data.layers.Refinement) (gamma : ℕ)
    (hwf : Rf.WellFormed wf.bondOrientation gamma)
    (hmono : data.layers.ParentLayersMonotone)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (zetaBot zeta zetaPlus : ThinLayer data.layers.bounds)
    (hsplit : A =
      Rf.atomsAtThin zetaPlus ∪ Rf.atomsThinIcc zetaBot zeta)
    (hlt : zeta.Lt zetaPlus) :
    let Y := data.incidence.p1211MarkedUnion A X
    let U := Y ∩ Rf.atomsAtThin zetaPlus
    let D := Y ∩ Rf.atomsThinIcc zetaBot zeta
    let F := (data.p1211MarkedFreeOutput wf A X).incidence
    let hF := data.p1211MarkedFreeOutput_wellFormed wf A X
    F.p1210Hypotheses hF.bondOrientation
      (data.p1211MarkedCutLift wf A X U)
      (data.p1211MarkedCutLift wf A X D) := by
  let M := data.incidence
  let Y := M.p1211MarkedUnion A X
  let U := Y ∩ Rf.atomsAtThin zetaPlus
  let D := Y ∩ Rf.atomsThinIcc zetaBot zeta
  let F := (data.p1211MarkedFreeOutput wf A X).incidence
  let hF := data.p1211MarkedFreeOutput_wellFormed wf A X
  let up := data.p1211MarkedCutLift wf A X U
  let down := data.p1211MarkedCutLift wf A X D
  have noFixedY : ∀ p : M.Port, M.portAtom p ∈ Y →
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed := by
    intro p _
    exact M.isFull_iff_no_fixedEnd.mp full _
  have thin := data.p1211MarkedFreeOutput_actual_thin_split_with_noTwo
    wf noTwo Rf gamma hwf hmono A X zetaBot zeta zetaPlus
      hsplit hlt noFixedY
  dsimp only at thin ⊢
  obtain ⟨noTwoF, _forestSource, fullF, cover, disjoint,
    noParent, _componentCount, _completeRun⟩ := thin
  have forestF : F.IsForestIn hF.bondOrientation up :=
    (data.p1211MarkedCut_actual_thin_bond_transport wf
      Rf gamma hwf A X zetaBot zeta zetaPlus).1
  exact {
    linePath := hF.linePathWellFormed
    acyclic := hF.parentAcyclic
    regular := F.isRegular_of_isFull fullF
    topPorts := hF.atomsHaveTwoTopPorts
    bottomPorts := hF.atomsHaveTwoBottomPorts
    prop104Two := noTwoF
    split := {
      full := fullF
      cover := cover
      disjoint := disjoint
      upIsForest := forestF
      no_down_parent := noParent } }

/-- Actual (12.21).  The counts are exactly the `{4}` atoms and `{33A}`
pieces produced by **one** complete legal UP execution of the true marked
free cut.  The second estimate first compares the native lower cyclic count
with its source count through the literal bond multigraph equivalence, then
uses the already proved four-lines-per-output assignment. -/
theorem p1211_actualMarkedCut_1221
    (data : MoleculeData) (wf : data.WellFormed)
    (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (Rf : data.layers.Refinement) (gamma : ℕ)
    (hwf : Rf.WellFormed wf.bondOrientation gamma)
    (hmono : data.layers.ParentLayersMonotone)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (hXcyclic : ∀ j : J,
      data.incidence.IsCyclic wf.bondOrientation (X j))
    (zetaBot zeta zetaPlus : ThinLayer data.layers.bounds)
    (hsplit : A =
      Rf.atomsAtThin zetaPlus ∪ Rf.atomsThinIcc zetaBot zeta)
    (hlt : zeta.Lt zetaPlus) :
    let B := Rf.atomsThinIcc zetaBot zeta
    let F := (data.p1211MarkedFreeOutput wf A X).incidence
    ∃ R : F.p1210Run,
      R.finalState.remaining = ∅ ∧
        ((F.p1210FourAtoms
          (RawIncidence.p1210StepState R.length R.state)
          (RawIncidence.p1210StepPiece R.length R.piece)).card : ℝ) ≤
            (data.incidence.p1211ComponentNumber A X : ℝ) ∧
          (data.incidence.p1211ComponentNumber B X : ℝ) / 4 ≤
            ((F.p1210ActualThirtyThreeAPieces R).card : ℝ) := by
  let M := data.incidence
  let B := Rf.atomsThinIcc zetaBot zeta
  let Y := M.p1211MarkedUnion A X
  let U := Y ∩ Rf.atomsAtThin zetaPlus
  let D := Y ∩ B
  let F := (data.p1211MarkedFreeOutput wf A X).incidence
  let hF := data.p1211MarkedFreeOutput_wellFormed wf A X
  let up := data.p1211MarkedCutLift wf A X U
  let down := data.p1211MarkedCutLift wf A X D
  have h : F.p1210Hypotheses hF.bondOrientation up down :=
    data.p1211MarkedFreeOutput_p1210Hypotheses wf full noTwo
      Rf gamma hwf hmono A X zetaBot zeta zetaPlus hsplit hlt
  obtain ⟨R, hfin⟩ := data.p1211MarkedFreeOutput_exists_complete_up wf A X
  dsimp only
  refine ⟨R, hfin, ?_⟩
  have hBA : B ⊆ A := by
    rw [hsplit]
    exact Finset.subset_union_right
  have hsourceSplit : Y = U ∪ D :=
    M.p1211_markedUnion_split Rf A X zetaBot zeta zetaPlus hsplit
  have hforestSource : M.IsForestIn wf.bondOrientation U :=
    M.p1211_yUp_isForest Rf wf.bondOrientation gamma hwf Y zetaPlus
  have hparentSource : ∀ a ∈ D, ∀ b ∈ U, ¬ M.Parent a b :=
    M.p1211_yDown_not_parent_yUp Rf wf.bondOrientation gamma hwf hmono
      Y zetaBot zeta zetaPlus hlt
  have hD : D ⊆ Y := Finset.inter_subset_left
  have hprop : M.IsForestIn wf.bondOrientation U →
      (∀ a ∈ D, ∀ b ∈ U, ¬ M.Parent a b) →
      ((F.p1210FourAtoms
        (RawIncidence.p1210StepState R.length R.state)
        (RawIncidence.p1210StepPiece R.length R.piece)).card : ℝ) ≤
          (M.bondComponentNumber (U ∪ D) : ℝ) ∧
        (M.p1211CyclicComponentNumber wf.bondOrientation D : ℝ) / 4 ≤
          ((F.p1210ActualThirtyThreeAPieces R).card : ℝ) := by
    intro _ _
    constructor
    · have fourNat := data.p1211MarkedFreeOutput_actual_four_le_original_components
        wf A X h R hfin
      have fourReal :
          ((F.p1210FourAtoms
            (RawIncidence.p1210StepState R.length R.state)
            (RawIncidence.p1210StepPiece R.length R.piece)).card : ℝ) ≤
              (M.bondComponentNumber Y : ℝ) := by
        exact_mod_cast fourNat
      simpa only [← hsourceSplit] using fourReal
    · rw [M.p1211CyclicComponentNumber_eq_cyclicComponentNumber
        wf.bondOrientation D]
      rw [← data.p1211MarkedCut_cyclicComponentNumber_eq wf A X D hD]
      exact F.p1210_actual_cyclicComponentNumber_div_four_le_thirtyThreeA_real
        h R hfin
  exact M.p1211_1221 wf.bondOrientation A B U X hBA hXcyclic
    hsourceSplit
    ((F.p1210FourAtoms
      (RawIncidence.p1210StepState R.length R.state)
      (RawIncidence.p1210StepPiece R.length R.piece)).card : ℝ)
    ((F.p1210ActualThirtyThreeAPieces R).card : ℝ)
    hforestSource hparentSource hprop

end
end Boltzmann.Molecule.MoleculeData
