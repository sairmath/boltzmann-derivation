module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandOriginalGoodGain

/-!
# The actual thin interval supplies the outer band composition geometry

On the actual refined full molecule, thin parent order derives the
complementary UP/DOWN source conditions and convexity of the free band.
Generate that complementary branch once and combine it with the same
supplied native band tally under the same original D. The band is the
actual closed interval, not the smaller final Option 1 carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual full thin source discharges all outer geometry of the same
whole composition, retaining its literal lists and source Four budget. -/
theorem q1215_actual_thin_band_original_good_composition
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Le upper)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ Finset.univ →
      ∀ B : Finset data.incidence.Atom, B ⊆ V →
        data.incidence.PieceIsThirtyThreeA V B → data.incidence.IsGoodPiece V B D) :
    let S := (R.atomsThinIcc lower upper)ᶜ
    let A := R.atomsThinIoi upper
    let band := generalCutOutputData data wf Sᶜ true
    let fixed := generalCutOutputData data wf Sᶜ false
    let bandAtoms := generalCutOutputAtomEquiv data wf Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let bandDecode := fun a : band.incidence.Atom => (bandAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    let bandD := p1218_actual_output_splittingData data wf Sᶜ true D
    ∀ bandT : band.incidence.proposition1217Tally,
      bandT.start = Finset.univ → bandT.fortyFourCount = 0 →
      (∀ sa ∈ bandT.steps, band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        band.incidence.IsGoodPiece sa.1 sa.2 bandD) →
      ∃ (nativeT : fixed.incidence.proposition1217Tally)
          (P : data.incidence.proposition1217Run) (Q T : data.incidence.proposition1217Tally),
        nativeT.start = Finset.univ ∧ nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = bandT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image bandDecode), sa.2.image bandDecode)) ∧
        Q.start = S ∧ Q.steps = nativeT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        Q.thirtyThreeBCount = 0 ∧ Q.fortyFourCount = 0 ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧ T.fortyFourCount = 0 ∧
        T.fourCount = bandT.fourCount + nativeT.fourCount ∧
        nativeT.fourCount ≤ data.incidence.bondComponentNumber A +
          (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
            (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
              data.incidence.degreeIn Finset.univ a = 4) ∧
            data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ Sᶜ ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        bandT.steps.countP (fun sa => decide (band.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D := by
  intro S A
  obtain ⟨_, _, inside, _⟩ := q1215_actual_thin_band_partition
    data.incidence R empty lower upper loHi
  obtain ⟨noTop, noBottom⟩ := q1215_actual_thin_band_no_fixed_sides
    data.incidence R wf.linePathWellFormed full empty ordered lower upper loHi
  have convex : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ Sᶜ := by
    simpa only [S, compl_compl] using q1215_actual_thin_band_parent_convex
      data.incidence R empty ordered lower upper
  exact q1215_actual_band_original_good_composition data wf regular noTwo S A inside
    noTop noBottom convex D reductionOne

end Boltzmann.Molecule.RawIncidence
