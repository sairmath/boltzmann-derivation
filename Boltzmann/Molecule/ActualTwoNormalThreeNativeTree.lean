module

public import Boltzmann.Molecule.ActualTwoNormalThreeAngular
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# Two angular variables outside an actual native remaining tree

This consumes the two actual normal-O source substitutions on the existing
CutTree/FreeSpine constructors. The remaining operator is its independently
defined native bind word, not an arbitrary measure supplied with an equality.
Both child fullness facts and every schedule/presentation are constructed.
It is the two-node actual free-spine instance of (9.66), not arbitrary-terminal
coverage, a supremum bound or the complete Section 9 estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoNormalThreeNativeTree

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart ActualTwoNormalThreeAngular
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {source targetFirst targetSecond : MoleculeData}

private abbrev freeOutput {M N : MoleculeData} (deletion : ODeletion M N) : MoleculeData :=
  generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

private abbrev normalThreeShape {M N : MoleculeData} (deletion : ODeletion M N) : Prop :=
  (generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ

/-- On the actual tree made of these two normal-three constructors and the
given remaining native tree, BOTH angular variables are integrated last.
The first flux reads the actual state restored by the second constructor.
No actual-source or native-word matching premise remains. -/
theorem exists_native_tree_eq_two_angular
    (first : ODeletion source targetFirst) :
    let A := freeOutput first
    ∀ (second : ODeletion A targetSecond),
    let B := freeOutput second
    ∀ (shapeFirst : normalThreeShape first)
    (shapeSecond : normalThreeShape second)
    (restTree : CutTree B (generalCutOutputData_wellFormed A second.sourceWellFormed
      (Finset.univ.erase second.site.atom) true))
    (rest : FreeSpine restTree) (full : source.IsFull),
    let fullA := generalCutOutput_free_isFull source first.sourceWellFormed
      (Finset.univ.erase first.site.atom) full
    let fullB := generalCutOutput_free_isFull A second.sourceWellFormed
      (Finset.univ.erase second.site.atom) fullA
    let secondSpine := FreeSpine.normalThree second shapeSecond restTree rest
    let wholeSpine := FreeSpine.normalThree first shapeFirst _ secondSpine
    ∃ oldFirst : (A).incidence.Edge, ∃ oldSecond : (B).incidence.Edge,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
        Measurable Q →
        (∫⁻ state, Q state ∂nativeMeasure wholeSpine full d epsilon) =
        (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1))) *
          ∫⁻ thetaFirst, ∫⁻ thetaSecond, ∫⁻ state,
            flux second (d := d) oldSecond state thetaSecond *
              flux first (d := d) oldFirst (restore second (d := d) oldSecond epsilon state thetaSecond) thetaFirst *
              Q (restore first (d := d) oldFirst epsilon
                (restore second (d := d) oldSecond epsilon state thetaSecond) thetaFirst)
            ∂nativeMeasure rest fullB d epsilon
            ∂angularMeasure d ∂angularMeasure d := by
  intro A second B shapeFirst shapeSecond restTree rest full fullA fullB secondSpine wholeSpine
  let wfB := generalCutOutputData_wellFormed A second.sourceWellFormed
    (Finset.univ.erase second.site.atom) true
  let schedule := first.sourceWellFormed.parentAcyclic.definition73AtomLinearization
  let scheduleA := second.sourceWellFormed.parentAcyclic.definition73AtomLinearization
  let scheduleB := wfB.parentAcyclic.definition73AtomLinearization
  let presentations := first.sourceWellFormed.definition73AtomBranchPresentationFamily
  let pA := second.sourceWellFormed.definition73AtomBranchPresentationFamily
  let pB := wfB.definition73AtomBranchPresentationFamily
  obtain ⟨oldFirst, oldSecond, law⟩ := exists_lintegral_original_eq_two_angular
    first second shapeFirst shapeSecond schedule
    first.targetWellFormed.parentAcyclic.definition73AtomLinearization scheduleA
    second.targetWellFormed.parentAcyclic.definition73AtomLinearization scheduleB
    presentations first.targetWellFormed.definition73AtomBranchPresentationFamily pA
    second.targetWellFormed.definition73AtomBranchPresentationFamily pB
  refine ⟨oldFirst, oldSecond, ?_⟩
  intro d hd epsilon he Q hQ
  rw [nativeMeasure_eq_scheduledRegularJointMeasure wholeSpine full
    schedule presentations d epsilon,
    nativeMeasure_eq_scheduledRegularJointMeasure rest fullB scheduleB pB d epsilon]
  exact law d hd epsilon he Q hQ

end
end Boltzmann.Molecule.ActualTwoNormalThreeNativeTree
