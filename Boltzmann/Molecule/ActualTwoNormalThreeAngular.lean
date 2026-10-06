module

public import Boltzmann.Molecule.ActualNormalThreeAngularChart

/-!
# Two actual normal-three angular extractions

Paper (9.65)-(9.66), for two successive genuine co-singleton normal-O cuts.
Both original source laws are proved production theorems. The first anchor
is evaluated on the state restored by the second cut, and the entire original
test is restored twice. Tonelli moves only the independent angular base
variables outside the actual remaining free-source operator. No source,
independence, unit-mass, integrability or remaining-operator oracle is assumed.
This is not arbitrary-terminal coverage or the later supremum estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoNormalThreeAngular

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalThreeAngularChart
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem extract_two {X U V : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]
    (mu : Measure X) (nu : Measure U) (rho : Measure V)
    [SFinite mu] [SFinite nu] [SFinite rho]
    (F : X → U → V → ℝ≥0∞)
    (hF : Measurable (fun input : (X × U) × V => F input.1.1 input.1.2 input.2)) :
    (∫⁻ x, ∫⁻ u, ∫⁻ v, F x u v ∂rho ∂nu ∂mu) =
      ∫⁻ v, ∫⁻ u, ∫⁻ x, F x u v ∂mu ∂nu ∂rho := by
  calc
    _ = ∫⁻ pair : X × U, ∫⁻ v, F pair.1 pair.2 v ∂rho ∂mu.prod nu :=
      lintegral_lintegral hF.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ v, ∫⁻ pair : X × U, F pair.1 pair.2 v ∂mu.prod nu ∂rho :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro v
      exact lintegral_prod_symm' _ (hF.comp (measurable_id.prodMk measurable_const))

variable {source targetFirst targetSecond : MoleculeData}

private abbrev normalThreeShape {M N : MoleculeData} (deletion : ODeletion M N) : Prop :=
  (generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ

private abbrev freeOutput {M N : MoleculeData} (deletion : ODeletion M N) : MoleculeData :=
  generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

/-- The actual remaining free source sits INSIDE both extracted angular
integrals. Its state reconstructs the second cut before supplying the first
cut's actual anchor and complete original continuation. Both anchor edges
are chosen before dimension, epsilon and the test. -/
theorem exists_lintegral_original_eq_two_angular
    (first : ODeletion source targetFirst) :
    let A := freeOutput first
    ∀ (second : ODeletion A targetSecond),
    let B := freeOutput second
    ∀
    (_ : normalThreeShape first)
    (_ : normalThreeShape second)
    (schedule : source.incidence.Definition73AtomLinearization)
    (_ : targetFirst.incidence.Definition73AtomLinearization)
    (_ : RawIncidence.Definition73AtomLinearization (MoleculeData.incidence A))
    (_ : targetSecond.incidence.Definition73AtomLinearization)
    (scheduleB : RawIncidence.Definition73AtomLinearization (MoleculeData.incidence B))
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (_ : targetFirst.incidence.Definition73AtomBranchPresentationFamily)
    (_ : RawIncidence.Definition73AtomBranchPresentationFamily (MoleculeData.incidence A))
    (_ : targetSecond.incidence.Definition73AtomBranchPresentationFamily)
    (pB : RawIncidence.Definition73AtomBranchPresentationFamily (MoleculeData.incidence B)),
    ∃ oldFirst : RawIncidence.Edge (MoleculeData.incidence A),
      ∃ oldSecond : RawIncidence.Edge (MoleculeData.incidence B),
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
        Measurable Q →
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1))) *
          ∫⁻ thetaFirst, ∫⁻ thetaSecond, ∫⁻ state,
            flux (source := A) (target := targetSecond) second (d := d) oldSecond state thetaSecond *
              flux (source := source) (target := targetFirst) first (d := d) oldFirst (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) thetaFirst *
              Q (restore (source := source) (target := targetFirst) first (d := d) oldFirst epsilon
                (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) thetaFirst)
            ∂scheduleB.definition73ScheduledRegularJointMeasure pB epsilon
            ∂angularMeasure d ∂angularMeasure d := by
  intro A second B shapeFirst shapeSecond schedule targetScheduleFirst scheduleA
    targetScheduleSecond scheduleB presentations targetPresentationsFirst pA
    targetPresentationsSecond pB
  obtain ⟨oldFirst, firstLaw⟩ := exists_lintegral_original_eq_angular_product first
    shapeFirst schedule targetScheduleFirst scheduleA
    presentations targetPresentationsFirst pA
  obtain ⟨oldSecond, secondLaw⟩ := exists_lintegral_original_eq_angular_product second
    shapeSecond scheduleA targetScheduleSecond scheduleB pA targetPresentationsSecond pB
  refine ⟨oldFirst, oldSecond, ?_⟩
  intro d hd epsilon he Q hQ
  let muB : Measure (Definition73AllEdgeRealAssociatedVariables d (B).incidence) :=
    scheduleB.definition73ScheduledRegularJointMeasure pB epsilon
  letI : SFinite muB := scheduleB.sFinite_definition73ScheduledRegularJointMeasure pB epsilon
  let G := fun (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
      (theta : AngularVariables d) =>
    flux (source := source) (target := targetFirst) first (d := d) oldFirst state theta * Q (restore (source := source) (target := targetFirst) first (d := d) oldFirst epsilon state theta)
  have hG : Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (A).incidence × AngularVariables d =>
      G input.1 input.2) :=
    (measurable_flux (d := d) first oldFirst).mul
      (hQ.comp (measurable_restore (d := d) first oldFirst epsilon))
  let R := fun state => ∫⁻ theta, G state theta ∂angularMeasure d
  have hR : Measurable R := hG.lintegral_prod_right'
  let F := fun (state : Definition73AllEdgeRealAssociatedVariables d (B).incidence)
      (thetaSecond thetaFirst : AngularVariables d) =>
    flux (source := A) (target := targetSecond) second (d := d) oldSecond state thetaSecond *
      flux (source := source) (target := targetFirst) first (d := d) oldFirst (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) thetaFirst *
      Q (restore (source := source) (target := targetFirst) first (d := d) oldFirst epsilon
        (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) thetaFirst)
  have hF : Measurable (fun input :
      (Definition73AllEdgeRealAssociatedVariables d (B).incidence × AngularVariables d) ×
        AngularVariables d => F input.1.1 input.1.2 input.2) := by
    have hsecond : Measurable (fun input :
        (Definition73AllEdgeRealAssociatedVariables d (B).incidence × AngularVariables d) ×
          AngularVariables d => restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon input.1.1 input.1.2) :=
      (measurable_restore (d := d) second oldSecond epsilon).comp
        (f := fun input :
          (Definition73AllEdgeRealAssociatedVariables d (B).incidence × AngularVariables d) ×
            AngularVariables d => input.1) measurable_fst
    have hfirst : Measurable (fun input :
        (Definition73AllEdgeRealAssociatedVariables d (B).incidence × AngularVariables d) ×
          AngularVariables d => restore (source := source) (target := targetFirst) first (d := d) oldFirst epsilon
            (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon input.1.1 input.1.2) input.2) :=
      (measurable_restore (d := d) first oldFirst epsilon).comp
      (f := fun input :
        (Definition73AllEdgeRealAssociatedVariables d (B).incidence × AngularVariables d) ×
          AngularVariables d =>
        (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon input.1.1 input.1.2, input.2))
      (hsecond.prodMk measurable_snd)
    exact (((measurable_flux (d := d) second oldSecond).comp measurable_fst).mul
      ((measurable_flux (d := d) first oldFirst).comp (hsecond.prodMk measurable_snd))).mul
      (hQ.comp hfirst)
  have expanded (state : Definition73AllEdgeRealAssociatedVariables d (B).incidence)
      (thetaSecond : AngularVariables d) :
      flux (source := A) (target := targetSecond) second (d := d) oldSecond state thetaSecond *
        R (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) =
        ∫⁻ thetaFirst, F state thetaSecond thetaFirst ∂angularMeasure d := by
    have slice : Measurable (fun thetaFirst =>
        G (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) thetaFirst) :=
      hG.comp (f := fun thetaFirst : AngularVariables d =>
        (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond, thetaFirst))
        (measurable_const.prodMk measurable_id)
    change flux (source := A) (target := targetSecond) second (d := d) oldSecond state thetaSecond *
      (∫⁻ thetaFirst, G (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond) thetaFirst
        ∂angularMeasure d) = _
    rw [← lintegral_const_mul _ slice]
    apply lintegral_congr
    intro thetaFirst
    exact (mul_assoc _ _ _).symm
  calc
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ state, R state
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon :=
      firstLaw d hd epsilon he Q hQ
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        (ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ state, ∫⁻ thetaSecond,
            flux (source := A) (target := targetSecond) second (d := d) oldSecond state thetaSecond *
              R (restore (source := A) (target := targetSecond) second (d := d) oldSecond epsilon state thetaSecond)
            ∂angularMeasure d ∂muB) := by
      rw [secondLaw d hd epsilon he R hR]
    _ = (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1))) *
        ∫⁻ state, ∫⁻ thetaSecond, ∫⁻ thetaFirst, F state thetaSecond thetaFirst
          ∂angularMeasure d ∂angularMeasure d ∂muB := by
      simp_rw [expanded]
      rw [mul_assoc]
    _ = _ := by
      rw [extract_two muB (angularMeasure d) (angularMeasure d) F hF]

end
end Boltzmann.Molecule.ActualTwoNormalThreeAngular
