module

public import Boltzmann.Molecule.Definition73ComponentTimeDifferenceNullity
public import Boltzmann.Molecule.Definition73FullRegularTimeEventMeasure

/-!
# Cross-component time differences under the actual associated measure

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.5)--(7.6),
Proposition 7.5 and Remark 7.6, printed pages 64--67. The already constructed
regular associated measure on the original full-star/all-real-time carrier
assigns each measurable time event its complete-extension bottom volume.
Thus the independently proved component-clock bottom-nullity gives actual
singular-measure nullity for a fixed countable set of differences between
atoms in distinct complete edge-incidence components.

The finite pair intersection is taken under this actual measure. In
particular distinct-component atoms have unequal times almost everywhere.
No ambient time-null set is pulled through a Dirac measure, no component
link-weight invariance is used, and no probability normalization is made.
Same-component ties, physical grazing, the prescribed-dynamics converse
and Proposition 7.5 remain open. All bottom/empty ends, natural dimensions,
real diameters and original time coordinates are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- A fixed countable set of cross-component time differences is null for
the actual original-carrier regular associated measure. -/
theorem definition73FullRegularAssociatedMeasure_countableDifferences_eq_zero
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (firstAtom secondAtom : M.Atom)
    (hcomponents : M.moleculeComponentOfAtom hbottom firstAtom ≠
      M.moleculeComponentOfAtom hbottom secondAtom)
    (differences : Set ℝ) (hdifferences : differences.Countable) :
    schedule.definition73FullRegularAssociatedMeasure (d := d)
      hfull hpath presentations epsilon
      {input | input.2 firstAtom - input.2 secondAtom ∈ differences} = 0 := by
  rw [show {input : Definition73RealAssociatedVariables d M |
        input.2 firstAtom - input.2 secondAtom ∈ differences} =
      Prod.snd ⁻¹' {times : Definition73RealAtomTimes M |
        times firstAtom - times secondAtom ∈ differences} from rfl]
  have htimeEvent : MeasurableSet {times : Definition73RealAtomTimes M |
      times firstAtom - times secondAtom ∈ differences} :=
    hdifferences.measurableSet.preimage
      ((measurable_pi_apply firstAtom).sub (measurable_pi_apply secondAtom))
  rw [schedule.definition73FullRegularAssociatedMeasure_apply_time
    hfull hpath presentations epsilon _ htimeEvent]
  exact schedule.volume_definition73RegularTimeExtensionBottomSet_countableDifferences
    hpath hbottom presentations epsilon firstAtom secondAtom hcomponents differences hdifferences

/-- One actual-measure almost-everywhere condition simultaneously excludes
the fixed differences for every pair in distinct complete components. -/
theorem ae_definition73FullRegularAssociatedMeasure_avoids_componentTimeDifferences
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (differences : Set ℝ) (hdifferences : differences.Countable) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure (d := d)
      hfull hpath presentations epsilon,
      ∀ firstAtom secondAtom : M.Atom,
        M.moleculeComponentOfAtom hbottom firstAtom ≠
            M.moleculeComponentOfAtom hbottom secondAtom →
          input.2 firstAtom - input.2 secondAtom ∉ differences := by
  apply ae_all_iff.mpr
  intro firstAtom
  apply ae_all_iff.mpr
  intro secondAtom
  by_cases hcomponents : M.moleculeComponentOfAtom hbottom firstAtom ≠
      M.moleculeComponentOfAtom hbottom secondAtom
  · have hnull := schedule.definition73FullRegularAssociatedMeasure_countableDifferences_eq_zero
      (d := d) hfull hpath hbottom presentations epsilon firstAtom secondAtom
      hcomponents differences hdifferences
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with input hnot
    exact fun _ ↦ hnot
  · exact Filter.Eventually.of_forall fun _ h ↦ (hcomponents h).elim

/-- Actual atom-time ties across distinct complete components are null;
there is deliberately no conclusion for atoms in the same component. -/
theorem ae_definition73FullRegularAssociatedMeasure_componentTimes_ne
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ input ∂schedule.definition73FullRegularAssociatedMeasure (d := d)
      hfull hpath presentations epsilon,
      ∀ firstAtom secondAtom : M.Atom,
        M.moleculeComponentOfAtom hbottom firstAtom ≠
            M.moleculeComponentOfAtom hbottom secondAtom →
          input.2 firstAtom ≠ input.2 secondAtom := by
  filter_upwards
    [schedule.ae_definition73FullRegularAssociatedMeasure_avoids_componentTimeDifferences
      hfull hpath hbottom presentations epsilon {0} (Set.countable_singleton 0)] with input hgood
  intro firstAtom secondAtom hcomponents
  simpa only [Set.mem_singleton_iff, sub_eq_zero] using hgood firstAtom secondAtom hcomponents

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
