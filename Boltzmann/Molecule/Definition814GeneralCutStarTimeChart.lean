module

public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition

/-!
# Actual general-cut star/time chart commutation

For ANY selected atom set, the existing original-star/actual-output chart
agrees pointwise with literal star restriction of the two ACTUAL complete
raw outputs of the original-state phase prescription. The same real atom
times are retained, with no sign change, truncation or event reordering.

Only integrated coordinates are compared. This does not assert equality
of arbitrary pre-cut and post-cut incident-port phases, for which the
existing original affected-bond diagonal may be necessary. No such
condition is needed for the genuine star-label equivalence used here.

The inverse chart therefore pulls back the SAME arbitrary observable,
without factorizing it into separate output tests. No measurability of
that observable is necessary for this pointwise result. Original fixed
parameters are not integrated, and all empty star/atom carriers remain.
There is no fullness, fixed-end orientation, all-C, terminality, positivity,
contact, measure or kernel premise, nor a singular-law conclusion.

The raw-to-star/time reader is displayed literally, not redeclared: it is
already the first projection of nonfullFixedCoordinateMeasurableEquiv.
Its measurability also follows directly from the existing measurable
definition73RestrictStarPhase and the two product projections.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutStarTimeChart

open Classical
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
local notation "J" => generalCutJointOutputState (d := d) data wellFormed selection
local notation "C" => generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d

/-- The existing original integrated-coordinate chart is exactly literal
star/time restriction of BOTH actual cut outputs at the SAME raw source.
In particular, being in the fixed output does not make an integrated edge
a fixed-end parameter. -/
theorem generalCutOutputRealAssociatedMeasurableEquiv_restrictStarTime
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    C (definition73RestrictStarPhase d M state.1, state.2) =
      ((definition73RestrictStarPhase d Free (J (R state)).1.1, (J (R state)).1.2),
        (definition73RestrictStarPhase d Fixed (J (R state)).2.1, (J (R state)).2.2)) := by
  apply Prod.ext
  · apply Prod.ext
    · funext edge
      rw [generalCutOutputRealAssociatedMeasurableEquiv_free_phase]
      change state.1
          (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)).val =
        (generalCutOutputState data wellFormed selection true (R state)).1 edge.val
      rw [generalCutOutputState_phase]
      have reader := generalCutPhaseReader_star wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection d state.1
        (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl edge))
      rw [generalCutOutputStarSumEquiv_inl_val] at reader
      change state.1
          (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)).val =
        generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection d state.1 (generalCutOutputEdgeEquiv data wellFormed selection true edge.val).val
      exact reader.symm
    · funext atom
      rw [generalCutOutputRealAssociatedMeasurableEquiv_free_time]
      change state.2 (generalCutOutputAtomEquiv data wellFormed selection true atom).val =
        (generalCutOutputState data wellFormed selection true (R state)).2 atom
      rw [generalCutOutputState_time]
      rfl
  · apply Prod.ext
    · funext edge
      rw [generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase]
      change state.1
          (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)).val =
        (generalCutOutputState data wellFormed selection false (R state)).1 edge.val
      rw [generalCutOutputState_phase]
      have reader := generalCutPhaseReader_star wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection d state.1
        (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inr edge))
      rw [generalCutOutputStarSumEquiv_inr_val] at reader
      change state.1
          (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)).val =
        generalCutPhaseReader wellFormed.linePathWellFormed wellFormed.parentAcyclic
          selection d state.1 (generalCutOutputEdgeEquiv data wellFormed selection false edge.val).val
      exact reader.symm
    · funext atom
      rw [generalCutOutputRealAssociatedMeasurableEquiv_fixed_time]
      change state.2 (generalCutOutputAtomEquiv data wellFormed selection false atom).val =
        (generalCutOutputState data wellFormed selection false (R state)).2 atom
      rw [generalCutOutputState_time]
      rfl

/-- The proved inverse chart recovers the original integrated phases and
signed clocks from the actual output pair, not from a chosen replacement
of equal cardinality. -/
theorem generalCutOutputRealAssociatedMeasurableEquiv_symm_jointOutput_restrictStarTime
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (C).symm
      ((definition73RestrictStarPhase d Free (J (R state)).1.1, (J (R state)).1.2),
        (definition73RestrictStarPhase d Fixed (J (R state)).2.1, (J (R state)).2.2)) =
      (definition73RestrictStarPhase d M state.1, state.2) := by
  rw [← generalCutOutputRealAssociatedMeasurableEquiv_restrictStarTime
    data wellFormed selection state]
  exact (C).symm_apply_apply _

/-- The SAME arbitrary test of all original star phases and atom times
is recovered through the genuine joint cut output. This also applies to
nonfactorized whole-domain indicators and cross-side observables; no
measurability or integral identity is asserted or required here. -/
theorem generalCut_sameQ_restrictStarTime {V : Type*}
    (Q : Definition73RealAssociatedVariables d M → V)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Q ((C).symm
      ((definition73RestrictStarPhase d Free (J (R state)).1.1, (J (R state)).1.2),
        (definition73RestrictStarPhase d Fixed (J (R state)).2.1, (J (R state)).2.2))) =
      Q (definition73RestrictStarPhase d M state.1, state.2) := by
  rw [generalCutOutputRealAssociatedMeasurableEquiv_symm_jointOutput_restrictStarTime
    data wellFormed selection state]

end

end Boltzmann.Molecule.GeneralCutStarTimeChart
