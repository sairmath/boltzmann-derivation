module

public import Boltzmann.Molecule.Definition73RegularExtensionIntegral

/-!
# Sigma-finiteness of the actual regular joint associated measure

Locked source: arXiv:2408.07818v3, Definition 7.3 and the fixed-bottom
construction in Proposition 7.5, printed pages 64--67.

The exact bottom pushforward of the actual scheduled regular joint measure
is ordinary all-bottom phase volume restricted to the genuine regular-
extension set. That proved mass identity implies sigma-finiteness of the
original singular measure through its measurable bottom reader. This is
stronger than its existing s-finiteness and requires no new normalization,
regular-extension existence, physical-dynamics or finiteness assumption.

Every actual bottom end, including empty ends, remains in the volume.
This does not replace the singular state measure by all-state Lebesgue
volume, identify the full paper Delta distribution, impose a time window,
or construct an arbitrary fixed-end associated integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

-- Use only the enumeration already derived from the actual finite carrier.
attribute [local instance 2000] Fintype.ofFinite

/-- Every actual fixed-bottom fiber has finite mass, derived from its exact
zero-or-Dirac formula, not assumed from support or normalization. -/
theorem isFiniteMeasure_definition73RawBottomBoundaryKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    IsFiniteMeasure (schedule.definition73RawBottomBoundaryKernel
      presentations epsilon bottom) := by
  classical
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, sameBottom, regular⟩ := existsState
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state sameBottom regular]
    infer_instance
  · rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      hpath presentations epsilon bottom existsState]
    infer_instance

/-- The actual scheduled singular regular joint measure is sigma-finite,
as a consequence of its exact restricted-volume bottom pushforward. -/
theorem sigmaFinite_definition73ScheduledRegularJointMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    SigmaFinite (schedule.definition73ScheduledRegularJointMeasure
      (d := d) presentations epsilon) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.pi.sigmaFinite _
  have pushforward := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    (d := d) hpath presentations epsilon Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at pushforward
  have mapped : SigmaFinite
      ((schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (fun state => definition73BottomEndPhaseRestriction state.1)) := by
    rw [pushforward]
    infer_instance
  exact SigmaFinite.of_map _
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst).aemeasurable mapped

end RawIncidence.Definition73AtomLinearization

end Boltzmann.Molecule
