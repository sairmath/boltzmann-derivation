module

public import Boltzmann.Molecule.Definition818FullTerminalPeelingIntegral
public import Boltzmann.Molecule.Definition818TerminalPeelingExhaustion
public import Boltzmann.Molecule.Definition73AllODeletionLiteralIntegral
public import Boltzmann.Molecule.ODeletionCanonicalConsequences

/-!
# Actual deletion-before-cutting for the original mixed literal input

Locked arXiv:2408.07818v3, Definition 8.10 and Proposition 8.18, printed
pages 70--74. Compose the already proved complete actual O-deletion
comparison with the native terminal-peeling identity on its genuine
C-molecule target. The original source may contain both C and O atoms.
Target fullness and C kinds are derived from the actual deletion.

The literal density, initial links, bottom times, labels and whole strict
time domain are transported by existing exact deletion bridges. No
observable-alignment, source-measure, L1 or per-step estimate is assumed.
The second theorem constructs a genuine complete deletion from original
full well-formed data and exhausts its actual remainder using its target's
atom count as fuel; the caller supplies neither certificate.

This is a concrete deletion-then-terminal-cut sequence, not arbitrary
cutting sequences, unrestricted Delta or a prescribed physical-event
comparison. Exhaustion concerns atoms, not the residual empty-edge carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletionTerminalPeeling

open Classical MeasureTheory
open RetainedFixedTopDisintegration TerminalPeelingIntegral FullTerminalPeelingIntegral
open TerminalPeelingExhaustion
open scoped ENNReal

noncomputable section

private theorem full_fixedAreTop {M : RawIncidence} (hfull : M.IsFull)
    (edge : M.Edge) (fixed : edge ∈ M.fixedEndEdges) : M.IsTopEnd edge := by
  exact False.elim (((M.isFull_iff_no_fixedEnd).mp hfull edge)
    ((M.mem_fixedEndEdges edge).mp fixed))

/-- The ORIGINAL mixed literal lower integral is bounded by the actual
native recursive cut composition after a genuine complete O-deletion. -/
theorem literalRegularAssociatedLIntegral_le_terminalPeeling
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (fuel : ℕ) (hd : 0 < d) (hepsilon : 0 < epsilon)
    (fixed : FixedTopPhase d target.incidence) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
      deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input)) ≤
    terminalPeelingIntegral fuel target deletion.target_wellFormed targetSchedule
      deletion.target_isCMolecule (full_fixedAreTop (deletion.target_isFull hfull))
      targetPresentations epsilon fixed
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
          (by simpa only [← deletion.bounds_eq] using lowest)
          (deletion.transportNormalizedLineLabeling labels) tau fA
          (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor))
        input)) := by
  have bound := deletion.definition73FullRegularAssociatedLIntegral_literalEquation78_le
    hfull lowest labels tau fA epsilon factor sourceSchedule targetSchedule
      sourcePresentations targetPresentations
  have measurableTarget := ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.transportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)))
  exact bound.trans_eq (fullRegularAssociatedLIntegral_eq_terminalPeeling
    fuel target deletion.target_wellFormed targetSchedule deletion.target_isCMolecule
      (deletion.target_isFull hfull) targetPresentations hd hepsilon fixed measurableTarget)

/-- A complete actual deletion exists from original full well-formed data.
Peeling for its target's atom count exhausts the ACTUAL remainder and
supplies the native cut bound. No deletion, exhaustion or target-C/fullness
premise is supplied. Residual empty edges are retained. -/
theorem exists_actual_deletion_terminalPeeling_bound
    {source : MoleculeData} {d : ℕ}
    (wellFormed : source.WellFormed) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (factor : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon) :
    ∃ result : AllODeletedCMolecule source,
      ∀ (targetSchedule : result.target.incidence.Definition73AtomLinearization)
        (targetPresentations : result.target.incidence.Definition73AtomBranchPresentationFamily)
        (fixed : FixedTopPhase d result.target.incidence),
        (terminalPeelingRemainder result.target.incidence.atomCount result.target
          result.deletion.target_wellFormed targetSchedule).1.incidence.atomCount = 0 ∧
        sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
          wellFormed.linePathWellFormed sourcePresentations epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input)) ≤
        terminalPeelingIntegral result.target.incidence.atomCount result.target
          result.deletion.target_wellFormed targetSchedule
          result.deletion.target_isCMolecule
          (full_fixedAreTop (result.deletion.target_isFull hfull))
          targetPresentations epsilon fixed
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input (result.deletion.target_isFull hfull)
              (by simpa only [← result.deletion.bounds_eq] using lowest)
              (result.deletion.transportNormalizedLineLabeling labels) tau fA
              (result.deletion.definition73TransportAdmissibleInitialLinkFactor
                labels epsilon factor)) input)) := by
  obtain ⟨result⟩ := allODeletedCMolecule_nonempty_full source wellFormed hfull
  refine ⟨result, ?_⟩
  intro targetSchedule targetPresentations fixed
  refine ⟨terminalPeelingRemainder_exhausted _ _ _ _ (le_refl _), ?_⟩
  exact literalRegularAssociatedLIntegral_le_terminalPeeling
    result.deletion hfull lowest labels tau fA factor sourceSchedule targetSchedule
      sourcePresentations targetPresentations result.target.incidence.atomCount hd hepsilon fixed

end

end Boltzmann.Molecule.AllODeletionTerminalPeeling
