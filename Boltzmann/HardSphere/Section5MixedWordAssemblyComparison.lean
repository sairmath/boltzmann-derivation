module

public import Boltzmann.HardSphere.Section5MixedWordClosedHistory
public import Boltzmann.Molecule.Definition73AssembledFreeTail

/-!
# The actual mixed and original C assemblies have the same continuation

The previously proved closed history and the existing free-tail theorem
identify both explicitly assembled paths globally. All events lie strictly
inside the original width. The future comparison concerns these assemblies,
not an unproved continuation of the original governing dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)

/-- The existing original C assembly in its original particle names and
local event clock. -/
def originalCAssembly : RawTrajectory d base.1.data.incidence.lineCount :=
  base.1.wellFormed.linePathWellFormed.definition73AssembledTrajectory Identity.equivFin
    reduction.localClockEdgePhase (fun atom => (reduction.events.eventTime atom : ℝ))

/-- The mixed assembly and the original C assembly coincide globally.
Only the existing strict-domain free tails extend their proved closed
history; no equation of motion is solved again. -/
theorem originalWordLocalAssembly_eq_originalCAssembly
    (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)))
    (cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
      times (Sum.inl atom) = reduction.events.eventTime (schedule.atomAt atom))
    (named : reduction.lineParticleEquiv = Identity.equivFin)
    (interior : ∀ event, times event ∈ Set.Ioo 0 tau) :
    originalWordLocalAssembly base G reduction schedule times injective = originalCAssembly base reduction := by
  let word := originalEventWord base G times injective schedule
  let kinds := originalWordKinds base G times injective schedule
  let state := originalWordAssociatedState base G reduction schedule times injective
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv reduction.realClockOrigin).symm state
  let path := (wellFormed word kinds ell).linePathWellFormed
  let mixed := originalWordLocalAssembly base G reduction schedule times injective
  let original := originalCAssembly base reduction
  have mixedFree : mixed = historyFreeContinuation (restrictTrajectory mixed tau) := by
    apply path.definition73AssembledTrajectory_eq_historyFreeContinuation_of_all_before
      (physicalCollisionWordLineEquivIdentity word).symm shifted.1 shifted.2 tau
    intro atom
    change (times (originalWordEventEquiv base G times injective schedule
      ((physicalCollisionWordAtomEquivIdentity word).symm atom)) : ℝ) + reduction.realClockOrigin -
        reduction.realClockOrigin < (tau : ℝ)
    rw [add_sub_cancel_right]
    exact NNReal.coe_lt_coe.mpr (interior _).2
  have originalFree : original = historyFreeContinuation (restrictTrajectory original tau) := by
    apply base.1.wellFormed.linePathWellFormed.definition73AssembledTrajectory_eq_historyFreeContinuation_of_all_before
      Identity.equivFin reduction.localClockEdgePhase (fun atom => (reduction.events.eventTime atom : ℝ)) tau
    intro atom
    have before := (interior (Sum.inl (schedule.indexOf atom))).2
    rw [cTimes, schedule.atomAt_indexOf] at before
    exact NNReal.coe_lt_coe.mpr before
  have closed (query : ℝ≥0) (bounded : query ≤ tau) : mixed query = original query := by
    have queryIn : query ∈ associatedReductionTimeWindow base.1.data tau := by
      simpa only [associatedReductionTimeWindow, base.1.associatedTransportTime_eq] using
        (show query ∈ Set.Icc 0 tau from ⟨zero_le, bounded⟩)
    have mixedRead := originalWordLocalAssembly_eqOn base G reduction schedule times injective
      cOrdered cTimes named queryIn
    have originalRead := reduction.eqOn_definition73AssembledTrajectory_localClock queryIn
    rw [named] at originalRead
    exact mixedRead.trans originalRead
  funext query
  by_cases bounded : query ≤ tau
  · exact closed query bounded
  · change mixed query = original query
    rw [mixedFree, originalFree]
    funext particle
    simp only [historyFreeContinuation, dite_eq_right bounded, restrictTrajectory]
    exact congrArg (Kinetic.freeTransport ((query : ℝ) - (tau : ℝ)))
      (congrFun (closed tau le_rfl) particle)

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
