import Boltzmann.Molecule.Definition317RelativePrefixLayerReadback
import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# Arbitrary relative geometric prefixes cover every genuinely earlier layer

The exact event bijection preserves early local layers. Those entire layers
are already complete in the actual whole reduction. Restricting the event
bijection to early layers and comparing finite subsets therefore forces
ALL ambient atoms strictly below the candidate's final layer to occur in
the arbitrary relative witness. The candidate's last layer remains clipped.

No equality of the full completed sets, uniqueness of their embeddings,
descendant closure, or reverse governing law is asserted.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixEarlyCoverage
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeActualPrefixEvents Definition317RelativePrefixLayerReadback
open scoped NNReal
noncomputable section

/-- Every arbitrary full relative candidate contains ALL original ambient
atoms whose local layer is strictly below its final clipped layer. This
follows from genuine physical times and exact finite event carriers, not
from a supplied prefix-containment or descendant-closure premise. -/
theorem all_early_layers_mem
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : ambient.incidence.Atom)
    (before : (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi) : atom ∈ completed := by
  let early := fun atom : ambient.incidence.Atom =>
    (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 < candidate.data.layers.bounds.ellHi
  have actualPast (a : ambient.incidence.Atom) (earlier : early a) : a ∈ whole.completedBefore query := by
    have eventUpper := (whole.layer_time a).2
    have queryAfter : (candidate.data.layers.bounds.ellHi : ℝ≥0) * tau.1 ≤ query := by
      rcases candidate.reduction.terminal_in_band with band | firstBand
      · exact band.1
      · have localPositive : 1 ≤ (ambient.layers.atomLayer a).1 - ambient.layers.bounds.ellLo + 1 := by omega
        change _ < candidate.data.layers.bounds.ellHi at earlier
        rw [firstBand.1] at earlier
        omega
    have layerBound : ((((ambient.layers.atomLayer a).1 - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1) <
        (candidate.data.layers.bounds.ellHi : ℝ≥0) * tau.1 :=
      mul_lt_mul_of_pos_right (by exact_mod_cast earlier) tau.2
    have timeBefore := eventUpper.trans_lt (layerBound.trans_le queryAfter)
    simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
      Finset.mem_univ, true_and] using timeBefore
  let events := atomEquivActualCompleted admissible relative whole onlyC bounded
  have sameLayer (a : RetainedSubmoleculeAtom ambient completed) : early a.1 ↔ early (events a).1 :=
    (atomEquivActualCompleted_earlyLayer admissible relative whole onlyC bounded domain a).1.symm
  let restricted := events.subtypeEquiv
    (p := fun a => early a.1) (q := fun a => early a.1) sameLayer
  let sourceFlatten : {a // a ∈ completed.filter early} ≃
      {a : RetainedSubmoleculeAtom ambient completed // early a.1} :=
    (Equiv.subtypeEquivRight (fun a => Finset.mem_filter)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => a ∈ completed) early).symm
  let targetFlatten : {a // a ∈ (whole.completedBefore query).filter early} ≃
      {a : RetainedSubmoleculeAtom ambient (whole.completedBefore query) // early a.1} :=
    (Equiv.subtypeEquivRight (fun a => Finset.mem_filter)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => a ∈ whole.completedBefore query) early).symm
  have sameCard : (completed.filter early).card = ((whole.completedBefore query).filter early).card := by
    have same := Fintype.card_congr (sourceFlatten.trans (restricted.trans targetFlatten.symm))
    simpa only [Fintype.card_coe] using same
  have targetEq : (whole.completedBefore query).filter early = Finset.univ.filter early := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨actualPast a h, h⟩⟩
  rw [targetEq] at sameCard
  have subset : completed.filter early ⊆ Finset.univ.filter early := by
    intro a member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp member).2⟩
  have equal := Finset.eq_of_subset_of_card_le subset sameCard.ge
  have retained : atom ∈ completed.filter early := by
    rw [equal]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ atom, before⟩
  exact (Finset.mem_filter.mp retained).1

/-- An arbitrary accepted candidate cannot enable an atom strictly below
its final clipped layer: every such ambient atom is already forced into
that candidate. The lower bound retains the final-layer ambiguity. -/
theorem enabled_localLayer_lower_bound
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (atom : ambient.incidence.Atom)
    (ready : IsEnabledNextCollisionAtom ambient completed atom) :
    candidate.data.layers.bounds.ellHi ≤
      (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 := by
  by_contra denied
  exact ready.2.1 (all_early_layers_mem admissible relative whole onlyC bounded domain atom (by omega))

/-- ONE original physical-initial conull set supplies the early-layer
coverage for ALL actual original C-reductions, closed queries, admissible
histories and arbitrary full relative candidates. Strict layer times are
derived from actual physical genericity, not supplied as a new premise. -/
theorem ae_actualReduction_all_early_layers_mem
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount),
        AssociatedTopologicalReduction ambient epsilon gamma tau.1 →
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ query : ℝ≥0, query ≤ associatedTransportTime ambient tau.1 →
            ∀ (labels : NormalizedLineLabeling ambient.incidence)
              (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient)
              (_relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed),
              ∀ atom : ambient.incidence.Atom,
                (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 < candidate.data.layers.bounds.ellHi →
                  atom ∈ completed := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded labels candidate completed relative atom before
  exact all_early_layers_mem admissible relative whole onlyC bounded
    (generic gamma whole initialized).2.1 atom before

end
end Boltzmann.Molecule.Definition317RelativePrefixEarlyCoverage
