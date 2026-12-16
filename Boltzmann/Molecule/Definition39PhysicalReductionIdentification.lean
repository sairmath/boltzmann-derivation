module

public import Boltzmann.Molecule.CompletedPrescribedReduction

/-!
# Unique physical identifications of C-reductions of one history

Remark 3.9 is used here at its physical observation level: two genuine
C-reductions of the SAME incoming-history continuation have one atom
identification retaining every actual collision time, and one maximal
segment identification retaining the WHOLE actual maximal piece. Both
maps are constructed from the real bijections in Definition 3.8.

No equality or isomorphism of initial links, full molecule data or layer
choices at grid ties is asserted. The theorem also does not assert that
embeddings of this physical C-core into an ambient molecule are unique.
These distinctions matter for the existential geometric Definition-3.17
subset test. Existence of the individual reductions remains explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private def allAtomOccurrenceEquiv
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (onlyC : data.IsCMolecule) :
    data.incidence.Atom ≃ CollisionOccurrenceOn epsilon gamma terminal :=
  (show data.incidence.Atom ≃ data.incidence.CollisionAtom from
    { toFun := fun atom => ⟨atom, onlyC atom⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans reduction.events.collisionEquiv

private theorem allAtomOccurrenceEquiv_time
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : CompletedPrescribedTopologicalReduction data epsilon gamma tau terminal)
    (onlyC : data.IsCMolecule) (atom : data.incidence.Atom) :
    (allAtomOccurrenceEquiv reduction onlyC atom).time = reduction.events.eventTime atom :=
  (reduction.events.collision_time ⟨atom, onlyC atom⟩).symm

/-- The actual collision clock uniquely determines the physical atom
identification between any two C-reductions of the same trajectory and
terminal. Empty collision carriers are included. -/
theorem existsUnique_atomPhysicalIdentification
    {d N : ℕ} {firstData secondData : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau sigma terminal : ℝ≥0}
    (first : CompletedPrescribedTopologicalReduction firstData epsilon gamma tau terminal)
    (second : CompletedPrescribedTopologicalReduction secondData epsilon gamma sigma terminal)
    (firstC : firstData.IsCMolecule) (secondC : secondData.IsCMolecule) :
    ∃! atoms : firstData.incidence.Atom ≃ secondData.incidence.Atom,
      ∀ atom, second.events.eventTime (atoms atom) = first.events.eventTime atom := by
  let firstEvents := allAtomOccurrenceEquiv first firstC
  let secondEvents := allAtomOccurrenceEquiv second secondC
  let atoms := firstEvents.trans secondEvents.symm
  have physical (atom : firstData.incidence.Atom) :
      secondEvents (atoms atom) = firstEvents atom := secondEvents.apply_symm_apply _
  have clocks (atom : firstData.incidence.Atom) :
      second.events.eventTime (atoms atom) = first.events.eventTime atom := by
    exact (allAtomOccurrenceEquiv_time second secondC (atoms atom)).symm.trans
      ((congrArg (fun event : CollisionOccurrenceOn epsilon gamma terminal => event.time)
        (physical atom)).trans (allAtomOccurrenceEquiv_time first firstC atom))
  refine ⟨atoms, clocks, ?_⟩
  intro other otherClocks
  apply Equiv.ext
  intro atom
  apply secondEvents.injective
  apply Subtype.ext
  exact (allAtomOccurrenceEquiv_time second secondC (other atom)).trans
    ((otherClocks atom).trans ((clocks atom).symm.trans
      (allAtomOccurrenceEquiv_time second secondC (atoms atom)).symm))

/-- The original maximal-piece bijections uniquely identify all maximal
segments, retaining the complete physical piece (particle, global times
and virtual phase), including every collision-free particle. -/
theorem existsUnique_segmentPhysicalIdentification
    {d N : ℕ} {firstData secondData : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau sigma terminal : ℝ≥0}
    (first : CompletedPrescribedTopologicalReduction firstData epsilon gamma tau terminal)
    (second : CompletedPrescribedTopologicalReduction secondData epsilon gamma sigma terminal) :
    ∃! segments : firstData.incidence.MaximalOvSegment ≃ secondData.incidence.MaximalOvSegment,
      ∀ segment, second.segmentPieceEquiv (segments segment) = first.segmentPieceEquiv segment := by
  refine ⟨first.segmentPieceEquiv.trans second.segmentPieceEquiv.symm,
    fun _ => second.segmentPieceEquiv.apply_symm_apply _, ?_⟩
  intro other same
  apply Equiv.ext
  intro segment
  apply second.segmentPieceEquiv.injective
  exact (same segment).trans (second.segmentPieceEquiv.apply_symm_apply _).symm

end
end Boltzmann.Molecule.CompletedPrescribedTopologicalReduction
