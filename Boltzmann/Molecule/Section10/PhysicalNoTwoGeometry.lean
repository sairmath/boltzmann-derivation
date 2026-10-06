module

public import Boltzmann.Molecule.Proposition104NoTwoOvSegments
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Two contacts of maximal Euclidean free-flight pieces

For Proposition 10.4(2), printed pages 96--97 and footnote 11 of the locked
paper, incidence supplies closure membership without prescribing which side
of either event belongs to the piece. Order-connectedness recovers the entire
strict interval between two distinct closure times and its endpoint germs.
The existing Euclidean two-contact calculation then makes the actual incoming
relative velocity, and hence the physical contact scalar, vanish at the later
event. This is the geometric obstruction; regular event data will exclude it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- An order-connected carrier contains the strict interval between two
points in its closure, including when either endpoint is absent. -/
theorem section10_Ioo_subset_of_mem_closure_ordConnected
    {carrier : Set ℝ≥0} (connected : carrier.OrdConnected)
    {s t : ℝ≥0} (hs : s ∈ closure carrier) (ht : t ∈ closure carrier) :
    Set.Ioo s t ⊆ carrier := by
  intro u hu
  obtain ⟨a, hau, ha⟩ := mem_closure_iff.mp hs (Set.Iio u) isOpen_Iio hu.1
  obtain ⟨b, hub, hb⟩ := mem_closure_iff.mp ht (Set.Ioi u) isOpen_Ioi hu.2
  exact connected.out ha hb ⟨le_of_lt hau, le_of_lt hub⟩

/-- Distinct closure times generate the correctly oriented endpoint germs;
the original molecular incidences may use either side. -/
theorem TrajectoryLinearPiece.approaches_of_two_closure_times
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon s t : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon)
    (hs : s ∈ closure piece.times) (ht : t ∈ closure piece.times)
    (hst : s < t) :
    piece.ApproachesTimeFromSide .top s ∧
      piece.ApproachesTimeFromSide .bottom t := by
  have interval := section10_Ioo_subset_of_mem_closure_ordConnected
    piece.ordConnected hs ht
  have first : s ∈ closure (Set.Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact ⟨le_rfl, hst.le⟩
  have last : t ∈ closure (Set.Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact ⟨hst.le, le_rfl⟩
  constructor
  · change s ∈ closure (piece.times ∩ Set.Ioi s)
    exact closure_mono (show Set.Ioo s t ⊆ piece.times ∩ Set.Ioi s from
      fun _ hu => ⟨interval hu, hu.1⟩) first
  · apply Or.inl
    exact closure_mono (show Set.Ioo s t ⊆ piece.times ∩ Set.Iio t from
      fun _ hu => ⟨interval hu, hu.2⟩) last

/-- Two genuine contacts on two free-flight pieces force zero actual incoming
contact scalar at the later time. Only closure membership is required of the
four endpoint incidences. -/
theorem maximalTrajectoryLinearPieces_contactScalar_zero_of_two_closure_contacts
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {horizon s t : ℝ≥0}
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (admissible : AdmissibleTrajectoryOn epsilon gamma (Set.Icc 0 horizon))
    (first second : MaximalTrajectoryLinearPiece gamma horizon)
    (hfirstStart : s ∈ closure first.1.times)
    (hfirstEnd : t ∈ closure first.1.times)
    (hsecondStart : s ∈ closure second.1.times)
    (hsecondEnd : t ∈ closure second.1.times)
    (hst : s < t) (htHorizon : t ≤ horizon)
    {firstNormal secondNormal : Boltzmann.Velocity d}
    (firstContact : ContactAtNormal epsilon
      (trajectoryPosition gamma first.1.particle s)
      (trajectoryPosition gamma second.1.particle s) firstNormal)
    (secondContact : PrecollisionalAt epsilon gamma t
      first.1.particle second.1.particle secondNormal) :
    contactNormalVelocityScalar (gamma t) first.1.particle second.1.particle = 0 := by
  have firstGerms := first.1.approaches_of_two_closure_times
    hfirstStart hfirstEnd hst
  have secondGerms := second.1.approaches_of_two_closure_times
    hsecondStart hsecondEnd hst
  obtain ⟨_, firstVelocity, _, secondVelocity, _, hfirstVelocity,
      _, hsecondVelocity, hvelocities, _, _⟩ :=
    maximalTrajectoryLinearPieces_persistent_contact_of_two_contacts
      hdimension hepsilon admissible first second
      firstGerms.1 secondGerms.1 firstGerms.2 secondGerms.2
      hst htHorizon firstContact secondContact
  have firstCarrier := section10_Ioo_subset_of_mem_closure_ordConnected
    first.1.ordConnected hfirstStart hfirstEnd
  have secondCarrier := section10_Ioo_subset_of_mem_closure_ordConnected
    second.1.ordConnected hsecondStart hsecondEnd
  have endClosure : t ∈ closure (Set.Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact ⟨hst.le, le_rfl⟩
  have intervalLeft : Set.Ioo s t ⊆ Set.Icc (0 : ℝ≥0) horizon ∩ Set.Iic t := by
    intro u hu
    exact ⟨⟨zero_le, hu.2.le.trans htHorizon⟩, hu.2.le⟩
  have firstAtEnd : trajectoryVelocity gamma first.1.particle t = firstVelocity :=
    ((admissible.velocityLeftContinuous first.1.particle t ⟨zero_le, htHorizon⟩).mono
      intervalLeft).eq_const_of_mem_closure endClosure
        (hfirstVelocity.mono firstCarrier)
  have secondAtEnd : trajectoryVelocity gamma second.1.particle t = secondVelocity :=
    ((admissible.velocityLeftContinuous second.1.particle t ⟨zero_le, htHorizon⟩).mono
      intervalLeft).eq_const_of_mem_closure endClosure
        (hsecondVelocity.mono secondCarrier)
  have actualVelocities : Boltzmann.velocity (gamma t first.1.particle) =
      Boltzmann.velocity (gamma t second.1.particle) :=
    firstAtEnd.trans (hvelocities.trans secondAtEnd.symm)
  simp only [contactNormalVelocityScalar, actualVelocities, sub_self, inner_zero_left]

end

end Boltzmann.Molecule
