module

public import Boltzmann.Molecule.PhysicalCollisionWordPrescribedLayers
public import Boltzmann.HardSphere.CanonicalCollisionWordClosedReduction

/-!
# Actual canonical prescribed reduction on a positive Footnote-6 band

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and
3.15--3.17, including the COMPLETE Footnote-6 paragraph, printed pages
25--30. For ell >= 1 and ell*tau <= query <= (ell+1)*tau, the actual
strict-past collision word receives the proved clipped physical layers.
Its final layer has the ORIGINAL window [(ell-1)*tau,query].

The existing complete associated reduction is used at the INTERNAL positive
width query/ell, whose associated horizon is proved equal to query. A
field-by-field relayer then retains the SAME raw incidence, actual global
maximal pieces, event equivalence, side incidences, parent clocks and particle
ownership. Only the physical layer data and their proved window obligations
are replaced. The final prescribed certificate has the ORIGINAL width tau;
the auxiliary width is not a new source convention or a public hypothesis.

The reduced path is the literal incoming-history free continuation. An
original collision at query is permitted; actual zero and grid collisions
strictly before query remain. Isolated physical lines and empty words remain.
There is no noGrid/strict-D premise, arbitrary future identity, zero-layer
zero-time construction, selected history oracle or AE claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

section Relayer

variable {d N : ℕ} {source : MoleculeData} {epsilon : ℝ}
  {trajectory : RawTrajectory d N} {auxiliary : ℝ≥0}
  (reduction : AssociatedTopologicalReduction source epsilon trajectory auxiliary)
  (layers : LayerData source.incidence) (links : InitialLinkData source.incidence)
  (tau terminal : ℝ≥0) (firstLayer : layers.bounds.ellLo = 1) (widthPositive : 0 < tau)
  (horizon : associatedTransportTime source auxiliary = terminal)
  (wellFormed : (⟨source.incidence, layers, links⟩ : MoleculeData).WellFormed)
  (band : InPrescribedTerminalBand ⟨source.incidence, layers, links⟩ tau terminal)
  (layerTimes : ∀ atom : source.incidence.Atom,
    reduction.events.eventTime atom ∈
      prescribedLayerTimeWindow ⟨source.incidence, layers, links⟩ tau terminal
        (layers.atomLayer atom))

include reduction firstLayer widthPositive horizon wellFormed band layerTimes

/-- Equality of the actual horizons keeps the full global carriers.
Only the target layer and link data, with their proved obligations, change. -/
private def relayerAssociatedPrescribedReduction :
    PrescribedTopologicalReduction ⟨source.incidence, layers, links⟩
      epsilon trajectory tau terminal := by
  subst terminal
  exact {
    dimension_at_least_two := reduction.dimension_at_least_two
    firstLayer_eq_one := firstLayer
    epsilon_pos := reduction.epsilon_pos
    tau_pos := widthPositive
    terminal_in_band := band
    moleculeWellFormed := wellFormed
    trajectoryAdmissible := reduction.trajectoryAdmissible
    segmentPieceEquiv := reduction.segmentPieceEquiv
    events := {
      eventTime := reduction.events.eventTime
      collisionEquiv := reduction.events.collisionEquiv
      overlapEmbedding := reduction.events.overlapEmbedding
      collision_time := reduction.events.collision_time
      overlap_time := reduction.events.overlap_time }
    collision_incidence := reduction.collision_incidence
    overlap_incidence := reduction.overlap_incidence
    parent_time_order := reduction.parent_time_order
    sameLine_sameParticle := reduction.sameLine_sameParticle
    layer_time := layerTimes }

private theorem relayerAssociatedPrescribedReduction_eventTime
    (atom : source.incidence.Atom) :
    (relayerAssociatedPrescribedReduction reduction layers links tau terminal firstLayer
      widthPositive horizon wellFormed band layerTimes).events.eventTime atom =
        reduction.events.eventTime atom := by
  subst terminal
  rfl

end Relayer

/-- Implementation-only positive width: its ell-fold horizon is the
actual query, while the eventual prescribed width remains the supplied tau. -/
private def positiveBandAuxiliaryWidth
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (query : ℝ≥0) (band : InPrescribedLayerBand ell tau.1 query) : PositiveLayerWidth := by
  have ellPos : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ellPositive)
  have queryPos : 0 < query := band.terminal_pos ellPositive
  exact ⟨query / (ell : ℝ≥0), div_pos queryPos ellPos⟩

private theorem positiveBandAuxiliaryWidth_horizon
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (query : ℝ≥0) (band : InPrescribedLayerBand ell tau.1 query) :
    (ell : ℝ≥0) * (positiveBandAuxiliaryWidth ell ellPositive tau query band).1 = query := by
  change (ell : ℝ≥0) * (query / (ell : ℝ≥0)) = query
  exact mul_div_cancel₀ query
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ellPositive)))

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)

/-- The SAME actual ordered collision word and event clocks, with the
original positive prescribed layers clipped at the supplied highest layer. -/
def strictPastCollisionWordPrescribedMoleculeData : MoleculeData :=
  physicalCollisionWordPrescribedMoleculeData regular.strictPastCollisionOrderedPairs
    ell ellPositive tau (fun event => regular.strictPastCollisionTime
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event))

/-- Actual sorted event times discharge every original well-formedness
field of the prescribed molecule; no layer or incidence alignment is supplied. -/
theorem strictPastCollisionWordPrescribedMoleculeData_wellFormed :
    (regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau).WellFormed := by
  apply physicalCollisionWordPrescribedMoleculeData_wellFormed
  intro first second ordered
  exact regular.strictMono_strictPastCollisionTime (show
    Fin.cast regular.strictPastCollisionOrderedPairs_length first <
      Fin.cast regular.strictPastCollisionOrderedPairs_length second from ordered)

/-- Every actual atom clock belongs to its EXACT original prescribed
closed window, with the final layer ending at the actual query. -/
theorem strictPastCollisionWordPrescribedMoleculeData_layer_time
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    regular.strictPastCollisionWordAtomTime atom ∈ prescribedLayerTimeWindow
      (regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau) tau.1 query
      ((regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau).layers.atomLayer
        atom) :=
  physicalCollisionWordPrescribedMoleculeData_layer_time _ _ _ _ _ query
    (fun event => (regular.strictPastCollisionTime_spec
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).2.le) atom

/-- The actual supplied positive band is the existing prescribed terminal
band on the constructed data, without rounding or changing the query. -/
theorem strictPastCollisionWordPrescribedMoleculeData_terminal_in_band
    (band : InPrescribedLayerBand ell tau.1 query) :
    InPrescribedTerminalBand
      (regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau) tau.1 query :=
  band

end Boltzmann.HardSphere.RegularTrajectoryOn

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (band : InPrescribedLayerBand ell tau.1 query)

include band

/-- The full existing prescribed reduction of the actual incoming-history
continuation on EVERY supplied positive Footnote-6 band, at the ORIGINAL tau. -/
def strictPastCollisionWordPositiveBandReduction :
    PrescribedTopologicalReduction
      (regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau) epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 query := by
  let width := positiveBandAuxiliaryWidth ell ellPositive tau query band
  have horizon : (ell : ℝ≥0) * width.1 = query :=
    positiveBandAuxiliaryWidth_horizon ell ellPositive tau query band
  let source := regular.strictPastCollisionWordMoleculeData ell ellPositive width horizon.symm.le
  let reduction := certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive width horizon.symm.le
  let target := regular.strictPastCollisionWordPrescribedMoleculeData ell ellPositive tau
  have sameHorizon : associatedTransportTime source width.1 = query :=
    (regular.strictPastCollisionWordMoleculeData_associatedTransportTime
      ell ellPositive width horizon.symm.le).trans horizon
  refine relayerAssociatedPrescribedReduction reduction target.layers target.links
    tau.1 query (by rfl) tau.2 sameHorizon
    (regular.strictPastCollisionWordPrescribedMoleculeData_wellFormed ell ellPositive tau)
    (regular.strictPastCollisionWordPrescribedMoleculeData_terminal_in_band
      ell ellPositive tau band) ?_
  intro atom
  rw [certificate.strictPastCollisionWordClosedReduction_eventTime
    regular ell ellPositive width horizon.symm.le]
  exact regular.strictPastCollisionWordPrescribedMoleculeData_layer_time ell ellPositive tau atom

/-- Relayering and horizon equality transport preserve the SAME original
actual event clock, including zero and closed physical grid ties. -/
theorem strictPastCollisionWordPositiveBandReduction_eventTime
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    (certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).events.eventTime atom =
        regular.strictPastCollisionWordAtomTime atom := by
  dsimp only [strictPastCollisionWordPositiveBandReduction]
  rw [relayerAssociatedPrescribedReduction_eventTime]
  exact certificate.strictPastCollisionWordClosedReduction_eventTime
    regular ell ellPositive _ _ atom

/-- The actual CLOSED collision occurrence has the same original atom
time, not merely the time of an unspecified equal-cardinality event map. -/
theorem strictPastCollisionWordPositiveBandReduction_collision_time
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).CollisionAtom) :
    ((certificate.strictPastCollisionWordPositiveBandReduction
      regular ell ellPositive tau band).events.collisionEquiv atom).time =
        regular.strictPastCollisionWordAtomTime atom.1 :=
  ((certificate.strictPastCollisionWordPositiveBandReduction
    regular ell ellPositive tau band).events.collision_time atom).symm.trans
      (certificate.strictPastCollisionWordPositiveBandReduction_eventTime
        regular ell ellPositive tau band atom.1)

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

end
