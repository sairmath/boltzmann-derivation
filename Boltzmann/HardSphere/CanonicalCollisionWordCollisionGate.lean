module

public import Boltzmann.HardSphere.CanonicalCollisionWordClosedReduction
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore
public import Boltzmann.Molecule.Definition73AssembledPhysicalCollisionCatalogue
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader
public import Boltzmann.Molecule.Definition715LocalContactIdentity

/-!
# The original completed-atom gate on an actual finite history

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, including the complete Footnote-6 paragraph, printed pages
27--30; Definition 7.3 and Remark 7.4(1), printed pages 64--65.
The canonical C-only molecule and its actual CLOSED reduction are derived
from the finite certified history. Its literal completedBefore gate detects
exactly the genuine collisions of the incoming free continuation among
ALL original non-strict pre-collisional contacts.

This uses closed layer bounds, not the strict associated domain. Zero-time
and grid-boundary events before the history query remain. At every time
strictly before that query, the original certificate's governing Boolean
therefore agrees with this literal gate ON pre-collisional pairs. No claim
is made about the Boolean on pairs not satisfying the contact condition.

The reduction belongs to the actual incoming continuation, not to the
unrestricted original future. Its completed atom set is not identified
with an arbitrary history oracle. No Footnote-6 band convention, prescribed
indicator, source measurability, or first-band obstruction is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal InnerProductSpace

noncomputable section

private theorem canonicalGate_atomOnLine_owner_cases
    {M : RawIncidence} (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {line : M.Line} (incident : M.AtomOnLine atom line) :
    line = M.lineOfEdge (M.portEdge presentation.bottomFirst) ∨
      line = M.lineOfEdge (M.portEdge presentation.bottomSecond) := by
  obtain ⟨port, hatom, owner⟩ := incident
  have bottom : ∃ lower : M.Port,
      lower ∈ M.bottomPortsAt atom ∧ M.lineOfEdge (M.portEdge lower) = line := by
    cases side : M.portSide port with
    | bottom => exact ⟨port, (M.mem_bottomPortsAt atom port).mpr ⟨hatom, side⟩, owner⟩
    | top =>
        have top : M.EdgeAtAtomOnSide atom .top (M.portEdge port) :=
          (M.edgeAtAtomOnSide_iff atom .top _).mpr ⟨port, hatom, side, rfl⟩
        obtain ⟨edge, serial⟩ := hpath.exists_serialAt_of_top_incidence top
        obtain ⟨lower, hbase, hside, hedge⟩ :=
          (M.edgeAtAtomOnSide_iff atom .bottom edge).mp serial.1
        refine ⟨lower, (M.mem_bottomPortsAt atom lower).mpr ⟨hbase, hside⟩, ?_⟩
        exact (congrArg M.lineOfEdge hedge).trans (serial.2.2.trans owner)
  obtain ⟨lower, member, owner⟩ := bottom
  rcases presentation.bottom_exhaustive lower member with first | second
  · exact Or.inl (by simpa only [first] using owner.symm)
  · exact Or.inr (by simpa only [second] using owner.symm)

private theorem canonicalGate_pair_eq_presentation_of_intersects
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence) {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (intersects : NormalizedParticlePairIntersectsAtAtom data labels pair atom) :
    pair.1 = Sym2.mk
      (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)))
      (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))) := by
  obtain ⟨firstLine, secondLine, equal, firstIncident, secondIncident⟩ := intersects
  rcases canonicalGate_atomOnLine_owner_cases hpath presentation firstIncident with first | first <;>
    rcases canonicalGate_atomOnLine_owner_cases hpath presentation secondIncident with second | second
  · apply False.elim
    apply pair.2
    rw [equal, first, second]
    exact Sym2.mk_isDiag_iff.mpr rfl
  · simpa only [first, second] using equal
  · rw [equal, first, second]
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  · apply False.elim
    apply pair.2
    rw [equal, first, second]
    exact Sym2.mk_isDiag_iff.mpr rfl

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

/-- The actual incoming continuation obeys the existing molecule gate
at its SAME reduction's completed atoms, at every nonnegative time.
Original pre-collision remains non-strict, including grazing contacts. -/
theorem particlePairCollisionAt_historyFreeContinuation_iff_completedBeforeGate
    (time : ℝ≥0) (pair : DistinctParticlePair N) :
    let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
    let reduction := certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound
    let eta := historyFreeContinuation (restrictTrajectory certificate.trajectory query)
    ParticlePairCollisionAt epsilon eta time pair ↔
      ParticlePairPrecollisionalAt epsilon eta time pair ∧
        MoleculePrescribedGate data regular.strictPastCollisionWordLineLabeling
          (reduction.completedBefore time) pair := by
  let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
  let hpath : data.incidence.LinePathWellFormed :=
    physicalCollisionWordRawIncidence_linePathWellFormed regular.strictPastCollisionOrderedPairs
  let labels : NormalizedLineLabeling data.incidence := regular.strictPastCollisionWordLineLabeling
  let presentations : data.incidence.Definition73AtomBranchPresentationFamily :=
    physicalCollisionWordAtomBranchPresentationFamily regular.strictPastCollisionOrderedPairs
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    certificate.strictPastCollisionWordAssociatedState regular
  let reduction := certificate.strictPastCollisionWordClosedReduction
    regular ell ellPositive tau queryBound
  let eta := historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  change ParticlePairCollisionAt epsilon eta time pair ↔
    ParticlePairPrecollisionalAt epsilon eta time pair ∧
      MoleculePrescribedGate data labels (reduction.completedBefore time) pair
  have hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    certificate.strictPastCollisionWordAssociatedState_all_mem_regularContactStateSet regular
  have horder : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent := regular.strictPastCollisionWordAtomTime_lt_of_parent
  have hinjective : Function.Injective state.2 :=
    regular.strictPastCollisionWordMoleculeData_realTime_injective ell ellPositive tau queryBound
  have hC : data.incidence.IsCMolecule :=
    physicalCollisionWordRawIncidence_isCMolecule regular.strictPastCollisionOrderedPairs
  have assembly : hpath.definition73AssembledTrajectory labels state.1 state.2 = eta :=
    certificate.strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation regular
  have eventTime (atom : data.incidence.Atom) :
      (reduction.events.eventTime atom : ℝ) = state.2 atom := by
    exact congrArg (fun clock : ℝ≥0 => (clock : ℝ))
      (certificate.strictPastCollisionWordClosedReduction_eventTime
        regular ell ellPositive tau queryBound atom)
  have completed_iff (atom : data.incidence.Atom) :
      atom ∈ reduction.completedBefore time ↔ state.2 atom < (time : ℝ) := by
    simp only [AssociatedTopologicalReduction.completedBefore,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eventTime atom]
    rfl
  have catalogue : ParticlePairCollisionAt epsilon eta time pair ↔
      ∃ atom : data.incidence.CollisionAtom, state.2 atom.1 = (time : ℝ) ∧
        pair.1 = Sym2.mk
          (labels (data.incidence.lineOfEdge (data.incidence.portEdge
            (presentations atom.1).bottomFirst)))
          (labels (data.incidence.lineOfEdge (data.incidence.portEdge
            (presentations atom.1).bottomSecond))) := by
    rw [← assembly]
    exact
      hpath.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
        labels presentations certificate.diameter_positive state hregular horder hinjective time pair
  constructor
  · intro collision
    refine ⟨collision.precollisional, ?_⟩
    obtain ⟨atom, timeEqual, pairEqual⟩ := catalogue.mp collision
    have eventEqual : reduction.events.eventTime atom.1 = time :=
      Subtype.ext ((eventTime atom.1).trans timeEqual)
    refine ⟨atom.1, ?_, ?_⟩
    · simpa only [eventEqual] using
        reduction.isEnabledNextCollisionAtom_completedBefore atom
    · refine ⟨_, _, pairEqual, ?_, ?_⟩
      · exact ⟨(presentations atom.1).bottomFirst,
          ((data.incidence.mem_bottomPortsAt atom.1 _).mp
            (presentations atom.1).bottomFirst_mem).1, rfl⟩
      · exact ⟨(presentations atom.1).bottomSecond,
          ((data.incidence.mem_bottomPortsAt atom.1 _).mp
            (presentations atom.1).bottomSecond_mem).1, rfl⟩
  · rintro ⟨precollisional, atom, ready, intersects⟩
    let presentation := presentations atom
    have time_le : (time : ℝ) ≤ state.2 atom :=
      le_of_not_gt (fun before => ready.2.1 ((completed_iff atom).mpr before))
    have bottomCell {edge : data.incidence.Edge}
        (bottom : data.incidence.EdgeAtAtomOnSide atom .bottom edge) :
        time ∈ definition73EdgeTimeCell state.2 edge := by
      constructor
      · intro child top
        have parentRelation : data.incidence.Parent atom child :=
          ⟨edge, hpath.definition73EdgeForm_eq_bond_of_bottom_top bottom top, bottom, top⟩
        have child_ne : child ≠ atom := by
          intro equal
          have before := horder atom child parentRelation
          rw [equal] at before
          exact lt_irrefl _ before
        exact (completed_iff child).mp (ready.2.2
          ((mem_properDescendantsOf data atom child).mpr
            ⟨child_ne, data.incidence.isDescendant_of_parent parentRelation⟩))
      · intro other otherBottom
        have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherBottom bottom
        simpa only [equal] using time_le
    have pairCanonical :=
      canonicalGate_pair_eq_presentation_of_intersects hpath labels presentation pair intersects
    have distinct := hpath.definition73AssembledTrajectory_presentation_labels_ne labels presentation
    have displayedPair : pair = distinctParticlePair
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)))
        distinct := Subtype.ext pairCanonical
    rw [displayedPair] at precollisional
    obtain ⟨normal, pre⟩ :=
      (particlePairPrecollisionalAt_distinctParticlePair_iff distinct).mp precollisional
    let incoming := presentation.incomingPhasePair state.1
    have firstRead : eta time
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst))) =
        Kinetic.freeTransport (time : ℝ) incoming.1 := by
      rw [← assembly]
      exact
        hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell labels state.1 state.2
          horder _ time (bottomCell
            (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem))
    have secondRead : eta time
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))) =
        Kinetic.freeTransport (time : ℝ) incoming.2 := by
      rw [← assembly]
      exact
        hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell labels state.1 state.2
          horder _ time (bottomCell
            (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem))
    have contact := pre.2.1
    have radius : ‖incoming.1.1 - incoming.2.1 +
        (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon := by
      have normContact := congrArg norm contact.1
      rw [norm_smul, Real.norm_of_nonneg certificate.diameter_positive.le,
        contact.2, mul_one] at normContact
      change ‖(eta time (labels (data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomFirst)))).1 -
        (eta time (labels (data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomSecond)))).1‖ = epsilon at normContact
      rw [firstRead, secondRead] at normContact
      change ‖(incoming.1.1 + (time : ℝ) • incoming.1.2) -
        (incoming.2.1 + (time : ℝ) • incoming.2.2)‖ = epsilon at normContact
      convert normContact using 1
      congr 1
      module
    have incomingTime : (time : ℝ) ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
      have monotone :
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + (time : ℝ) • (incoming.1.2 - incoming.2.2)⟫_ℝ ≤
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + state.2 atom • (incoming.1.2 - incoming.2.2)⟫_ℝ := by
        simp only [inner_add_right, real_inner_smul_right]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right time_le real_inner_self_nonneg)
      exact monotone.trans_lt (hregular atom).1
    have timeEqual : state.2 atom = (time : ℝ) :=
      definition715_strictIncomingContact_time_unique incoming
        (hregular atom).1 (hregular atom).2.1 incomingTime radius
    exact catalogue.mpr ⟨⟨atom, hC atom⟩, timeEqual, pairCanonical⟩

/-- Strictly before the original query, the actual governing Boolean
equals the SAME completed-atom gate on every original pre-collisional
pair. No claim at the original terminal collision is inferred. -/
theorem governingProperty_iff_strictPastCollisionWord_completedBeforeGate
    (time : ℝ≥0) (before : time < query) (pair : DistinctParticlePair N)
    (precollisional : ParticlePairPrecollisionalAt epsilon certificate.trajectory time pair) :
    let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
    let reduction := certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound
    Pro time (certificate.history time) pair = true ↔
      MoleculePrescribedGate data regular.strictPastCollisionWordLineLabeling
        (reduction.completedBefore time) pair := by
  let eta := historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  have historyAgreement : TrajectoryPrefixEquivalent query eta certificate.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  have point : eta time = certificate.trajectory time :=
    (trajectoryPrefixEquivalent_iff.mp historyAgreement) time before.le
  have preEta : ParticlePairPrecollisionalAt epsilon eta time pair := by
    simpa only [ParticlePairPrecollisionalAt, PrecollisionalAt, point] using precollisional
  have collisions : ParticlePairCollisionAt epsilon eta time pair ↔
      ParticlePairCollisionAt epsilon certificate.trajectory time pair := by
    constructor
    · rintro ⟨first, second, normal, pairEqual, collision⟩
      exact ⟨first, second, normal, pairEqual,
        (historyAgreement.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision⟩
    · rintro ⟨first, second, normal, pairEqual, collision⟩
      exact ⟨first, second, normal, pairEqual,
        (historyAgreement.collisionAtPair_iff_of_lt before epsilon first second normal).mpr collision⟩
  have gate := certificate.particlePairCollisionAt_historyFreeContinuation_iff_completedBeforeGate
    regular ell ellPositive tau queryBound time pair
  constructor
  · intro enabled
    exact (gate.mp (collisions.mpr ((certificate.pairCollision_iff time pair).mpr
      ⟨precollisional, enabled⟩))).2
  · intro enabled
    exact ((certificate.pairCollision_iff time pair).mp
      (collisions.mp (gate.mpr ⟨preEta, enabled⟩))).2

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
