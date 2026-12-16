module

public import Boltzmann.HardSphere.CertifiedFirstEventSourceCriterion
public import Boltzmann.HardSphere.Section5ActualAEClusterSupport
public import Boltzmann.HardSphere.Section14ActualOneAtomGeometry
public import Boltzmann.Molecule.ActualCollisionOutgoingContactExclusion
public import Boltzmann.Molecule.Definition73OneCollisionFullReduction

/-!
# The actual sole-C collision on its original particle subset

The original one-atom connected geometry has exactly the two displayed
particle lines. Strict incoming radius contact enables the first actual
subset event under the real particle cap. Its genuine outgoing right germ
has positive radial scalar. A least-second-event argument, using the
actual finite collision set and the incoming endpoint free-flight reader,
therefore excludes every further collision through the original horizon.

This supplies the actual closed trajectory needed by the subsequent
single-C BODY construction. The original subset, physical particle labels,
incoming event value and ordered C serial output are retained. No BODY,
operator, kernel or selected-flow equality is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleCContact

open Classical MeasureTheory Filter Set Boltzmann.Molecule
open Section5ActualAE
open scoped NNReal Topology InnerProductSpace

noncomputable section

private theorem affine_radial_compare {d : ℕ}
    (phases : PhasePoint d × PhasePoint d) (first second : ℝ) :
    ⟪phases.1.2 - phases.2.2,
      phases.1.1 - phases.2.1 + first • (phases.1.2 - phases.2.2)⟫_ℝ =
      ⟪phases.1.2 - phases.2.2,
        phases.1.1 - phases.2.1 + second • (phases.1.2 - phases.2.2)⟫_ℝ +
        (first - second) * ⟪phases.1.2 - phases.2.2,
          phases.1.2 - phases.2.2⟫_ℝ := by
  simp only [inner_add_right, real_inner_smul_right]
  ring

private theorem free_relative {d : ℕ} (first second : PhasePoint d) (time : ℝ) :
    (Kinetic.freeTransport time first).1 - (Kinetic.freeTransport time second).1 =
      first.1 - second.1 + time • (first.2 - second.2) := by
  change (first.1 + time • first.2) - (second.1 + time • second.2) = _
  module

private theorem free_contact_radius {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (phases : PhasePoint d × PhasePoint d) (time : ℝ)
    (contact : Precollisional epsilon (Kinetic.freeTransport time phases.1)
      (Kinetic.freeTransport time phases.2)) :
    ‖phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)‖ = epsilon := by
  obtain ⟨normal, atNormal⟩ := contact
  have relative : phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2) =
      epsilon • normal := (free_relative phases.1 phases.2 time).symm.trans atNormal.1.1
  rw [relative, norm_smul, atNormal.1.2, mul_one, Real.norm_eq_abs, abs_of_pos positive]

private theorem free_contact_radial_nonpos {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (phases : PhasePoint d × PhasePoint d) (time : ℝ)
    (contact : Precollisional epsilon (Kinetic.freeTransport time phases.1)
      (Kinetic.freeTransport time phases.2)) :
    ⟪phases.1.2 - phases.2.2,
      phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2)⟫_ℝ ≤ 0 := by
  obtain ⟨normal, atNormal⟩ := contact
  have relative : phases.1.1 - phases.2.1 + time • (phases.1.2 - phases.2.2) =
      epsilon • normal := (free_relative phases.1 phases.2 time).symm.trans atNormal.1.1
  rw [relative, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos positive.le atNormal.2

private theorem no_free_contact_before {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (phases : PhasePoint d × PhasePoint d)
    {event earlier : ℝ}
    (incoming : event ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2))
    (radius : ‖phases.1.1 - phases.2.1 + event • (phases.1.2 - phases.2.2)‖ = epsilon)
    (before : earlier < event) :
    ¬ Precollisional epsilon (Kinetic.freeTransport earlier phases.1)
      (Kinetic.freeTransport earlier phases.2) := by
  intro contact
  have earlierIncoming : earlier ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) := by
    change ⟪phases.1.2 - phases.2.2,
      phases.1.1 - phases.2.1 + earlier • (phases.1.2 - phases.2.2)⟫_ℝ < 0
    rw [affine_radial_compare phases earlier event]
    have payment : (earlier - event) * ⟪phases.1.2 - phases.2.2,
        phases.1.2 - phases.2.2⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr before.le) real_inner_self_nonneg
    change ⟪phases.1.2 - phases.2.2,
      phases.1.1 - phases.2.1 + event • (phases.1.2 - phases.2.2)⟫_ℝ < 0 at incoming
    linarith
  have same := definition715_strictIncomingContact_time_unique phases earlierIncoming
    (free_contact_radius positive phases earlier contact) incoming radius
  exact (ne_of_lt before) same

/-- The genuine C serial output remains strictly outgoing at every later
affine time, so even the original non-strict precollision is impossible. -/
theorem singleC_serialOutput_noLaterPrecollision {d : ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (phases : PhasePoint d × PhasePoint d)
    {event query : ℝ}
    (incoming : event ∈ definition73IncomingTimes
      (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2))
    (radius : ‖phases.1.1 - phases.2.1 + event • (phases.1.2 - phases.2.2)‖ = epsilon)
    (after : event ≤ query) :
    let outgoing := definition73SerialOutput .C epsilon (event, phases)
    ¬ Precollisional epsilon (Kinetic.freeTransport query outgoing.1)
      (Kinetic.freeTransport query outgoing.2) := by
  dsimp only
  let outgoing := definition73SerialOutput .C epsilon (event, phases)
  have radialAtEvent : 0 < ⟪outgoing.1.2 - outgoing.2.2,
      outgoing.1.1 - outgoing.2.1 + event • (outgoing.1.2 - outgoing.2.2)⟫_ℝ := by
    dsimp only [outgoing]
    rw [definition73SerialOutput_collision_contact_inner_eq_neg positive phases radius]
    exact neg_pos.mpr incoming
  have radialLater : 0 < ⟪outgoing.1.2 - outgoing.2.2,
      outgoing.1.1 - outgoing.2.1 + query • (outgoing.1.2 - outgoing.2.2)⟫_ℝ := by
    rw [affine_radial_compare outgoing query event]
    have payment := mul_nonneg (sub_nonneg.mpr after)
      (real_inner_self_nonneg (x := outgoing.1.2 - outgoing.2.2))
    linarith
  intro contact
  exact (not_le_of_gt radialLater) (free_contact_radial_nonpos positive outgoing query contact)

private theorem sole_pair_precollision {d K : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d K} {query : ℝ≥0}
    (first second : Fin K)
    (cover : ∀ particle : Fin K, particle = first ∨ particle = second)
    (pair : DistinctParticlePair K)
    (contact : ParticlePairPrecollisionalAt epsilon gamma query pair) :
    Precollisional epsilon (gamma query first) (gamma query second) := by
  obtain ⟨left, right, normal, _samePair, pre⟩ := contact
  rcases cover left with rfl | rfl <;> rcases cover right with rfl | rfl
  · exact (pre.1 rfl).elim
  · exact ⟨normal, pre.2⟩
  · exact ⟨-normal, precollisionalAtNormal_swap_neg pre.2⟩
  · exact (pre.1 rfl).elim

private theorem freeContinuation_zero_read
    {d K : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d K epsilon}
    {initial : Configuration d K} (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (query : ℝ≥0) (particle : Fin K) :
    historyFreeContinuation (restrictTrajectory certificate.trajectory 0) query particle =
      Kinetic.freeTransport (query : ℝ) (initial particle) := by
  rw [historyFreeContinuation_apply_of_ge _ zero_le]
  simp only [NNReal.coe_zero, sub_zero]
  change Kinetic.freeTransport (query : ℝ) (certificate.trajectory 0 particle) = _
  rw [certificate.initial]

private theorem first_actual_collision
    {d K : ℕ} {epsilon : ℝ} {Lambda Gamma : ℕ} {initial : Configuration d K}
    (certificate : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (cap : 2 ≤ Lambda) (first second : Fin K) (different : first ≠ second)
    (cover : ∀ particle : Fin K, particle = first ∨ particle = second)
    {event horizon : ℝ≥0} (interior : event < horizon)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (incoming : (event : ℝ) ∈ definition73IncomingTimes
      ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2))
    (radius : ‖(initial first).1 - (initial second).1 +
      (event : ℝ) • ((initial first).2 - (initial second).2)‖ = epsilon) :
    TrajectoryPrefixEquivalent event certificate.trajectory
      (historyFreeContinuation (restrictTrajectory certificate.trajectory 0)) ∧
      ∃ normal : Velocity d, CollisionAtPair epsilon certificate.trajectory event first second normal := by
  let continuation := historyFreeContinuation (restrictTrajectory certificate.trajectory 0)
  let admissible := admissibleTrajectory_historyFreeContinuation certificate.admissible 0
  have freeNoCollision : ∀ query, ¬ CollisionAt epsilon continuation query := by
    intro query collision
    have past := ((collisionAt_historyFreeContinuation_iff certificate.admissible 0 query).mp collision).1
    exact (not_lt_of_ge zero_le) past
  have freeRegular : RegularTrajectoryOn epsilon continuation event :=
    ⟨admissible, (Set.finite_empty.subset (by
      rintro query ⟨collision, _bounded⟩
      exact (freeNoCollision query collision).elim))⟩
  have emptyPast : freeRegular.strictPastCollisionTimeFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro query member
    exact freeNoCollision query (freeRegular.mem_strictPastCollisionTimeFinset.mp member).1
  have lengthZero : freeRegular.strictPastCollisionOrderedPairs.length = 0 := by
    rw [freeRegular.strictPastCollisionOrderedPairs_length]
    simp only [RegularTrajectoryOn.strictPastCollisionCount, emptyPast, Finset.card_empty]
  letI : IsEmpty (Fin freeRegular.strictPastCollisionOrderedPairs.length) :=
    ⟨fun index => by have bound := index.isLt; omega⟩
  have enabled : section4CausalHistoryGoverning .particleLineCount Lambda Gamma event
      (admissibleHistoryOfTrajectory continuation admissible event)
      (distinctParticlePair first second different) = true := by
    apply (section4CausalHistoryGoverning_actual_iff freeRegular
      .particleLineCount Lambda Gamma (distinctParticlePair first second different)).mpr
    rw [freeRegular.section4FiniteHistoryPairGate_mk]
    exact (section4UnlayeredGraphGate_empty_iff
      (orderedPhysicalCollisionWordGraph freeRegular.strictPastCollisionOrderedPairs)
      .particleLineCount Lambda Gamma first second different).mpr cap
  have pre : ParticlePairPrecollisionalAt epsilon continuation event
      (distinctParticlePair first second different) := by
    rw [particlePairPrecollisionalAt_distinctParticlePair_iff different]
    have concrete := collisionAtPair_definition73OneCollisionTrajectory certificate.diameter_positive
      (initial first, initial second) event incoming radius
    have purePre : PrecollisionalAtNormal epsilon
        (Kinetic.freeTransport (event : ℝ) (initial first))
        (Kinetic.freeTransport (event : ℝ) (initial second))
        (definition73ContactNormal epsilon ((event : ℝ), (initial first, initial second))) := by
      simpa [definition73OneCollisionTrajectory] using concrete.precollisional.2
    refine ⟨definition73ContactNormal epsilon ((event : ℝ), (initial first, initial second)),
      different, ?_⟩
    simpa only [continuation, freeContinuation_zero_read] using purePre
  have rejected : ∀ query : ℝ≥0, query ∈ Ico 0 event →
      ∀ pair : DistinctParticlePair K,
        ParticlePairPrecollisionalAt epsilon continuation query pair →
          section4CausalHistoryGoverning .particleLineCount Lambda Gamma query
            (admissibleHistoryOfTrajectory continuation admissible query) pair = false := by
    intro query bounded pair earlier
    have contact := sole_pair_precollision first second cover pair earlier
    simp only [continuation, freeContinuation_zero_read] at contact
    exact (no_free_contact_before certificate.diameter_positive (initial first, initial second)
      incoming radius (by exact_mod_cast bounded.2) contact).elim
  have firstEvent := (certificate.prefixEquivalent_and_pairCollision_iff_freeContinuationFirstEvent
    (a := 0) zero_le (regular.mono interior.le) (distinctParticlePair first second different)).mpr
      ⟨rejected, pre, enabled⟩
  exact ⟨firstEvent.1,
    (particlePairCollisionAt_distinctParticlePair_iff different).mp firstEvent.2⟩

private theorem actual_collision_tail
    {d K : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d K epsilon}
    {initial : Configuration d K} (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (first second : Fin K) (different : first ≠ second)
    (cover : ∀ particle : Fin K, particle = first ∨ particle = second)
    {event horizon : ℝ≥0} (interior : event < horizon)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
    (before : TrajectoryPrefixEquivalent event certificate.trajectory
      (historyFreeContinuation (restrictTrajectory certificate.trajectory 0)))
    {normal : Velocity d} (collision : CollisionAtPair epsilon certificate.trajectory event first second normal)
    (incoming : (event : ℝ) ∈ definition73IncomingTimes
      ((initial first).1 - (initial second).1) ((initial first).2 - (initial second).2))
    (radius : ‖(initial first).1 - (initial second).1 +
      (event : ℝ) • ((initial first).2 - (initial second).2)‖ = epsilon) :
    (∀ query : ℝ≥0, query ∈ Ioc event horizon → ¬ CollisionAt epsilon certificate.trajectory query) ∧
      ∀ query : ℝ≥0, query ∈ Ioc event horizon →
        certificate.trajectory query = fun particle => Kinetic.freeTransport (query : ℝ)
          (if particle = first then
            (definition73SerialOutput .C epsilon ((event : ℝ), (initial first, initial second))).1
          else (definition73SerialOutput .C epsilon ((event : ℝ), (initial first, initial second))).2) := by
  let phases := (initial first, initial second)
  let outgoing := definition73SerialOutput .C epsilon ((event : ℝ), phases)
  have incomingRead : ∀ particle, certificate.trajectory event particle =
      Kinetic.freeTransport (event : ℝ) (initial particle) := by
    intro particle
    rw [trajectoryPrefixEquivalent_iff.mp before event le_rfl]
    exact freeContinuation_zero_read certificate event particle
  let bridge := Definition715PhysicalAffineContactBridge.ofCollisionAtPair
    (z := phases) certificate.diameter_positive certificate.admissible collision
      (incomingRead first) (incomingRead second)
  have outputPair := bridge.collisionOutput_at_event
  let post := configurationCollisionUpdate (certificate.trajectory event) first second normal
  have postFirst : post first = Kinetic.freeTransport (event : ℝ) outgoing.1 := by
    dsimp only [post]
    rw [configurationCollisionUpdate_apply_first _ _ _ _ different]
    exact (congrArg Prod.fst outputPair).symm
  have postSecond : post second = Kinetic.freeTransport (event : ℝ) outgoing.2 := by
    dsimp only [post]
    rw [configurationCollisionUpdate_apply_second]
    exact (congrArg Prod.snd outputPair).symm
  have postRead (particle : Fin K) : post particle = Kinetic.freeTransport (event : ℝ)
      (if particle = first then outgoing.1 else outgoing.2) := by
    rcases cover particle with rfl | rfl
    · simpa using postFirst
    · simpa [different.symm] using postSecond
  have rightLimit : Tendsto certificate.trajectory (𝓝[Ioi event] event) (𝓝 post) :=
    certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision
  have intervalRead {last query : ℝ≥0}
      (interval : CollisionFreeInterval epsilon certificate.trajectory event last)
      (queryIn : query ∈ Ioc event last) :
      certificate.trajectory query = fun particle => Kinetic.freeTransport (query : ℝ)
        (if particle = first then outgoing.1 else outgoing.2) := by
    rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing interval rightLimit queryIn]
    funext particle
    rw [postRead particle, ← Kinetic.freeTransport_add, sub_add_cancel]
  have noSecond : ∀ query : ℝ≥0, query ∈ Ioc event horizon →
      ¬ CollisionAt epsilon certificate.trajectory query := by
    intro query queryIn secondCollision
    let later := regular.collisionTimeFinset.filter (fun time => event < time)
    have member : query ∈ later := Finset.mem_filter.mpr
      ⟨regular.mem_collisionTimeFinset.mpr ⟨secondCollision, queryIn.2⟩, queryIn.1⟩
    have nonempty : later.Nonempty := ⟨query, member⟩
    let next := later.min' nonempty
    have nextMember := Finset.mem_filter.mp (Finset.min'_mem later nonempty)
    have nextEvent := regular.mem_collisionTimeFinset.mp nextMember.1
    have interval : CollisionFreeInterval epsilon certificate.trajectory event next := by
      refine ⟨nextMember.2, Set.disjoint_left.mpr ?_⟩
      intro time timeIn atTime
      have retained : time ∈ later := Finset.mem_filter.mpr
        ⟨regular.mem_collisionTimeFinset.mpr ⟨atTime, timeIn.2.le.trans nextEvent.2⟩, timeIn.1⟩
      exact (not_le_of_gt timeIn.2) (Finset.min'_le later time retained)
    have read := intervalRead interval (show next ∈ Ioc event next from ⟨nextMember.2, le_rfl⟩)
    obtain ⟨left, right, otherNormal, atNext⟩ := nextEvent.1
    have pairContact : ParticlePairPrecollisionalAt epsilon certificate.trajectory next
        (distinctParticlePair left right atNext.precollisional.1) :=
      ⟨left, right, otherNormal, rfl, atNext.precollisional⟩
    have contact := sole_pair_precollision first second cover _ pairContact
    rw [read] at contact
    simp only [ite_eq_right different.symm] at contact
    exact singleC_serialOutput_noLaterPrecollision certificate.diameter_positive phases incoming radius
      (by exact_mod_cast nextMember.2.le) contact
  refine ⟨noSecond, ?_⟩
  intro query queryIn
  apply intervalRead (last := horizon) ?_ queryIn
  refine ⟨interior, Set.disjoint_left.mpr ?_⟩
  intro time timeIn atTime
  exact noSecond time ⟨timeIn.1, timeIn.2.le⟩ atTime

private def originalLabeled {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := { toEmbedding := ⟨fun line => (M.particleLabel line).1, fun _ _ same =>
    M.lineLabelEquiv.injective (Subtype.ext (Subtype.ext same))⟩ }

private theorem only_atom {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom other : M.data.incidence.Atom) : other = atom := by
  have card : Fintype.card M.data.incidence.Atom = 1 := by simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp card
  exact (unique other).trans (unique atom).symm

private theorem connected_atomOnLine {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (connected : ∀ first second : M.data.incidence.Line,
      M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf first).1 =
        M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf second).1)
    (line : M.data.incidence.Line) : M.data.incidence.AtomOnLine atom.1 line := by
  let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge pair.first)
  have firstOn : M.data.incidence.AtomOnLine atom.1 first :=
    ⟨pair.first, ((M.data.incidence.mem_bottomPortsAt atom.1 pair.first).mp pair.first_mem).1, rfl⟩
  have components : definition57ExactComponentOfLine (originalLabeled M) first =
      definition57ExactComponentOfLine (originalLabeled M) line := connected first line
  rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    (M := originalLabeled M) ⟨M.lowestLayer_eq, M.highestLayer_eq⟩ first line).mp components with same | path
  · exact same ▸ firstOn
  · obtain ⟨_, other, _, _, _, onLine, _⟩ := path
    rw [only_atom M one atom.1 other] at onLine
    exact onLine

/-- A connected original one-C cluster retains exactly its two particle
lines; the component hypothesis concerns the original incidence carrier. -/
theorem actualSingleC_connected_lineCount {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) (one : M.data.incidence.atomCount = 1)
    (atom : M.data.incidence.CAtom)
    (connected : ∀ first second : M.data.incidence.Line,
      M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf first).1 =
        M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf second).1) :
    M.data.incidence.lineCount = 2 := by
  have all : M.data.incidence.linesAtAtom atom.1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro line
    exact (M.data.incidence.mem_linesAtAtom atom.1 line).mpr
      (connected_atomOnLine M one atom connected line)
  have count := M.data.incidence.card_linesAtAtom M.wellFormed.linePathWellFormed
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts atom.1
  rw [all, Finset.card_univ] at count
  simpa only [Identity.card] using count

private theorem two_line_cover {M : RawIncidence} (two : M.lineCount = 2)
    (first second : M.Line) (different : first ≠ second) (line : M.Line) :
    line = first ∨ line = second := by
  have boundsFirst := first.val.isLt
  have boundsSecond := second.val.isLt
  have boundsLine := line.val.isLt
  have differentVal : first.val.val ≠ second.val.val := by
    intro same
    exact different (congrArg Identity.mk (Fin.ext same))
  have either : line.val.val = first.val.val ∨ line.val.val = second.val.val := by omega
  exact either.elim (fun same => Or.inl (congrArg Identity.mk (Fin.ext same)))
    (fun same => Or.inr (congrArg Identity.mk (Fin.ext same)))

/-- On one original full-input conull set, strict contact of the sole
original C pair produces its actual closed subset path and complete
collision classification. The pair follows its supplied genuine branch
ordering, and the event value is incoming. This is the dynamical producer
consumed by the single-C BODY bridge, before native-coordinate Fubini. -/
theorem ae_actualSingleC_partialTrajectory_read
    {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (one : M.data.incidence.atomCount = 1) (atom : M.data.incidence.CAtom)
    (branches : M.data.incidence.Definition73AtomBranchPresentation atom.1)
    (connected : ∀ first second : M.data.incidence.Line,
      M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf first).1 =
        M.data.incidence.moleculeComponentOfEdge (M.wellFormed.lineEndWellFormed.bottomEndOf second).1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (cap : 2 ≤ Lambda) (tau : PositiveLayerWidth) :
    let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomFirst)
    let second := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomSecond)
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ event : ℝ≥0, event ∈ Ioo 0 tau.1 →
        (event : ℝ) ∈ definition73IncomingTimes
          ((initial (M.particleLabel first)).1 - (initial (M.particleLabel second)).1)
          ((initial (M.particleLabel first)).2 - (initial (M.particleLabel second)).2) →
        ‖(initial (M.particleLabel first)).1 - (initial (M.particleLabel second)).1 +
          (event : ℝ) • ((initial (M.particleLabel first)).2 - (initial (M.particleLabel second)).2)‖ = epsilon →
        (∀ query : ℝ≥0, query ≤ tau.1 →
          (CollisionAt epsilon (moleculePartialTrajectory hd positive Lambda Gamma M initial) query ↔
            query = event)) ∧
        ∀ query : ℝ≥0, query ≤ tau.1 → ∀ line : M.data.incidence.Line,
          moleculePartialTrajectory hd positive Lambda Gamma M initial query (Identity.equivFin line) =
            if query ≤ event then Kinetic.freeTransport (query : ℝ) (initial (M.particleLabel line))
            else Kinetic.freeTransport (query : ℝ)
              (if line = first then
                (definition73SerialOutput .C epsilon ((event : ℝ),
                  (initial (M.particleLabel first), initial (M.particleLabel second)))).1
              else (definition73SerialOutput .C epsilon ((event : ℝ),
                  (initial (M.particleLabel first), initial (M.particleLabel second)))).2) := by
  dsimp only
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomFirst)
  let second := M.data.incidence.lineOfEdge (M.data.incidence.portEdge branches.bottomSecond)
  let ports : M.data.incidence.BottomPortPair atom.1 :=
    ⟨branches.bottomFirst, branches.bottomSecond, branches.bottomFirst_ne_second,
      branches.bottomPortsAt_eq_pair⟩
  have distinctLines : first ≠ second := ports.lineOfPortEdge_ne M.wellFormed.linePathWellFormed
  let firstParticle := M.lineToSubsetIndexEquiv (Identity.equivFin first)
  let secondParticle := M.lineToSubsetIndexEquiv (Identity.equivFin second)
  have different : firstParticle ≠ secondParticle := fun same =>
    distinctLines (Identity.equivFin.injective (M.lineToSubsetIndexEquiv.injective same))
  have two := actualSingleC_connected_lineCount M one atom connected
  have cover : ∀ particle, particle = firstParticle ∨ particle = secondParticle := by
    intro particle
    let line : M.data.incidence.Line := Identity.equivFin.symm (M.lineToSubsetIndexEquiv.symm particle)
    rcases two_line_cover two first second distinctLines line with same | same
    · apply Or.inl
      have read := congrArg (fun line => M.lineToSubsetIndexEquiv (Identity.equivFin line)) same
      simpa only [line, Equiv.apply_symm_apply] using read
    · apply Or.inr
      have read := congrArg (fun line => M.lineToSubsetIndexEquiv (Identity.equivFin line)) same
      simpa only [line, Equiv.apply_symm_apply] using read
  filter_upwards [ae_allSubset_certificates (N := N) hd positive Lambda Gamma] with initial certificates
  obtain ⟨certificate, selected, regular⟩ := certificates M.particleSet
  let input := definition51SubsetConfigurationEquiv d M.particleSet
    (definition51RestrictConfiguration M.particleSet initial)
  have read (query : ℝ≥0) (line : M.data.incidence.Line) :
      moleculePartialTrajectory hd positive Lambda Gamma M initial query (Identity.equivFin line) =
        certificate.trajectory query (M.lineToSubsetIndexEquiv (Identity.equivFin line)) := by
    change subsetRawTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet initial) query
      (M.lineToSubsetIndexEquiv (Identity.equivFin line)) = _
    rw [selected]
  have inputRead (line : M.data.incidence.Line) :
      input (M.lineToSubsetIndexEquiv (Identity.equivFin line)) = initial (M.particleLabel line) := by
    change definition51SubsetConfigurationEquiv d M.particleSet
      (definition51RestrictConfiguration M.particleSet initial)
      (M.lineToSubsetIndexEquiv (Identity.equivFin line)) = _
    rw [← certificate.initial]
    exact (read 0 line).symm.trans
      (moleculePartialTrajectory_zero_line hd positive Lambda Gamma M initial line)
  intro event window incoming radius
  have rawIncoming : (event : ℝ) ∈ definition73IncomingTimes
      ((input firstParticle).1 - (input secondParticle).1)
      ((input firstParticle).2 - (input secondParticle).2) := by
    simpa only [firstParticle, secondParticle, inputRead] using incoming
  have rawRadius : ‖(input firstParticle).1 - (input secondParticle).1 +
      (event : ℝ) • ((input firstParticle).2 - (input secondParticle).2)‖ = epsilon := by
    simpa only [firstParticle, secondParticle, inputRead] using radius
  obtain ⟨beforeEvent, normal, actual⟩ := first_actual_collision certificate cap
    firstParticle secondParticle different cover window.2 (regular tau.1) rawIncoming rawRadius
  obtain ⟨noSecond, tail⟩ := actual_collision_tail certificate firstParticle secondParticle different
    cover window.2 (regular tau.1) beforeEvent actual rawIncoming rawRadius
  have paths : TrajectoryConjugate (moleculePartialTrajectory hd positive Lambda Gamma M initial)
      certificate.trajectory M.lineToSubsetIndexEquiv := by
    intro query particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin : M.data.incidence.Line ≃
      Fin M.data.incidence.lineCount).surjective particle
    exact read query line
  have noPrior := certificate.noCollision_before_of_prefixEquivalent_historyFreeContinuation beforeEvent
  refine ⟨?_, ?_⟩
  · intro query bounded
    rw [paths.collisionAt_iff epsilon query]
    constructor
    · intro collision
      rcases lt_trichotomy query event with before | same | after
      · exact (noPrior query ⟨zero_le, before⟩ collision).elim
      · exact same
      · exact (noSecond query ⟨after, bounded⟩ collision).elim
    · rintro rfl
      exact ⟨firstParticle, secondParticle, normal, actual⟩
  · intro query bounded line
    rw [read query line]
    by_cases before : query ≤ event
    · rw [ite_eq_left before, trajectoryPrefixEquivalent_iff.mp beforeEvent query before]
      rw [freeContinuation_zero_read]
      change Kinetic.freeTransport (query : ℝ)
        (input (M.lineToSubsetIndexEquiv (Identity.equivFin line))) = _
      rw [inputRead line]
    · have after : event < query := lt_of_not_ge before
      rw [ite_eq_right before, tail query ⟨after, bounded⟩]
      have selectedFirst : M.lineToSubsetIndexEquiv (Identity.equivFin line) = firstParticle ↔ line = first :=
        ⟨fun same => Identity.equivFin.injective (M.lineToSubsetIndexEquiv.injective same),
          fun same => congrArg (fun line => M.lineToSubsetIndexEquiv (Identity.equivFin line)) same⟩
      have rawInputRead := inputRead
      dsimp only [input] at rawInputRead
      simp only [firstParticle, secondParticle, rawInputRead, selectedFirst]
      rfl

end
end Boltzmann.HardSphere.Section14ActualSingleCContact
