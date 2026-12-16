module

public import Boltzmann.Molecule.Definition73AssembledAssociatedReduction
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader
public import Boltzmann.Molecule.Definition715LocalContactIdentity

/-!
# The actual collision gate evaluated on strictly completed atoms

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
Definition 3.22, Remark 3.24 and Proposition 7.5, printed pages 27--30,
32--33 and 64--67. The actual inverse-clock C-only assembly collides at
an unordered pair exactly when that pair is pre-collisional and the
EXISTING molecule gate holds for its actual strictly completed atom set.
The actual constructed reduction supplies that finite set and its proved
descendant readiness; no alternative governing predicate is introduced.

For the reverse implication, readiness puts both original bottom edges
in their literal incidence cells at the query. Their actual affine readers
then imply contact of the original incoming phases. The query is no later
than the regular atom time, so its incoming sign is strictly negative.
Uniqueness of incoming contact forces equality with that atom time.

The query ranges over the entire nonnegative axis, not a truncated carrier.
Original labels, all end statuses, the simultaneous inverse clock change,
the whole real domain D and explicit time injectivity are retained.
No statement identifies completedBefore with the unresolved history oracle,
constructs prescribed dynamics, removes grazing or time ties, changes the
printed input weight, or proves the physical indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal InnerProductSpace

noncomputable section

private theorem atomOnLine_owner_cases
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

private theorem pair_eq_presentation_of_intersects
    {data : MoleculeData} (hpath : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence) {atom : data.incidence.Atom}
    (presentation : data.incidence.Definition73AtomBranchPresentation atom)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (intersects : NormalizedParticlePairIntersectsAtAtom data labels pair atom) :
    pair.1 = Sym2.mk
      (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)))
      (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))) := by
  obtain ⟨firstLine, secondLine, equal, firstIncident, secondIncident⟩ := intersects
  rcases atomOnLine_owner_cases hpath presentation firstIncident with first | first <;>
    rcases atomOnLine_owner_cases hpath presentation secondIncident with second | second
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

namespace MoleculeData.WellFormed

variable {data : MoleculeData} {d : ℕ}

/-- On the actual inverse-clock C-only assembly, collision is equivalent
to pre-collision and the literal gate evaluated on actual strict-past atoms.
This is not a claim about the separate oracle's selected reduction view. -/
theorem particlePairCollisionAt_definition73AssembledTrajectory_iff_completedBeforeGate
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hC : data.incidence.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2)
    (query : ℝ≥0) (pair : DistinctParticlePair data.incidence.lineCount) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let gamma := hWF.linePathWellFormed.definition73AssembledTrajectory
      labels shifted.1 shifted.2
    let reduction := hWF.definition73AssembledAssociatedReduction
      hd hlowest labels presentations tau hepsilon state hC hregular hD hinjective
    ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon gamma query pair ∧
        MoleculePrescribedGate data labels (reduction.completedBefore query) pair := by
  let hpath := hWF.linePathWellFormed
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let gamma := hpath.definition73AssembledTrajectory labels shifted.1 shifted.2
  let reduction := hWF.definition73AssembledAssociatedReduction
    hd hlowest labels presentations tau hepsilon state hC hregular hD hinjective
  have eventTime (atom : data.incidence.Atom) :
      (reduction.events.eventTime atom : ℝ) = shifted.2 atom := rfl
  have completed_iff (atom : data.incidence.Atom) :
      atom ∈ reduction.completedBefore query ↔ shifted.2 atom < (query : ℝ) := by
    simp only [AssociatedTopologicalReduction.completedBefore,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← eventTime atom]
    rfl
  have hshifted_regular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have horder : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child parentRelation
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child parentRelation) origin
  have hinj : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  have actualCollision (atom : data.incidence.Atom) (equal : shifted.2 atom = (query : ℝ)) :
      CollisionAtPair epsilon gamma query
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge (presentations atom).bottomFirst)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge (presentations atom).bottomSecond)))
        (definition73ContactNormal epsilon
          (shifted.2 atom, (presentations atom).incomingPhasePair shifted.1)) := by
    have hzero : 0 ≤ shifted.2 atom := equal.symm ▸ query.2
    have result := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
      labels hepsilon shifted hinj horder (presentations atom) (hC atom)
      (hshifted_regular atom) hzero
    have timeEqual : (⟨shifted.2 atom, hzero⟩ : ℝ≥0) = query := Subtype.ext equal
    simpa only [timeEqual] using result
  constructor
  · intro collision
    refine ⟨collision.precollisional, ?_⟩
    obtain ⟨first, second, normal, pairEqual, collision⟩ := collision
    obtain ⟨atom, timeEqual⟩ :=
      hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_subset
        labels shifted.1 shifted.2 ⟨first, collision.discontinuities.first⟩
    have canonical := actualCollision atom timeEqual
    have pairCanonical : pair.1 = Sym2.mk
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge (presentations atom).bottomFirst)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge (presentations atom).bottomSecond))) :=
      pairEqual.trans (Sym2.eq_iff.mpr (collision.eq_or_swap canonical))
    have eventEqual : reduction.events.eventTime atom = query :=
      Subtype.ext ((eventTime atom).trans timeEqual)
    refine ⟨atom, ?_, ?_⟩
    · simpa only [eventEqual] using
        reduction.isEnabledNextCollisionAtom_completedBefore (⟨atom, hC atom⟩)
    · refine ⟨_, _, pairCanonical, ?_, ?_⟩
      · exact ⟨(presentations atom).bottomFirst,
          ((data.incidence.mem_bottomPortsAt atom _).mp (presentations atom).bottomFirst_mem).1,
          rfl⟩
      · exact ⟨(presentations atom).bottomSecond,
          ((data.incidence.mem_bottomPortsAt atom _).mp (presentations atom).bottomSecond_mem).1,
          rfl⟩
  · rintro ⟨precollisional, atom, ready, intersects⟩
    let presentation := presentations atom
    have notBefore : ¬ shifted.2 atom < (query : ℝ) :=
      fun before ↦ ready.2.1 ((completed_iff atom).mpr before)
    have query_le : (query : ℝ) ≤ shifted.2 atom := le_of_not_gt notBefore
    have bottomCell {edge : data.incidence.Edge}
        (bottom : data.incidence.EdgeAtAtomOnSide atom .bottom edge) :
        query ∈ definition73EdgeTimeCell shifted.2 edge := by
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
        simpa only [equal] using query_le
    have pairCanonical := pair_eq_presentation_of_intersects hpath labels presentation pair intersects
    have distinct := hpath.definition73AssembledTrajectory_presentation_labels_ne labels presentation
    have displayedPair : pair = distinctParticlePair
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)))
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)))
        distinct := Subtype.ext pairCanonical
    rw [displayedPair] at precollisional
    obtain ⟨normal, pre⟩ :=
      (particlePairPrecollisionalAt_distinctParticlePair_iff distinct).mp precollisional
    let incoming := presentation.incomingPhasePair shifted.1
    have firstRead : gamma query
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst))) =
        Kinetic.freeTransport (query : ℝ) incoming.1 :=
      hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell labels shifted.1 shifted.2
        horder _ query (bottomCell
          (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem))
    have secondRead : gamma query
        (labels (data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond))) =
        Kinetic.freeTransport (query : ℝ) incoming.2 :=
      hpath.definition73AssembledTrajectory_of_mem_edgeTimeCell labels shifted.1 shifted.2
        horder _ query (bottomCell
          (RawIncidence.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem))
    have contact := pre.2.1
    have radius : ‖incoming.1.1 - incoming.2.1 +
        (query : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon := by
      have normContact := congrArg norm contact.1
      rw [norm_smul, Real.norm_of_nonneg hepsilon.le, contact.2, mul_one] at normContact
      change ‖(gamma query (labels (data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomFirst)))).1 -
        (gamma query (labels (data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomSecond)))).1‖ = epsilon at normContact
      rw [firstRead, secondRead] at normContact
      change ‖(incoming.1.1 + (query : ℝ) • incoming.1.2) -
        (incoming.2.1 + (query : ℝ) • incoming.2.2)‖ = epsilon at normContact
      convert normContact using 1
      congr 1
      module
    have incomingQuery : (query : ℝ) ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) := by
      have monotone :
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + (query : ℝ) • (incoming.1.2 - incoming.2.2)⟫_ℝ ≤
          ⟪incoming.1.2 - incoming.2.2,
            incoming.1.1 - incoming.2.1 + shifted.2 atom • (incoming.1.2 - incoming.2.2)⟫_ℝ := by
        simp only [inner_add_right, real_inner_smul_right]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right query_le real_inner_self_nonneg)
      exact monotone.trans_lt (hshifted_regular atom).1
    have timeEqual : shifted.2 atom = (query : ℝ) :=
      definition715_strictIncomingContact_time_unique incoming
        (hshifted_regular atom).1 (hshifted_regular atom).2.1 incomingQuery radius
    exact ⟨_, _, _, pairCanonical, actualCollision atom timeEqual⟩

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
