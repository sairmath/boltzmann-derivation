module

public import Boltzmann.Molecule.Section14GeneralTreeReaders
public import Boltzmann.Molecule.Section14RootBoundaryGeometry
public import Boltzmann.Molecule.Section14TreeParticleCount
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Boltzmann.Estimates.Section14OriginalTreeNormalization

/-!
# Section 14: the pinned-line identity on the actual root boundary

Locked arXiv:2408.07818v3, Section 14.1 ((14.1)--(14.7), the root boundary
with the root top fixed and every other end free) and Section 14.3 (the
`rho = 0` sub-leading trees).

For a connected single-root molecule `M` with `rho(M) = 0`, on its root
boundary `B` (any schedule and presentation family):

* `section14RootBoundary_prefixTree`: every scheduled atom joins two different
  line classes (the line/collision graph is connected and `|M|_p = |M| + 1`);
* `section14RootBoundary_prefixTransversal`: the root line alone is a
  transversal after all atoms;
* `lintegral_complementTop_eq_lmarginal`: the complementary top-line volume of
  the retained fixed-top kernel is the marginal over the lines with a free top;
* `section14RootBoundary_retained_angular`: the normalized retained integral of
  ANY measurable test of the complete top tuple and raw state is the native
  angular integral of the pinned-line realization with the root pinned, with
  its flux density, at EVERY root phase. The epsilon factor of `B` cancels the
  `n` surface radii exactly.

No physical trajectory, conditional law or estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixBase
open RegularJointBackwardAssembly RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-! ## The complementary top volume as a marginal -/

section Marginal

variable {N : RawIncidence} {d : ℕ} (path : N.LinePathWellFormed)

/-- The lines whose actual top end is not fixed. -/
def complementTopLines : Finset N.Line :=
  Finset.univ.filter (fun line => (path.lineEnds.topEndOf line).1 ∉ N.fixedEndEdges)

/-- Integrating the complementary top-line volume at a literal fixed tuple is
the marginal over the lines with a free top, at any base reading that tuple. -/
theorem lintegral_complementTop_eq_lmarginal (fixed : FixedTopPhase d N)
    (base : Definition73LinePhaseConfiguration d N)
    (readsFixed : ∀ (line : N.Line) (member : (path.lineEnds.topEndOf line).1 ∈ N.fixedEndEdges),
      base line = fixed ⟨path.lineEnds.topEndOf line, member⟩)
    (Φ : Definition73LinePhaseConfiguration d N → ℝ≥0∞) :
    ∫⁻ other, Φ ((topSplit path).symm (fixed, other)) ∂(volume : Measure (ComplementTopPhase d path)) =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) (complementTopLines path) Φ base := by
  let S := complementTopLines path
  let σ : ↥S ≃ ComplementTopLine path :=
    Equiv.subtypeEquivRight (fun line => by
      simp only [S, complementTopLines, Finset.mem_filter, Finset.mem_univ, true_and])
  let e := MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) σ
  have preserving : MeasurePreserving e (Measure.pi fun _ : ↥S => (volume : Measure (PhasePoint d)))
      (volume : Measure (ComplementTopPhase d path)) :=
    volume_measurePreserving_piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d) σ
  have pointwise (y : ∀ _ : ↥S, PhasePoint d) :
      (topSplit path).symm (fixed, e y) = Function.updateFinset base S y := by
    have readers := (topSplit path).apply_symm_apply (fixed, e y)
    rw [topSplit_apply] at readers
    funext line
    simp only [Function.updateFinset_def]
    by_cases member : line ∈ S
    · rw [dite_eq_left member]
      have free : (path.lineEnds.topEndOf line).1 ∉ N.fixedEndEdges := (Finset.mem_filter.mp member).2
      have atLine := congrFun (congrArg Prod.snd readers) ⟨line, free⟩
      exact atLine.trans (MeasurableEquiv.piCongrLeft_apply_apply σ
        (β := fun _ : ComplementTopLine path => PhasePoint d) y ⟨line, member⟩)
    · rw [dite_eq_right member]
      have fixedTop : (path.lineEnds.topEndOf line).1 ∈ N.fixedEndEdges := by
        by_contra notFixed
        exact member (Finset.mem_filter.mpr ⟨Finset.mem_univ _, notFixed⟩)
      have atEdge := congrFun (congrArg Prod.fst readers) ⟨path.lineEnds.topEndOf line, fixedTop⟩
      change (topSplit path).symm (fixed, e y) (N.lineOfEdge (path.lineEnds.topEndOf line).1) =
        fixed ⟨path.lineEnds.topEndOf line, fixedTop⟩ at atEdge
      rw [path.lineEnds.lineOfEdge_topEndOf] at atEdge
      exact atEdge.trans (readsFixed line fixedTop).symm
  unfold lmarginal
  calc
    _ = ∫⁻ y, Φ ((topSplit path).symm (fixed, e y)) ∂Measure.pi fun _ : ↥S => (volume : Measure (PhasePoint d)) :=
      (preserving.lintegral_comp_emb e.measurableEmbedding _).symm
    _ = _ := lintegral_congr (fun y => by rw [pointwise])

end Marginal

/-! ## The root boundary -/

section RootBoundary

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The original root line, read as a line of the root boundary. -/
abbrev boundaryRootLine : (B).data.incidence.Line := M.section14RootLine uniqueRoot

local notation "root" => boundaryRootLine M uniqueRoot connected hasAtom

/-- Exactly the root line has a fixed top end on the root boundary. -/
theorem section14RootBoundary_fixedTopLines :
    Finset.univ.filter (fun line => ((B).wellFormed.linePathWellFormed.lineEnds.topEndOf line).1 ∈
      (B).data.incidence.fixedEndEdges) = {root} := by
  ext line
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  rw [(B).data.incidence.mem_fixedEndEdges, M.section14RootBoundary_fixed_iff uniqueRoot connected hasAtom]
  have readers := (M.section14RootBoundary_end_readers uniqueRoot connected hasAtom line).2
  change ((B).wellFormed.lineEndWellFormed.topEndOf line).1 = _ ↔ _
  rw [readers]
  constructor
  · intro same
    have lines := congrArg M.data.incidence.lineOfEdge same
    rwa [M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf,
      M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf] at lines
  · rintro rfl
    rfl

/-- The lines with a free top are all lines but the root. -/
theorem section14RootBoundary_complementTopLines :
    complementTopLines (B).wellFormed.linePathWellFormed = Finset.univ \ {root} := by
  rw [← section14RootBoundary_fixedTopLines M uniqueRoot connected hasAtom, complementTopLines,
    Finset.filter_not]

/-- After all scheduled atoms every line is joined to the root line. -/
theorem section14RootBoundary_prefixRep_joined (line : (B).data.incidence.Line) :
    prefixRep schedule presentations (B).data.incidence.atomCount line =
      prefixRep schedule presentations (B).data.incidence.atomCount root := by
  have connectedB := M.section14RootBoundary_connected uniqueRoot connected hasAtom line
  have same : (B).data.incidence.moleculeComponentOfLine (B).wellFormed.linePathWellFormed.lineEnds line =
      (B).data.incidence.moleculeComponentOfLine (B).wellFormed.linePathWellFormed.lineEnds root :=
    connectedB.symm
  exact prefixRep_atomCount_eq_of_sameComponent schedule presentations (B).wellFormed.atomsHaveTwoBottomPorts
    (((B).data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      (B).wellFormed.linePathWellFormed (B).wellFormed.atomsHaveTwoTopPorts
      (B).wellFormed.atomsHaveTwoBottomPorts line root).mpr same)

include rhoZero in
/-- **The tree property of the root boundary schedule.** -/
theorem section14RootBoundary_prefixTree : PrefixTree schedule presentations := by
  have count : (B).data.incidence.lineCount = (B).data.incidence.atomCount + 1 :=
    section14_tree_particle_count M (M.section14RootLine uniqueRoot) connected rhoZero
  exact prefixTree_of_card schedule presentations root
    (section14RootBoundary_prefixRep_joined M uniqueRoot connected hasAtom schedule presentations) count

/-- The root line alone meets every line class after all scheduled atoms. -/
theorem section14RootBoundary_prefixTransversal :
    PrefixTransversal schedule presentations (B).data.incidence.atomCount {root} := by
  intro line
  refine ⟨root, ⟨Finset.mem_singleton_self _,
    (section14RootBoundary_prefixRep_joined M uniqueRoot connected hasAtom schedule presentations line).symm⟩, ?_⟩
  rintro pin ⟨member, _⟩
  exact Finset.mem_singleton.mp member

include rhoZero in
/-- **The retained root-boundary integral in the native angular variables.**
For EVERY root phase `z` and measurable test `Φ` of the complete top tuple and
raw state, the normalized retained integral (complementary top volume
against the actual backward kernel) is the angular integral of the pinned-line
realization with the root pinned at `z`, with its flux density. -/
theorem section14RootBoundary_retained_angular (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (z : PhasePoint d)
    {Φ : Definition73LinePhaseConfiguration d (B).data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞} (hΦ : Measurable Φ) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      ∫⁻ other, ∫⁻ state, Φ ((topSplit (B).wellFormed.linePathWellFormed).symm ((fun _ => z), other), state)
        ∂backwardRegularStateKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
          ((topSplit (B).wellFormed.linePathWellFormed).symm ((fun _ => z), other))
        ∂(volume : Measure (ComplementTopPhase d (B).wellFormed.linePathWellFormed)) =
      ∫⁻ parameters,
        (generalTreeRealize schedule (B).wellFormed.linePathWellFormed presentations epsilon
            (B).data.incidence.atomCount le_rfl {root} (fun _ => z) parameters).2 *
          Φ ((generalTreeRealize schedule (B).wellFormed.linePathWellFormed presentations epsilon
              (B).data.incidence.atomCount le_rfl {root} (fun _ => z) parameters).1.1,
            terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations
              (generalTreeRealize schedule (B).wellFormed.linePathWellFormed presentations epsilon
                (B).data.incidence.atomCount le_rfl {root} (fun _ => z) parameters).1.2)
        ∂Measure.pi (fun _ : Fin (B).data.incidence.atomCount => angularVolume) := by
  let path := (B).wellFormed.linePathWellFormed
  let terminal := terminalStateMeasurableEquiv (d := d) schedule path presentations
  let F : Definition73LinePhaseConfiguration d (B).data.incidence ×
      Definition73GrowingHistoryPrefix d (B).data.incidence (B).data.incidence.atomCount → ℝ≥0∞ :=
    fun pair => Φ (pair.1, terminal pair.2)
  have hF : Measurable F := hΦ.comp (measurable_fst.prodMk (terminal.measurable.comp measurable_snd))
  let Ψ := fun Y : Definition73LinePhaseConfiguration d (B).data.incidence => ∫⁻ history, F (Y, history)
    ∂backwardPrefixKernel schedule path presentations epsilon (B).data.incidence.atomCount le_rfl Y
  have inner (Y : Definition73LinePhaseConfiguration d (B).data.incidence) :
      (∫⁻ state, Φ (Y, state) ∂backwardRegularStateKernel schedule path presentations epsilon Y) = Ψ Y := by
    rw [backwardRegularStateKernel_apply]
    exact lintegral_map_equiv _ terminal
  have marginal := lintegral_complementTop_eq_lmarginal path (fun _ => z) (fun _ => z)
    (fun _ _ => rfl) Ψ
  rw [section14RootBoundary_complementTopLines M uniqueRoot connected hasAtom] at marginal
  have identity := generalTree_pinned_identity schedule path presentations hd he
    (section14RootBoundary_prefixTree M uniqueRoot connected hasAtom rhoZero schedule presentations)
    (B).data.incidence.atomCount le_rfl {root}
    (section14RootBoundary_prefixTransversal M uniqueRoot connected hasAtom schedule presentations)
    (fun _ => z) hF
  have cancel := M.section14OriginalTree_ofReal_epsilonFactor_cancel uniqueRoot connected hasAtom rhoZero d he
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
        generalTreeHalf schedule path presentations epsilon (B).data.incidence.atomCount le_rfl
          {root} (fun _ => z) F := by
      congr 1
      refine (lintegral_congr (fun other => inner _)).trans ?_
      exact marginal
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
        generalTreeAngular schedule path presentations epsilon (B).data.incidence.atomCount le_rfl
          {root} (fun _ => z) F := by rw [identity]
    _ = _ := by
      unfold generalTreeAngular
      rw [← mul_assoc]
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ M.data.incidence.atomCount * _ = _
      rw [cancel, one_mul]

end RootBoundary

end

end Boltzmann.Molecule.Section14GeneralTree
