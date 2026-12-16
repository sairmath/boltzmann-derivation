module

public import Boltzmann.Molecule.PrescribedLayerBand
public import Boltzmann.Molecule.CMoleculeReduction
public import Boltzmann.Molecule.OSurgery
public import Boltzmann.Molecule.Submolecule

/-!
# Molecule-prescribed governing dynamics

This file formalizes the source-facing gate and temporal specification of
paper Definition 3.17.  For a C-molecule `M`, the governing property is true
for a pair of particle lines exactly when the unique C-molecule reduction
`M'` of the known history is an atom-submolecule of `M`, the pair meets at a
collision atom `n` not yet in `M'`, and every proper descendant of `n`
already belongs to `M'`.

There are two deliberately visible construction boundaries.

* Remark 3.9 asserts existence and uniqueness of the C-molecule reduction.
  `CMoleculePrefixReductionRelation` records an unresolved history-local
  reduction interface and `UniqueCMoleculePrefixReductionOracle` selects its
  claimed unique result.  The oracle has no semantic soundness theorem yet:
  it can be instantiated arbitrarily.  Consequently, the Boolean governing
  property below is an exact implementation of the printed gate only
  relative to that explicit unresolved dependency, not a completed
  construction of Definition 3.17 from trajectories.
* A paper sub-molecule `M' \subseteq M` is, by Definition 8.1(3), determined
  by its finite subset of ambient atoms, with every crossing bond changed to
  a free end.  The atom subset is therefore the object consumed by the gate.
  Constructing the corresponding `MoleculeData` and proving its reduction is
  the responsibility of the supplied reduction relation, not an extra field
  silently inserted into the gate.

The author corrected Footnote 6: at positive time the highest physical
layer n satisfies (n-1) * tau < terminal <= n * tau. Earlier layers keep
their usual closed windows, and the final layer is [(n-1)*tau,terminal].
A positive grid time k*tau has exactly k layers. Zero time remains a
separate repository convention, not a newly asserted author clarification.

Finally, the last paragraph of Definition 3.17 is represented by the typed
relation `AllODeletion`: a general molecule delegates its prescription to a
C-molecule obtained by a finite sequence of certified Definition 3.10
O-deletions.  This is relational because existence and uniqueness of a
canonical all-O-deleted `MoleculeData` have not been proved.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-! ## Footnote 6: the shifted terminal layer -/

/-- The closed history window `[0,t]` used by Definition 3.17. -/
def prescribedReductionTimeWindow (terminal : ℝ≥0) : Set ℝ≥0 :=
  Set.Icc 0 terminal

/-- The unique admissible physical prefix index, with a separate zero-time case. -/
abbrev PrescribedPrefixLayerIndex (tau terminal : ℝ≥0) :=
  {layerCount : ℕ // InPrescribedLayerBand layerCount tau terminal}

/-- The author-corrected terminal band for the displayed highest physical layer. -/
def InPrescribedTerminalBand (data : MoleculeData) (tau terminal : ℝ≥0) :
    Prop :=
  InPrescribedLayerBand data.layers.bounds.ellHi tau terminal

/-- The separate zero-time alternative. `LayerBounds` cannot represent
zero physical layers. This full-trajectory certificate retains the closed
collision and maximal-piece fields of the existing zero-time convention;
positive first-layer histories use the positive reduction below. -/
structure ZeroLayerPrescribedTopologicalReduction {d N : ℕ}
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau terminal : ℝ≥0) where
  dimension_at_least_two : 2 ≤ d
  epsilon_pos : 0 < epsilon
  tau_pos : 0 < tau
  terminal_in_band : InPrescribedLayerBand 0 tau terminal
  trajectoryAdmissible :
    AdmissibleTrajectoryOn epsilon gamma
      (prescribedReductionTimeWindow terminal)
  noCollision : IsEmpty (CollisionOccurrenceOn epsilon gamma terminal)
  linePieceEquiv : Fin N ≃ MaximalTrajectoryLinearPiece gamma terminal
  linePiece_particle : ∀ particle : Fin N,
    (linePieceEquiv particle).1.particle = particle

namespace ZeroLayerPrescribedTopologicalReduction

/-- A zero-layer certificate is confined to the zero-time branch. -/
theorem terminal_eq_zero {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : ZeroLayerPrescribedTopologicalReduction epsilon gamma tau terminal) :
    terminal = 0 := InPrescribedLayerBand.zero_iff.mp reduction.terminal_in_band

/-- A zero-layer prefix has no collision occurrence in its closed history
window. -/
theorem not_collisionOccurrence {d N : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction :
      ZeroLayerPrescribedTopologicalReduction epsilon gamma tau terminal)
    (event : CollisionOccurrenceOn epsilon gamma terminal) : False :=
  reduction.noCollision.false event

end ZeroLayerPrescribedTopologicalReduction

/-- The layer window in Footnote 6.

Every non-final layer uses Definition 3.8(4)'s usual interval.  The final
layer ends at the actual history time rather than at `ellHi * tau`. -/
def prescribedLayerTimeWindow (data : MoleculeData) (tau terminal : ℝ≥0)
    (layer : AtomLayer data.layers.bounds) : Set ℝ≥0 :=
  if layer.1 < data.layers.bounds.ellHi then
    layerTimeWindow tau layer
  else
    Set.Icc
      ((((data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau))
      terminal

/-- The printed window for a strictly earlier layer is unchanged. -/
theorem prescribedLayerTimeWindow_of_lt (data : MoleculeData)
    (tau terminal : ℝ≥0) (layer : AtomLayer data.layers.bounds)
    (h : layer.1 < data.layers.bounds.ellHi) :
    prescribedLayerTimeWindow data tau terminal layer =
      layerTimeWindow tau layer := by
  simp [prescribedLayerTimeWindow, h]

/-- The printed final-layer window has lower endpoint
`(ellHi - 1) * tau` and upper endpoint `terminal`. -/
theorem prescribedLayerTimeWindow_top (data : MoleculeData)
    (tau terminal : ℝ≥0) :
    prescribedLayerTimeWindow data tau terminal data.layers.bounds.top =
      Set.Icc
        ((((data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau))
        terminal := by
  simp [prescribedLayerTimeWindow, LayerBounds.top]

/-- Atom-event correspondence on the variable closed horizon `[0,t]`.

This is the arbitrary-terminal analogue of `AtomEventCorrespondence`.  The
C-atom map is bijective, while the O-atom map is only injective, exactly as
in Definition 3.8 and Remark 3.9. -/
structure PrescribedAtomEventCorrespondence {d N : ℕ}
    (data : MoleculeData) (epsilon : ℝ) (gamma : RawTrajectory d N)
    (terminal : ℝ≥0) where
  eventTime : data.incidence.Atom → ℝ≥0
  collisionEquiv : data.incidence.CollisionAtom ≃
    CollisionOccurrenceOn epsilon gamma terminal
  overlapEmbedding : data.incidence.OverlapAtom ↪
    OverlapOccurrenceOn epsilon gamma terminal
  collision_time : ∀ atom : data.incidence.CollisionAtom,
    eventTime atom.1 = (collisionEquiv atom).time
  overlap_time : ∀ atom : data.incidence.OverlapAtom,
    eventTime atom.1 = (overlapEmbedding atom).time

/-- Definition 3.8 with precisely Footnote 6's variable terminal horizon and
last-layer interval.

All non-temporal clauses are the same as `TopologicalReduction`: exact
maximal-segment/maximal-piece equivalence, bijective C-events, injective
O-events, side-sensitive incidence, strict parent-time order, and preservation
of particle-line ownership. -/
structure PrescribedTopologicalReduction {d N : ℕ} (data : MoleculeData)
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau terminal : ℝ≥0) where
  dimension_at_least_two : 2 ≤ d
  firstLayer_eq_one : data.layers.bounds.ellLo = 1
  epsilon_pos : 0 < epsilon
  tau_pos : 0 < tau
  terminal_in_band : InPrescribedTerminalBand data tau terminal
  moleculeWellFormed : data.WellFormed
  trajectoryAdmissible :
    AdmissibleTrajectoryOn epsilon gamma
      (prescribedReductionTimeWindow terminal)
  segmentPieceEquiv : data.incidence.MaximalOvSegment ≃
    MaximalTrajectoryLinearPiece gamma terminal
  events : PrescribedAtomEventCorrespondence data epsilon gamma terminal
  collision_incidence :
    ∀ (atom : data.incidence.CollisionAtom)
      (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (segmentPieceEquiv segment).1.TouchesCollisionOnSide side
          (events.collisionEquiv atom)
  overlap_incidence :
    ∀ (atom : data.incidence.OverlapAtom)
      (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side →
        (segmentPieceEquiv segment).1.TouchesOverlapOnSide side
          (events.overlapEmbedding atom)
  parent_time_order :
    ∀ {parent child : data.incidence.Atom},
      data.incidence.Parent parent child →
        events.eventTime child < events.eventTime parent
  sameLine_sameParticle :
    ∀ first second : data.incidence.MaximalOvSegment,
      first.BelongToSameLine second →
        (segmentPieceEquiv first).1.particle =
          (segmentPieceEquiv second).1.particle
  layer_time : ∀ atom : data.incidence.Atom,
    events.eventTime atom ∈
      prescribedLayerTimeWindow data tau terminal
        (data.layers.atomLayer atom)

/-- The positive-layer C-molecule reduction candidate used by Footnote 6.

This is the shifted-terminal counterpart of
`CMoleculeReductionCandidate`.  The zero-layer candidate cannot be encoded by
the nonempty `LayerBounds` in `MoleculeData` and is represented separately by
`ZeroLayerPrescribedTopologicalReduction`. -/
structure PrescribedCMoleculeReductionCandidate {d N : ℕ} (epsilon : ℝ)
    (gamma : RawTrajectory d N) (tau terminal : ℝ≥0) where
  data : MoleculeData
  isCMolecule : data.IsCMolecule
  reduction :
    PrescribedTopologicalReduction data epsilon gamma tau terminal

/-- The strongest presently implemented full-trajectory candidate for
Footnote 6, with zero and positive layer counts kept as distinct exact cases.

This sum still does not turn an `AdmissibleHistory` into a candidate, because
the event predicates at the terminal endpoint use global one-sided germs. -/
inductive FullTrajectoryPrescribedCMoleculeReductionCandidate {d N : ℕ}
    (epsilon : ℝ) (gamma : RawTrajectory d N) (tau terminal : ℝ≥0) where
  | zeroLayer
      (candidate :
        ZeroLayerPrescribedTopologicalReduction epsilon gamma tau terminal)
  | positiveLayers
      (candidate :
        PrescribedCMoleculeReductionCandidate epsilon gamma tau terminal)

namespace FullTrajectoryPrescribedCMoleculeReductionCandidate

/-- The explicit Footnote-6 layer-count witness carried by either candidate
branch. -/
def layerIndex {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (candidate :
      FullTrajectoryPrescribedCMoleculeReductionCandidate
        epsilon gamma tau terminal) :
    PrescribedPrefixLayerIndex tau terminal :=
  match candidate with
  | .zeroLayer zero => ⟨0, zero.terminal_in_band⟩
  | .positiveLayers positive =>
      ⟨positive.data.layers.bounds.ellHi,
        positive.reduction.terminal_in_band⟩

end FullTrajectoryPrescribedCMoleculeReductionCandidate

/-!
`PrescribedTopologicalReduction` is a full-trajectory certificate.  Its event
predicates use the global one-sided germs of `RawTrajectory`, including at the
terminal endpoint.  Definition 3.17 instead supplies only an
`AdmissibleHistory` on `[0,terminal]`.  Constructing a history-local reduction
and proving independence from an admissible future extension is therefore a
separate endpoint theorem; it is deliberately represented by
`CMoleculePrefixReductionRelation` below rather than inferred here.
-/

namespace PrescribedTopologicalReduction

/-- The `MoleculeData` representation covers exactly the positive-layer
branch.  The zero-layer branch is represented separately by
`ZeroLayerPrescribedTopologicalReduction`. -/
theorem one_le_highestLayer {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    1 ≤ data.layers.bounds.ellHi := by
  rw [← reduction.firstLayer_eq_one]
  exact data.layers.bounds.nonempty

/-- The actual positive reduction carries the corrected positive band. -/
theorem positive_band {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    InPrescribedPositiveLayerBand data.layers.bounds.ellHi tau terminal :=
  InPrescribedLayerBand.positive_of_index_pos reduction.terminal_in_band
    reduction.one_le_highestLayer

/-- A positive reduction has the unique ceiling layer count. -/
theorem highestLayer_eq_ceil {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    data.layers.bounds.ellHi = ⌈terminal / tau⌉₊ :=
  InPrescribedLayerBand.index_eq_ceil reduction.terminal_in_band reduction.tau_pos

/-- Every recorded event lies in the literal prefix `[0,terminal]`. -/
theorem eventTime_mem_prefix {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (atom : data.incidence.Atom) :
    reduction.events.eventTime atom ∈ Set.Icc 0 terminal := by
  cases hkind : data.incidence.atomKind atom with
  | C =>
      let collisionAtom : data.incidence.CollisionAtom := ⟨atom, hkind⟩
      rw [reduction.events.collision_time collisionAtom]
      exact (reduction.events.collisionEquiv collisionAtom).time_mem_window
  | O =>
      let overlapAtom : data.incidence.OverlapAtom := ⟨atom, hkind⟩
      rw [reduction.events.overlap_time overlapAtom]
      exact (reduction.events.overlapEmbedding overlapAtom).time_mem_window

/-- A final-layer event satisfies Footnote 6's exact closed interval. -/
theorem eventTime_mem_finalLayerWindow {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (atom : data.incidence.Atom)
    (hTop : data.layers.atomLayer atom = data.layers.bounds.top) :
    reduction.events.eventTime atom ∈
      Set.Icc
        ((((data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau))
        terminal := by
  have h := reduction.layer_time atom
  rw [hTop, prescribedLayerTimeWindow_top] at h
  exact h

/-- A non-final-layer event retains Definition 3.8(4)'s exact window. -/
theorem eventTime_mem_earlierLayerWindow {d N : ℕ}
    {data : MoleculeData} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (reduction : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (atom : data.incidence.Atom)
    (hEarlier : (data.layers.atomLayer atom).1 <
      data.layers.bounds.ellHi) :
    reduction.events.eventTime atom ∈
      layerTimeWindow tau (data.layers.atomLayer atom) := by
  have h := reduction.layer_time atom
  rwa [prescribedLayerTimeWindow_of_lt data tau terminal _ hEarlier] at h

end PrescribedTopologicalReduction

/-! ## The atom-submolecule appearing in the gate -/

-- Definition 8.1(3)'s carrier and induced-boundary semantics, together with
-- its complete carrier-explicit realization certificate, are provided by
-- `Boltzmann.Molecule.Submolecule`.

/-- A particle line intersects an atom in the literal incidence sense of the
molecule diagram. -/
abbrev ParticleLineIntersectsAtAtom (data : MoleculeData)
    (line : data.incidence.Line) (atom : data.incidence.Atom) : Prop :=
  data.incidence.AtomOnLine atom line

/-- Two internal particle lines intersect at a specified atom. -/
def ParticleLinesIntersectAtAtom (data : MoleculeData)
    (first second : data.incidence.Line) (atom : data.incidence.Atom) : Prop :=
  data.incidence.AtomOnLine atom first ∧
    data.incidence.AtomOnLine atom second

/-- Pull a pair of normalized physical labels back to its two particle lines
and require those lines to intersect at the specified atom.

The existential presentation is independent of the ordering used to display
the unordered pair. -/
def NormalizedParticlePairIntersectsAtAtom (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (atom : data.incidence.Atom) : Prop :=
  ∃ first second : data.incidence.Line,
    pair.1 = Sym2.mk (labels first) (labels second) ∧
      ParticleLinesIntersectAtAtom data first second atom

/-- The descendants that must already occur before `atom` can be enabled are
exactly `S_atom \ {atom}` from Definition 3.17. -/
def properDescendantsOf (data : MoleculeData)
    (atom : data.incidence.Atom) : Finset data.incidence.Atom :=
  (data.incidence.descendantsOf atom).erase atom

@[simp]
theorem mem_properDescendantsOf (data : MoleculeData)
    (atom candidate : data.incidence.Atom) :
    candidate ∈ properDescendantsOf data atom ↔
      candidate ≠ atom ∧ data.incidence.IsDescendant candidate atom := by
  classical
  simp [properDescendantsOf]

/-- The exact next-atom condition on the right side of Definition 3.17.

The atom is explicitly a C-atom, it is not in the completed sub-molecule,
and all of its proper descendants are in that sub-molecule. -/
def IsEnabledNextCollisionAtom (data : MoleculeData)
    (completed : AtomSubmolecule data) (atom : data.incidence.Atom) : Prop :=
  data.incidence.atomKind atom = .C ∧
    atom ∉ completed ∧
      properDescendantsOf data atom ⊆ completed

/-- Definition 3.17's governing gate for a fixed completed C-submolecule. -/
def MoleculePrescribedGate (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) : Prop :=
  ∃ atom : data.incidence.Atom,
    IsEnabledNextCollisionAtom data completed atom ∧
      NormalizedParticlePairIntersectsAtAtom data labels pair atom

theorem moleculePrescribedGate_iff (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGate data labels completed pair ↔
      ∃ atom : data.incidence.Atom,
        data.incidence.atomKind atom = .C ∧
          atom ∉ completed ∧
          properDescendantsOf data atom ⊆ completed ∧
          NormalizedParticlePairIntersectsAtAtom data labels pair atom := by
  simp only [MoleculePrescribedGate, IsEnabledNextCollisionAtom]
  aesop

/-! ## The unique prefix reduction and the governing Boolean -/

/-- The part of the unique C-molecule reduction observable by Definition
3.17 relative to the prescribed ambient molecule.

`submolecule completed` means that the reduction is the induced atom-
submolecule represented by `completed`.  `outsideAmbient` means that the
unique C-reduction exists but is not a sub-molecule of the prescribed `M`.
The latter outcome is essential: `M' \subseteq M` is a condition in the
governing gate, not a theorem about every history. -/
inductive CMoleculePrefixReductionView (data : MoleculeData) where
  | outsideAmbient
  | submolecule (completed : AtomSubmolecule data)
  deriving DecidableEq

/-- The typed signature of the unresolved relation that should say what the
unique C-molecule topological reduction of a known admissible history looks
like relative to the prescribed ambient molecule, using Footnote 6's
variable final window.

This type is an explicit construction interface.  A future implementation
can build it from `PrescribedTopologicalReduction`, the Remark 3.9 uniqueness
theorem, and the induced Definition 8.1 sub-molecule construction.  Merely
inhabiting the function type does not prove any of those ingredients, and the
name does not confer semantic soundness on an arbitrary relation. -/
abbrev CMoleculePrefixReductionRelation (d : ℕ) (data : MoleculeData)
    (epsilon : ℝ) (_tau : ℝ≥0) :=
  (terminal : ℝ≥0) →
    AdmissibleHistory d data.incidence.lineCount epsilon terminal →
      CMoleculePrefixReductionView data → Prop

/-- Existence and literal uniqueness of the ambient view returned by the
supplied prefix-reduction relation.

Literal uniqueness is appropriate only at this observational layer: a
standalone reduction has first been quotiented by whether it is the indicated
ambient atom-submolecule or lies outside the ambient molecule.  The carrier-
renaming issue for standalone data remains handled by
`CMoleculeReductionExistsUniqueUpToIso`. -/
def PrefixReductionExistsUnique {d : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {tau : ℝ≥0}
    (reduces : CMoleculePrefixReductionRelation d data epsilon tau) : Prop :=
  ∀ (terminal : ℝ≥0)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon terminal),
    ∃! view : CMoleculePrefixReductionView data,
      reduces terminal history view

/-- An explicit oracle for the unique relative reduction view required by
Definition 3.17's gate.

This structure checks only internal existence and uniqueness for its supplied
relation.  It does not establish that the relation is the paper's
history-local topological reduction.  That semantic bridge is unresolved
because the current trajectory reduction uses a global outgoing germ at the
terminal endpoint. -/
structure UniqueCMoleculePrefixReductionOracle (d : ℕ) (data : MoleculeData)
    (epsilon : ℝ) (tau : ℝ≥0) where
  reduces : CMoleculePrefixReductionRelation d data epsilon tau
  layerIndex :
    (terminal : ℝ≥0) →
      AdmissibleHistory d data.incidence.lineCount epsilon terminal →
        PrescribedPrefixLayerIndex tau terminal
  view :
    (terminal : ℝ≥0) →
      AdmissibleHistory d data.incidence.lineCount epsilon terminal →
        CMoleculePrefixReductionView data
  view_reduces : ∀ terminal history,
    reduces terminal history (view terminal history)
  view_unique : ∀ terminal history candidate,
    reduces terminal history candidate →
      candidate = view terminal history
  zeroLayer_empty : ∀ terminal history,
    (layerIndex terminal history).1 = 0 →
      view terminal history = .submolecule ∅

namespace UniqueCMoleculePrefixReductionOracle

/-- Package a proof of existence and uniqueness as a selected provider. -/
noncomputable def ofExistsUnique {d : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {tau : ℝ≥0}
    (reduces : CMoleculePrefixReductionRelation d data epsilon tau)
    (h : PrefixReductionExistsUnique reduces)
    (layerIndex :
      (terminal : ℝ≥0) →
        AdmissibleHistory d data.incidence.lineCount epsilon terminal →
          PrescribedPrefixLayerIndex tau terminal)
    (zeroLayer_empty : ∀ terminal history,
      (layerIndex terminal history).1 = 0 →
        Classical.choose (h terminal history) = .submolecule ∅) :
    UniqueCMoleculePrefixReductionOracle d data epsilon tau where
  reduces := reduces
  layerIndex := layerIndex
  view terminal history := Classical.choose (h terminal history)
  view_reduces terminal history :=
    (Classical.choose_spec (h terminal history)).1
  view_unique terminal history candidate hCandidate :=
    (Classical.choose_spec (h terminal history)).2 candidate hCandidate
  zeroLayer_empty := zeroLayer_empty

/-- The oracle entails existence and uniqueness for its supplied relation. -/
theorem existsUnique {d : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {tau : ℝ≥0}
    (reduction : UniqueCMoleculePrefixReductionOracle d data epsilon tau) :
    PrefixReductionExistsUnique reduction.reduces := by
  intro terminal history
  exact ⟨reduction.view terminal history,
    reduction.view_reduces terminal history,
    fun candidate hCandidate =>
      reduction.view_unique terminal history candidate hCandidate⟩

/-- The oracle exposes an explicit Footnote-6 layer-count witness. -/
theorem selectedLayerIndex_mem_band {d : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data epsilon tau)
    (terminal : ℝ≥0)
    (history :
      AdmissibleHistory d data.incidence.lineCount epsilon terminal) :
    InPrescribedLayerBand (oracle.layerIndex terminal history).1 tau terminal :=
  (oracle.layerIndex terminal history).2

/-- Choosing Footnote 6's zero-layer branch forces the completed reduction
view to be the empty atom-submolecule. -/
theorem view_eq_empty_of_zeroLayer {d : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {tau : ℝ≥0}
    (oracle : UniqueCMoleculePrefixReductionOracle d data epsilon tau)
    (terminal : ℝ≥0)
    (history :
      AdmissibleHistory d data.incidence.lineCount epsilon terminal)
    (hZero : (oracle.layerIndex terminal history).1 = 0) :
    oracle.view terminal history = .submolecule ∅ :=
  oracle.zeroLayer_empty terminal history hZero

end UniqueCMoleculePrefixReductionOracle

/-- The source domain and unresolved oracle for the C-molecule gate in
Definition 3.17.

The mathematical hypotheses are explicit.  `reductionOracle` is deliberately
visible and is not asserted to have been constructed from the history-local
topological reduction. -/
structure CMoleculePrescriptionContext (d : ℕ) (data : MoleculeData)
    (epsilon : ℝ) (tau : ℝ≥0) where
  dimension_at_least_two : 2 ≤ d
  epsilon_pos : 0 < epsilon
  tau_pos : 0 < tau
  moleculeWellFormed : data.WellFormed
  isCMolecule : data.IsCMolecule
  reductionOracle :
    UniqueCMoleculePrefixReductionOracle d data epsilon tau

/-- Evaluate the printed next-atom gate on a relative reduction view.

The `outsideAmbient` branch is false, retaining `M' \subseteq M` as the first
condition in Definition 3.17. -/
def MoleculePrescribedGateForReductionView (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence)
    (view : CMoleculePrefixReductionView data)
    (pair : DistinctParticlePair data.incidence.lineCount) : Prop :=
  match view with
  | .outsideAmbient => False
  | .submolecule completed =>
      MoleculePrescribedGate data labels completed pair

@[simp]
theorem moleculePrescribedGateForReductionView_outsideAmbient
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    ¬ MoleculePrescribedGateForReductionView data labels
      .outsideAmbient pair := by
  simp [MoleculePrescribedGateForReductionView]

@[simp]
theorem moleculePrescribedGateForReductionView_submolecule
    (data : MoleculeData) (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGateForReductionView data labels
        (.submolecule completed) pair ↔
      MoleculePrescribedGate data labels completed pair := by
  rfl

/-- The deterministic Boolean obtained from Definition 3.17's printed gate
relative to the supplied reduction oracle.

Its only test is the printed next-atom gate evaluated at the oracle's selected
relative view.  This declaration is not a construction of the oracle. -/
noncomputable def moleculePrescribedGoverningProperty
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (labels : NormalizedLineLabeling data.incidence) :
    ModifiedGoverningProperty d data.incidence.lineCount epsilon :=
  fun terminal history pair => by
    classical
    exact decide (MoleculePrescribedGateForReductionView data labels
      (context.reductionOracle.view terminal history) pair)

/-- Literal `Pro = True` iff form of the conditional governing gate. -/
@[simp]
theorem moleculePrescribedGoverningProperty_eq_true_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (labels : NormalizedLineLabeling data.incidence)
    (terminal : ℝ≥0)
    (history :
      AdmissibleHistory d data.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    moleculePrescribedGoverningProperty context labels terminal history pair =
        true ↔
      MoleculePrescribedGateForReductionView data labels
        (context.reductionOracle.view terminal history) pair := by
  classical
  simp [moleculePrescribedGoverningProperty]

/-- Fully expanded source gate relative to the selected oracle view.

The first equality is the literal `M' \subseteq M` branch: it supplies the
ambient atom-submolecule only when the unique reduction has that form. -/
theorem moleculePrescribedGoverningProperty_eq_true_iff_exists_atom
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (labels : NormalizedLineLabeling data.incidence)
    (terminal : ℝ≥0)
    (history :
      AdmissibleHistory d data.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    moleculePrescribedGoverningProperty context labels terminal history pair =
        true ↔
      ∃ completed : AtomSubmolecule data,
        context.reductionOracle.view terminal history =
          .submolecule completed ∧
        ∃ atom : data.incidence.Atom,
          data.incidence.atomKind atom = .C ∧
            atom ∉ completed ∧
            properDescendantsOf data atom ⊆ completed ∧
            NormalizedParticlePairIntersectsAtAtom data labels pair atom := by
  rw [moleculePrescribedGoverningProperty_eq_true_iff]
  cases hView : context.reductionOracle.view terminal history with
  | outsideAmbient => simp [MoleculePrescribedGateForReductionView]
  | submolecule completed =>
      simp only [MoleculePrescribedGateForReductionView]
      rw [moleculePrescribedGate_iff]
      simp

/-- The Definition 3.17 gate stated directly with the supplied reduction
relation.

There exists a completed atom-submolecule `M'` accepted by the unresolved
relation, and the remaining next-atom clauses hold.  Internal uniqueness of
the oracle converts this relational statement to the selected Boolean
implementation.  No theorem here identifies the relation with the paper's
history-local reduction. -/
theorem moleculePrescribedGoverningProperty_eq_true_iff_reducing_submolecule
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (labels : NormalizedLineLabeling data.incidence)
    (terminal : ℝ≥0)
    (history :
      AdmissibleHistory d data.incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    moleculePrescribedGoverningProperty context labels terminal history pair =
        true ↔
      ∃ completed : AtomSubmolecule data,
        context.reductionOracle.reduces terminal history
          (.submolecule completed) ∧
        ∃ atom : data.incidence.Atom,
          data.incidence.atomKind atom = .C ∧
            atom ∉ completed ∧
            properDescendantsOf data atom ⊆ completed ∧
            NormalizedParticlePairIntersectsAtAtom data labels pair atom := by
  rw [moleculePrescribedGoverningProperty_eq_true_iff_exists_atom]
  constructor
  · rintro ⟨completed, hView, hGate⟩
    refine ⟨completed, ?_, hGate⟩
    rw [← hView]
    exact context.reductionOracle.view_reduces terminal history
  · rintro ⟨completed, hReduces, hGate⟩
    refine ⟨completed, ?_, hGate⟩
    exact (context.reductionOracle.view_unique terminal history
      (.submolecule completed) hReduces).symm

/-- The selected relative view is accepted by the supplied relation.  This is
an internal oracle property, not semantic soundness for topological
reduction. -/
theorem selectedReductionView_reduces
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (terminal : ℝ≥0)
    (history :
      AdmissibleHistory d data.incidence.lineCount epsilon terminal) :
    context.reductionOracle.reduces terminal history
      (context.reductionOracle.view terminal history) :=
  context.reductionOracle.view_reduces terminal history

/-- The conditional Definition-3.17 gate predicate expected by
`CertifiedMoleculePrescribedDynamics` in Definition 3.22(1).  Its context
retains the unresolved reduction oracle. -/
def definition317MoleculePrescriptionPredicate
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau) :
    MoleculePrescriptionPredicate d data epsilon :=
  fun dynamics =>
    dynamics.governingProperty =
      moleculePrescribedGoverningProperty context dynamics.labels

/-- A candidate dynamics satisfies the conditional prescription predicate
exactly when its supplied governing property is the oracle-based Boolean. -/
theorem definition317MoleculePrescriptionPredicate_iff
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (dynamics : MoleculePrescribedDynamicsData d data epsilon) :
    definition317MoleculePrescriptionPredicate context dynamics ↔
      dynamics.governingProperty =
        moleculePrescribedGoverningProperty context dynamics.labels := by
  rfl

/-! ## Deleting every O-atom -/

/-- A finite certified sequence deleting O-atoms until a C-molecule remains.

The one-step relation is the exact partial surgery certificate in
`OSurgery.lean`.  The zero-step constructor is permitted precisely when the
source is already a well-formed C-molecule. -/
inductive AllODeletion : MoleculeData → MoleculeData → Type
  | done (data : MoleculeData) (wellFormed : data.WellFormed)
      (isCMolecule : data.IsCMolecule) : AllODeletion data data
  | step {source middle target : MoleculeData}
      (deletion : ODeletion source middle)
      (rest : AllODeletion middle target) : AllODeletion source target

namespace AllODeletion

/-- The terminal object contains no O-atoms. -/
theorem target_isCMolecule {source target : MoleculeData}
    (deletion : AllODeletion source target) : target.IsCMolecule := by
  induction deletion with
  | done _ _ hC => exact hC
  | step _ _ ih => exact ih

/-- The terminal object is a well-formed molecule. -/
theorem target_wellFormed {source target : MoleculeData}
    (deletion : AllODeletion source target) : target.WellFormed := by
  induction deletion with
  | done _ h _ => exact h
  | step _ _ ih => exact ih

/-- The source is a well-formed molecule. -/
theorem source_wellFormed {source target : MoleculeData}
    (deletion : AllODeletion source target) : source.WellFormed := by
  cases deletion with
  | done _ h _ => exact h
  | step first _ => exact first.sourceWellFormed

/-- Definition 3.10 preserves particle lines through every deletion. -/
def lineEquiv {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.Line ≃ target.incidence.Line := by
  induction deletion with
  | done data _ _ => exact Equiv.refl data.incidence.Line
  | step first _ ih => exact first.lineEquiv.trans ih

/-- All-O deletion preserves the number of particle lines. -/
theorem lineCount_eq {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.lineCount = target.incidence.lineCount := by
  simpa only [fintypeCard_line,
    RawIncidence.particleLineNumber_eq_lineCount] using
    Fintype.card_congr deletion.lineEquiv

/-- Carry a normalized source labeling to the all-O-deleted C-molecule while
preserving physical particle identities. -/
noncomputable def transportNormalizedLineLabeling
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence) :
    NormalizedLineLabeling target.incidence :=
  deletion.lineEquiv.symm |>.trans labels |>.trans
    (finCongr deletion.lineCount_eq)

end AllODeletion

/-- A relational result of deleting all O-atoms from a molecule. -/
structure AllODeletedCMolecule (source : MoleculeData) where
  target : MoleculeData
  deletion : AllODeletion source target

namespace AllODeletedCMolecule

/-- The result is a C-molecule, by construction of the deletion sequence. -/
theorem isCMolecule {source : MoleculeData}
    (result : AllODeletedCMolecule source) : result.target.IsCMolecule :=
  result.deletion.target_isCMolecule

/-- The result is well formed. -/
theorem wellFormed {source : MoleculeData}
    (result : AllODeletedCMolecule source) : result.target.WellFormed :=
  result.deletion.target_wellFormed

end AllODeletedCMolecule

/-- A C-molecule is its own all-O-deleted result. -/
def allODeletedCMoleculeSelf (data : MoleculeData) (wellFormed : data.WellFormed)
    (isCMolecule : data.IsCMolecule) : AllODeletedCMolecule data :=
  ⟨data, .done data wellFormed isCMolecule⟩

/-- The last paragraph of Definition 3.17 as an explicit relational
specification: prescription for a general molecule is prescription for a
C-molecule reached by deleting every O-atom.

No canonical target is selected here.  Such a selection requires a
construction and uniqueness-up-to-isomorphism theorem for iterated
`ODeletion`, which is separate from the printed definition. -/
structure GeneralMoleculePrescriptionContext (d : ℕ) (source : MoleculeData)
    (epsilon : ℝ) (tau : ℝ≥0) where
  deleted : AllODeletedCMolecule source
  targetContext :
    CMoleculePrescriptionContext d deleted.target epsilon tau

/-- Transport a governing property along an equality of particle counts. -/
def reindexGoverningPropertyParticleCount {d N K : ℕ} {epsilon : ℝ}
    (h : N = K) (property : ModifiedGoverningProperty d K epsilon) :
    ModifiedGoverningProperty d N epsilon := by
  subst K
  exact property

/-- The governing property for a general molecule, obtained by deleting all
O-atoms and transporting the resulting C-molecule prescription back to the
source particle coordinates. -/
noncomputable def generalMoleculePrescribedGoverningProperty
    {d : ℕ} {source : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d source epsilon tau)
    (labels : NormalizedLineLabeling source.incidence) :
    ModifiedGoverningProperty d source.incidence.lineCount epsilon :=
  reindexGoverningPropertyParticleCount
    context.deleted.deletion.lineCount_eq
    (moleculePrescribedGoverningProperty context.targetContext
      (context.deleted.deletion.transportNormalizedLineLabeling labels))

/-- The conditional Definition-3.17 predicate including its final all-O
deletion paragraph, in the interface expected by Definition 3.22(1).
History-local reduction soundness remains the explicit target-context debt. -/
def definition317GeneralMoleculePrescriptionPredicate
    {d : ℕ} {source : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d source epsilon tau) :
    MoleculePrescriptionPredicate d source epsilon :=
  fun dynamics =>
    dynamics.governingProperty =
      generalMoleculePrescribedGoverningProperty context dynamics.labels

/-- Unfolded characterization of the general-molecule prescription
predicate. -/
theorem definition317GeneralMoleculePrescriptionPredicate_iff
    {d : ℕ} {source : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d source epsilon tau)
    (dynamics : MoleculePrescribedDynamicsData d source epsilon) :
    definition317GeneralMoleculePrescriptionPredicate context dynamics ↔
      dynamics.governingProperty =
        generalMoleculePrescribedGoverningProperty context dynamics.labels := by
  rfl

/-- On an already-C molecule, the general clause with the zero-step deletion
is definitionally the C-molecule clause after eliminating the count cast. -/
theorem generalMoleculePrescribedGoverningProperty_self
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d data epsilon tau)
    (labels : NormalizedLineLabeling data.incidence) :
    generalMoleculePrescribedGoverningProperty
        { deleted := allODeletedCMoleculeSelf data context.moleculeWellFormed
            context.isCMolecule
          targetContext := context }
        labels =
      moleculePrescribedGoverningProperty context labels := by
  rfl

end

end Boltzmann.Molecule
