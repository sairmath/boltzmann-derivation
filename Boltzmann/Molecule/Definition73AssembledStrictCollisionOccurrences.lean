module

public import Boltzmann.Molecule.Definition73AssembledRegularCollisionTimes
public import Boltzmann.Molecule.Definition73AssembledPhysicalCollisionCatalogue
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph

/-!
# Actual strict collision occurrences of complete regular C/O assemblies

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, Definition 7.3 and Remark 7.4(1), printed pages
27--30 and 64--67. The carrier is the EXISTING strict subtype of actual
closed collision occurrences, not a new abstract event type.

Each nonnegative original C-atom time strictly before the query gives its
genuine assembled collision. Original real-time injectivity and the exact
physical collision catalogue prove that this actual map is bijective.
The resulting equivalence preserves the literal time and intrinsic
unordered physical particle pair, with original normalized labels.
Repeated particle pairs retain their distinct event and atom identities.

Both atom kinds remain in the state, but O-atoms are not collision events.
Negative times are excluded, never clamped. A zero-time C-event is included
precisely when the query is positive; a query-time event is excluded.
In particular, both carriers are empty at query zero, without excluding
an actual collision at zero from the underlying global trajectory.

No governing rule or candidate certificate, C-only condition, layer domain,
global nonnegative-time assumption, event-count substitute, chosen collision
pair alignment, terminal exclusion, or measurability statement is assumed.
This is a literal event-carrier bridge for later strict graphs and words,
not an identification of closed and strict event graphs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
variable (presentations : M.Definition73AtomBranchPresentationFamily)
variable {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d M)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
variable (hinjective : Function.Injective state.2) (query : ℝ≥0)

/-- Actual strict occurrences correspond bijectively to the original
C-atoms with their literal real times in the half-open interval `[0,query)`. -/
def definition73AssembledStrictCollisionOccurrenceEquiv :
    {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query} ≃
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} := by
  let eventFor :
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} →
        {event : CollisionOccurrenceOn epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
            event.time < query} := fun atom ↦
    ⟨⟨⟨state.2 atom.1.1, atom.2.1⟩, ⟨zero_le, atom.2.2.le⟩,
      ⟨_, _, _, hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon state hinjective horder (presentations atom.1.1) atom.1.2
        (hregular atom.1.1) atom.2.1⟩⟩, atom.2.2⟩
  have bijective : Function.Bijective eventFor := by
    constructor
    · intro first second equal
      apply Subtype.ext
      apply Subtype.ext
      apply hinjective
      exact congrArg (fun event :
        {event : CollisionOccurrenceOn epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
            event.time < query} ↦ (event.1.time : ℝ)) equal
    · intro event
      obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
      have actual : ParticlePairCollisionAt epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) event.1.time
          (distinctParticlePair first second collision.precollisional.1) :=
        (particlePairCollisionAt_distinctParticlePair_iff collision.precollisional.1).mpr
          ⟨normal, collision⟩
      obtain ⟨atom, timeEq, _⟩ :=
        (hpath.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
          labels presentations hepsilon state hregular horder hinjective event.1.time _).mp actual
      have nonnegative : 0 ≤ state.2 atom.1 := by
        rw [timeEq]
        exact event.1.time.2
      have before : state.2 atom.1 < (query : ℝ) := by
        rw [timeEq]
        exact event.2
      refine ⟨⟨atom, nonnegative, before⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact timeEq
  exact (Equiv.ofBijective eventFor bijective).symm

/-- The inverse occurrence has exactly the original nonnegative C-time,
with no truncation or change to the strict query convention. -/
theorem definition73AssembledStrictCollisionOccurrenceEquiv_symm_time
    (atom : {atom : M.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)}) :
    ((hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm atom).1.time =
        (⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0) := rfl

/-- The original C-atom selected from an actual strict occurrence retains
that occurrence's precise real time. -/
theorem definition73AssembledStrictCollisionOccurrenceEquiv_time
    (event : {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query}) :
    state.2 ((hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query) event).1.1 = (event.1.time : ℝ) := by
  let equivalence := hpath.definition73AssembledStrictCollisionOccurrenceEquiv
    labels presentations hepsilon state hregular horder hinjective query
  exact congrArg (fun occurrence :
    {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query} ↦ (occurrence.1.time : ℝ))
    (equivalence.symm_apply_apply event)

/-- The actual inverse event has the SAME normalized physical bottom-owner
pair of its original C-atom, proved by genuine collision-pair rigidity. -/
theorem definition73AssembledStrictCollisionOccurrenceEquiv_symm_particlePair
    (atom : {atom : M.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)}) :
    ((hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm atom).1.particlePair =
        Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  exact ((hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
    hepsilon state hregular horder hinjective query).symm atom).1.particlePair_eq_of_collisionAtPair
      (hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon state hinjective horder (presentations atom.1.1) atom.1.2
        (hregular atom.1.1) atom.2.1)

/-- The forward carrier correspondence also preserves the intrinsic
physical pair; no additional endpoint-alignment premise is required. -/
theorem definition73AssembledStrictCollisionOccurrenceEquiv_particlePair
    (event : {event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
        event.time < query}) :
    let atom := (hpath.definition73AssembledStrictCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query) event
    event.1.particlePair = Sym2.mk
      (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
      (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  let equivalence := hpath.definition73AssembledStrictCollisionOccurrenceEquiv
    labels presentations hepsilon state hregular horder hinjective query
  have pairEq := hpath.definition73AssembledStrictCollisionOccurrenceEquiv_symm_particlePair
    labels presentations hepsilon state hregular horder hinjective query (equivalence event)
  change (equivalence.symm (equivalence event)).1.particlePair = _ at pairEq
  rw [equivalence.symm_apply_apply] at pairEq
  exact pairEq

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
