module

public import Boltzmann.Molecule.Definition73AssembledPhysicalCollisionCatalogue
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph

/-!
# Actual closed collision occurrences of complete regular C/O assemblies

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
including Footnote 6, Definition 7.3 and Remark 7.4(1), printed pages
27--30 and 64--67. The carrier is the EXISTING closed collision-occurrence
type, with its actual time and genuine collision, not a proposed event set.

Each original C-atom with real time in `[0,query]` supplies its actual
assembled collision. The exact physical collision catalogue and original
time injectivity prove that this map is bijective. Both directions retain
the literal time and intrinsic unordered physical bottom-owner pair.
Repeated physical pairs remain distinct events and original atoms.

The state includes both atom kinds; O-atoms are not collision occurrences.
Negative times are excluded rather than clamped. Zero-time collisions and
query-time collisions are retained, including when the query itself is zero.
This is a CLOSED carrier, not the strict word's `[0,query)` carrier.

No governing certificate, oracle, supplied regularity of a trajectory,
C-only condition, layer domain, global nonnegative atom-time assumption,
terminal exclusion, pair alignment or event-count substitute is supplied.
This event equivalence does not construct a closed-layer reduction or
identify prescribed dynamics with the assembled trajectory.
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

/-- All actual CLOSED-window occurrences correspond to the original
C-atoms with their literal real times in `[0,query]`. -/
def definition73AssembledClosedCollisionOccurrenceEquiv :
    CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query ≃
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)} := by
  let eventFor :
      {atom : M.CollisionAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)} →
        CollisionOccurrenceOn epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) query := fun atom ↦
    ⟨⟨state.2 atom.1.1, atom.2.1⟩, ⟨zero_le, atom.2.2⟩,
      ⟨_, _, _, hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon state hinjective horder (presentations atom.1.1) atom.1.2
        (hregular atom.1.1) atom.2.1⟩⟩
  have bijective : Function.Bijective eventFor := by
    constructor
    · intro first second equal
      apply Subtype.ext
      apply Subtype.ext
      apply hinjective
      exact congrArg (fun event : CollisionOccurrenceOn epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query ↦
          (event.time : ℝ)) equal
    · intro event
      obtain ⟨first, second, normal, collision⟩ := event.collisionAt
      have actual : ParticlePairCollisionAt epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) event.time
          (distinctParticlePair first second collision.precollisional.1) :=
        (particlePairCollisionAt_distinctParticlePair_iff collision.precollisional.1).mpr
          ⟨normal, collision⟩
      obtain ⟨atom, timeEq, _⟩ :=
        (hpath.particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
          labels presentations hepsilon state hregular horder hinjective event.time _).mp actual
      have nonnegative : 0 ≤ state.2 atom.1 := by
        rw [timeEq]
        exact event.time.2
      have within : state.2 atom.1 ≤ (query : ℝ) := by
        rw [timeEq]
        exact event.time_mem_window.2
      refine ⟨⟨atom, nonnegative, within⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact timeEq
  exact (Equiv.ofBijective eventFor bijective).symm

/-- The inverse occurrence has exactly the original nonnegative C-time,
including the terminal time; there is no truncation or endpoint removal. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_symm_time
    (atom : {atom : M.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}) :
    ((hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm atom).time =
        (⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0) := rfl

/-- The selected original C-atom retains the actual closed occurrence's
precise real time, with no replacement collision carrier. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_time
    (event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query) :
    state.2 ((hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query) event).1.1 = (event.time : ℝ) := by
  let equivalence := hpath.definition73AssembledClosedCollisionOccurrenceEquiv
    labels presentations hepsilon state hregular horder hinjective query
  exact congrArg (fun occurrence : CollisionOccurrenceOn epsilon
    (hpath.definition73AssembledTrajectory labels state.1 state.2) query ↦
      (occurrence.time : ℝ)) (equivalence.symm_apply_apply event)

/-- The actual inverse event has the SAME normalized physical bottom-owner
pair of its original C-atom, derived from genuine collision-pair rigidity. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_symm_particlePair
    (atom : {atom : M.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 ≤ (query : ℝ)}) :
    ((hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query).symm atom).particlePair =
        Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  exact ((hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
    hepsilon state hregular horder hinjective query).symm atom).particlePair_eq_of_collisionAtPair
      (hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
        labels hepsilon state hinjective horder (presentations atom.1.1) atom.1.2
        (hregular atom.1.1) atom.2.1)

/-- The forward equivalence also preserves the intrinsic physical pair.
No orientation agreement with the branch presentation is asserted. -/
theorem definition73AssembledClosedCollisionOccurrenceEquiv_particlePair
    (event : CollisionOccurrenceOn epsilon
      (hpath.definition73AssembledTrajectory labels state.1 state.2) query) :
    let atom := (hpath.definition73AssembledClosedCollisionOccurrenceEquiv labels presentations
      hepsilon state hregular horder hinjective query) event
    event.particlePair = Sym2.mk
      (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
      (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) := by
  let equivalence := hpath.definition73AssembledClosedCollisionOccurrenceEquiv
    labels presentations hepsilon state hregular horder hinjective query
  have pairEq := hpath.definition73AssembledClosedCollisionOccurrenceEquiv_symm_particlePair
    labels presentations hepsilon state hregular horder hinjective query (equivalence event)
  change (equivalence.symm (equivalence event)).particlePair = _ at pairEq
  rw [equivalence.symm_apply_apply] at pairEq
  exact pairEq

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
