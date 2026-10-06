module

public import Boltzmann.Molecule.Definition73AssembledGeneralAdmissibility
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Exact physical collision-pair catalogue of the complete regular assembly

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
Definition 7.3 and Remark 7.4(1), printed pages 27--28 and 64--67.
The actual original-line assembly has an unordered physical collision
exactly at an original C-atom with the SAME real time and the SAME pair
of normalized bottom-line labels. Both atom kinds remain in the state.

The C-atom is extracted from the proved actual discontinuity carrier.
Its genuine collision realization and exactly-two-particle rigidity then
derive the physical pair equality. This is not a supplied incidence or
phase alignment. Original atom-time injectivity remains explicit.
The displayed unordered pair is independent of the
chosen branch presentation by its exact direct-or-simultaneous-swap law.

The physical query is nonnegative, so its literal real-time equality
excludes negative-time atoms without clamping them. Zero-time collisions
remain included. No layer domain, global nonnegative-time hypothesis,
governing rule, prescribed certificate, source converse, oracle alignment,
or measurability assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual unordered physical bottom-owner pair does not depend on
the ordering or choice of the original atom's branch presentation. -/
theorem Definition73AtomBranchPresentation.physicalParticlePair_eq
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (labels : NormalizedLineLabeling M) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) :
    Sym2.mk (labels (M.lineOfEdge (M.portEdge first.bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge first.bottomSecond))) =
      Sym2.mk (labels (M.lineOfEdge (M.portEdge second.bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge second.bottomSecond))) := by
  rcases Definition73AtomBranchPresentation.direct_or_simultaneouslySwapped
      hpath first second with direct | swapped
  · rw [direct.1, direct.2.1]
  · rw [swapped.1, swapped.2.1]
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

namespace LinePathWellFormed

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
variable (presentations : M.Definition73AtomBranchPresentationFamily)
variable {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d M)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
variable (hinjective : Function.Injective state.2)

include hepsilon hregular horder hinjective

/-- Actual unordered physical collisions are precisely the original
C-atoms at the same real time with their actual normalized particle pair. -/
theorem particlePairCollisionAt_definition73AssembledTrajectory_iff_exists_collisionAtom
    (query : ℝ≥0) (pair : DistinctParticlePair M.lineCount) :
    ParticlePairCollisionAt epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query pair ↔
      ∃ atom : M.CollisionAtom, state.2 atom.1 = (query : ℝ) ∧
        pair.1 = Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomSecond))) := by
  have realize (atom : M.CollisionAtom) (equal : state.2 atom.1 = (query : ℝ)) :
      CollisionAtPair epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2) query
        (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)))
        (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomSecond)))
        (definition73ContactNormal epsilon
          (state.2 atom.1, (presentations atom.1).incomingPhasePair state.1)) := by
    have nonnegative : 0 ≤ state.2 atom.1 := by
      rw [equal]
      exact query.2
    have actual := hpath.collisionAtPair_definition73AssembledTrajectory_of_injectiveTimes
      labels hepsilon state hinjective horder (presentations atom.1) atom.2
      (hregular atom.1) nonnegative
    have timeEqual : (⟨state.2 atom.1, nonnegative⟩ : ℝ≥0) = query := Subtype.ext equal
    simpa only [timeEqual] using actual
  constructor
  · rintro ⟨first, second, normal, pairEqual, collision⟩
    have jump : query ∈ velocityDiscontinuityTimes
        (hpath.definition73AssembledTrajectory labels state.1 state.2) :=
      ⟨first, collision.discontinuities.first⟩
    rw [hpath.velocityDiscontinuityTimes_definition73AssembledTrajectory_eq_collisionAtomTimes
      labels presentations hepsilon state hregular horder hinjective] at jump
    obtain ⟨atom, equal⟩ := jump
    change state.2 atom.1 = (query : ℝ) at equal
    exact ⟨atom, equal,
      pairEqual.trans (Sym2.eq_iff.mpr (collision.eq_or_swap (realize atom equal)))⟩
  · rintro ⟨atom, equal, pairEqual⟩
    exact ⟨_, _, _, pairEqual, realize atom equal⟩

end LinePathWellFormed

end

end Boltzmann.Molecule.RawIncidence
