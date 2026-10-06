module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceVelocities

/-!
# Proposition 14.5: the actual finite-tree spatial perturbation

At fixed original angular parameters, changing the diameter moves every
reconstructed original position by at most count times the diameter gap.
The original finite recursion is used, including all stored atom pairs and
bottom ends. This is the position comparison needed before estimating
the paper's input-product difference.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal
noncomputable section

private theorem update_velocity {I : Type*} [DecidableEq I] {d : ℕ}
    (first second : I → PhasePoint d) (same : ∀ index, (first index).2 = (second index).2)
    (index : I) (a b : PhasePoint d) (equalVelocity : a.2 = b.2) :
    ∀ point, (Function.update first index a point).2 = (Function.update second index b point).2 := by
  intro point
  by_cases equal : point = index
  · subst point
    simpa only [Function.update_self] using equalVelocity
  · simpa only [Function.update_of_ne equal] using same point

private theorem update_position {I : Type*} [DecidableEq I] {d : ℕ}
    (radius : ℝ) (first second : I → PhasePoint d)
    (near : ∀ index, ‖(first index).1 - (second index).1‖ ≤ radius)
    (index : I) (a b : PhasePoint d) (distance : ‖a.1 - b.1‖ ≤ radius) :
    ∀ point, ‖(Function.update first index a point).1 - (Function.update second index b point).1‖ ≤ radius := by
  intro point
  by_cases equal : point = index
  · subst point
    simpa only [Function.update_self] using distance
  · simpa only [Function.update_of_ne equal] using near point

private theorem draw_position {d : ℕ} (kind : AtomKind) (slot : Fin 2)
    (first second radius : ℝ) (a b : PhasePoint d) (same : a.2 = b.2)
    (near : ‖a.1 - b.1‖ ≤ radius)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let p := section14AngularSurfaceDraw kind slot first a parameters
    let q := section14AngularSurfaceDraw kind slot second b parameters
    ‖p.1.1 - q.1.1‖ ≤ radius + |first - second| ∧
      ‖p.2.1.2.1.1 - q.2.1.2.1.1‖ ≤ radius + |first - second| ∧
      ‖p.2.1.2.2.1 - q.2.1.2.2.1‖ ≤ radius + |first - second| := by
  have positions := section14AngularSurfaceDraw_position_difference kind slot first second a b same parameters
  dsimp only at positions
  have shifted : ‖(a.1 - b.1) + -((first - second) • (parameters.2.1 : Velocity d))‖ ≤ radius + |first - second| := by
    calc
      _ ≤ ‖a.1 - b.1‖ + ‖-((first - second) • (parameters.2.1 : Velocity d))‖ := norm_add_le _ _
      _ = ‖a.1 - b.1‖ + |first - second| := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one]
      _ ≤ _ := add_le_add_left near _
  have unshifted : ‖a.1 - b.1‖ ≤ radius + |first - second| := near.trans (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨positions.1 ▸ shifted, ?_⟩
  by_cases slotZero : slot = 0
  · rw [ite_eq_left slotZero] at positions
    exact ⟨(congrArg norm (congrArg Prod.fst positions.2)).trans_le unshifted, (congrArg norm (congrArg Prod.snd positions.2)).trans_le shifted⟩
  · rw [ite_eq_right slotZero] at positions
    exact ⟨(congrArg norm (congrArg Prod.fst positions.2)).trans_le shifted, (congrArg norm (congrArg Prod.snd positions.2)).trans_le unshifted⟩

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- At every original output and bottom input, the diameter perturbation
costs at most one unit sphere displacement per actual atom. Velocities
are assumed equal only for the initial backgrounds, not for the result. -/
theorem section14OriginalTreeSurfaceRealization_position_bound
    (first second : ℝ) (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (baseFirst baseSecond : Lines) (sameVelocity : ∀ line, (baseFirst line).2 = (baseSecond line).2)
    (radius : ℝ) (near : ∀ line, ‖(baseFirst line).1 - (baseSecond line).1‖ ≤ radius)
    (parameters : Fin count → Parameters) :
    let a := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations first count bound baseFirst parameters
    let b := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations second count bound baseSecond parameters
    let limit := radius + (count : ℝ) * |first - second|
    (∀ line, ‖(a.1.1 line).1 - (b.1.1 line).1‖ ≤ limit) ∧
      (∀ edge, ‖(a.1.2.1 edge).1 - (b.1.2.1 edge).1‖ ≤ limit) ∧
      (∀ earlier, ‖(a.1.2.2 earlier).1.1.1 - (b.1.2.2 earlier).1.1.1‖ ≤ limit ∧
        ‖(a.1.2.2 earlier).1.2.1 - (b.1.2.2 earlier).1.2.1‖ ≤ limit) := by
  induction count generalizing baseFirst baseSecond radius with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine ⟨near, ?_, ?_⟩
      · intro edge
        exact near ((B).wellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm edge)
      · intro earlier
        exact Fin.elim0 earlier
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let free := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
      let anchor := M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
      let kind := (B).data.incidence.atomKind (schedule.atomAt index)
      let slot := M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
      let drawA := section14AngularSurfaceDraw kind slot first (baseFirst anchor) (parameters (Fin.last count))
      let drawB := section14AngularSurfaceDraw kind slot second (baseSecond anchor) (parameters (Fin.last count))
      have draw : drawA.1.2 = drawB.1.2 ∧ drawA.2.1.1 = drawB.2.1.1 ∧
          drawA.2.1.2.1.2 = drawB.2.1.2.1.2 ∧ drawA.2.1.2.2.2 = drawB.2.1.2.2.2 ∧ drawA.2.2 = drawB.2.2 := by
        simpa only [Prod.mk.injEq] using section14AngularSurfaceDraw_velocity_clock_flux kind slot first second
          (baseFirst anchor) (baseSecond anchor) (sameVelocity anchor) (parameters (Fin.last count))
      have distance := draw_position kind slot first second radius (baseFirst anchor) (baseSecond anchor)
        (sameVelocity anchor) (near anchor) (parameters (Fin.last count))
      let stepRadius := radius + |first - second|
      let finalRadius := radius + ((count + 1 : ℕ) : ℝ) * |first - second|
      have increase : radius ≤ stepRadius := le_add_of_nonneg_right (abs_nonneg _)
      have stepFinal : stepRadius ≤ finalRadius := by
        dsimp only [stepRadius, finalRadius]
        have nonnegative := mul_nonneg (Nat.cast_nonneg (α := ℝ) count) (abs_nonneg (first - second))
        push_cast
        nlinarith
      let updatedA := Function.update (Function.update baseFirst owners.1 drawA.2.1.2.1) owners.2 drawA.2.1.2.2
      let updatedB := Function.update (Function.update baseSecond owners.1 drawB.2.1.2.1) owners.2 drawB.2.1.2.2
      have updatedVelocity : ∀ line, (updatedA line).2 = (updatedB line).2 :=
        update_velocity _ _ (update_velocity _ _ sameVelocity owners.1 _ _ draw.2.2.1) owners.2 _ _ draw.2.2.2.1
      have updatedNear : ∀ line, ‖(updatedA line).1 - (updatedB line).1‖ ≤ stepRadius :=
        update_position stepRadius _ _ (update_position stepRadius _ _ (fun line => (near line).trans increase)
          owners.1 _ _ distance.2.1) owners.2 _ _ distance.2.2
      let currentA := Function.update baseFirst free drawA.1
      let currentB := Function.update baseSecond free drawB.1
      have current : ∀ line, ‖(currentA line).1 - (currentB line).1‖ ≤ finalRadius := fun line =>
        (update_position stepRadius _ _ (fun point => (near point).trans increase) free _ _ distance.1 line).trans stepFinal
      let recordedA := actualTopOutputPair schedule presentations index currentA
      let recordedB := actualTopOutputPair schedule presentations index currentB
      let previousA := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations first count (Nat.le_trans (Nat.le_succ count) bound) updatedA
        (fun earlier => parameters earlier.castSucc)
      let previousB := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations second count (Nat.le_trans (Nat.le_succ count) bound) updatedB
        (fun earlier => parameters earlier.castSucc)
      have previous := ih (Nat.le_trans (Nat.le_succ count) bound) updatedA updatedB updatedVelocity
        stepRadius updatedNear (fun earlier => parameters earlier.castSucc)
      have radiusEq : stepRadius + (count : ℝ) * |first - second| = finalRadius := by
        dsimp only [stepRadius, finalRadius]
        push_cast
        ring
      dsimp only at previous
      rw [radiusEq] at previous
      change (∀ line,
        ‖((Function.update (Function.update previousA.1.1 owners.1 recordedA.1) owners.2 recordedA.2) line).1 -
        ((Function.update (Function.update previousB.1.1 owners.1 recordedB.1) owners.2 recordedB.2) line).1‖ ≤ finalRadius) ∧
        (∀ edge, ‖(previousA.1.2.1 edge).1 - (previousB.1.2.1 edge).1‖ ≤ finalRadius) ∧
        (∀ earlier,
          ‖((definition73GrowingHistoryAppend count (previousA.1.2, (recordedA, drawA.2.1.1))).2 earlier).1.1.1 -
            ((definition73GrowingHistoryAppend count (previousB.1.2, (recordedB, drawB.2.1.1))).2 earlier).1.1.1‖ ≤ finalRadius ∧
          ‖((definition73GrowingHistoryAppend count (previousA.1.2, (recordedA, drawA.2.1.1))).2 earlier).1.2.1 -
            ((definition73GrowingHistoryAppend count (previousB.1.2, (recordedB, drawB.2.1.1))).2 earlier).1.2.1‖ ≤ finalRadius)
      refine ⟨update_position finalRadius _ _ (update_position finalRadius _ _ previous.1 owners.1 _ _ (current owners.1))
        owners.2 _ _ (current owners.2), previous.2.1, ?_⟩
      intro earlier
      refine Fin.lastCases ?_ (fun old => ?_) earlier
      · simp only [definition73GrowingHistoryAppend, Fin.snoc_last]
        exact ⟨current owners.1, current owners.2⟩
      · simpa only [definition73GrowingHistoryAppend, Fin.snoc_castSucc] using previous.2.2 old

end
end Boltzmann.Molecule.LabeledMolecule
