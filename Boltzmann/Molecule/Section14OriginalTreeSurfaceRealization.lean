module

public import Boltzmann.Molecule.Section14AngularSurfaceForm
public import Boltzmann.Molecule.Section14OriginalTreeAngularRealization

/-!
# Equations (14.16)--(14.18): the original finite tree in surface coordinates

The original ordered owner writes and complete histories are unchanged.
Each existing angular draw is written with its sphere normal explicit, so
the paper's zero-radius expression retains the actual collision velocities.
Positive radius agrees with the already identified native reconstruction.
No measure or kernel is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal

noncomputable section

private theorem measurable_background_draw {ι : Type*} {d : ℕ}
    (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) (anchor : ι) :
    Measurable (fun point : (ι → PhasePoint d) × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      section14AngularSurfaceDraw (d := d) kind slot epsilon (point.1 anchor) point.2) := by
  have reader : Measurable (fun point : (ι → PhasePoint d) × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      (point.1 anchor, point.2)) :=
    ((measurable_pi_apply (X := fun _ : ι => PhasePoint d) anchor).comp
      (measurable_fst : Measurable (Prod.fst : ((ι → PhasePoint d) ×
        (ℝ × (HardSphere.CollisionNormal d × Velocity d))) → (ι → PhasePoint d)))).prodMk measurable_snd
  exact (measurable_section14AngularSurfaceDraw (d := d) kind slot epsilon).comp
    (f := fun point : (ι → PhasePoint d) × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      (point.1 anchor, point.2)) reader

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

/-- The existing angular draw with its kind, slot and anchor all read
from the same original tree and actual schedule. -/
private def section14OriginalTreeSurfaceDraw {d : ℕ} (index : Fin M.data.incidence.atomCount) (epsilon : ℝ)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞) :=
  section14AngularSurfaceDraw (d := d)
    ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon
    (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index))
    parameters

/-- Joint measurability in the actual entire background and native parameters. -/
private theorem measurable_section14OriginalTreeSurfaceDraw {d : ℕ}
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ) :
    Measurable (fun point : Definition73LinePhaseConfiguration d M.data.incidence ×
      (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      M.section14OriginalTreeSurfaceDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        index epsilon point.1 point.2) := by
  exact measurable_background_draw (ι := M.data.incidence.Line) (d := d)
    ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon
    (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)

/-- Pure finite reconstruction: the original full top, complete past and
literal product of surface fluxes, from one angular triple per actual atom, retaining omega when epsilon is zero. -/
def section14OriginalTreeSurfaceRealization (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.data.incidence.atomCount → Lines → (Fin count → Parameters) →
      (Lines × Definition73GrowingHistoryPrefix d (B).data.incidence count) × ℝ≥0∞
  | 0, _, base, _ => ((base, backwardZeroHistory (B).wellFormed.linePathWellFormed base), 1)
  | count + 1, bound, base, parameters =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := M.section14OriginalTreeSurfaceDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon base (parameters (Fin.last count))
      let recorded := actualTopOutputPair schedule presentations index
        (Function.update base
          (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) draw.1)
      let previous := section14OriginalTreeSurfaceRealization epsilon count
        (Nat.le_trans (Nat.le_succ count) bound)
        (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2)
        (fun earlier => parameters earlier.castSucc)
      ((Function.update (Function.update previous.1.1 owners.1 recorded.1) owners.2 recorded.2,
        definition73GrowingHistoryAppend count (previous.1.2, (recorded, draw.2.1.1))),
        draw.2.2 * previous.2)

/-- Joint measurability includes the complete background and every finite
angular parameter. Earlier reconstruction sees the actual updated background. -/
theorem measurable_section14OriginalTreeSurfaceRealization (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) :
    Measurable (fun input : Lines × (Fin count → Parameters) =>
      M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon count bound input.1 input.2) := by
  induction count with
  | zero =>
      exact (measurable_fst.prodMk
        ((measurable_backwardZeroHistory (B).wellFormed.linePathWellFormed).comp measurable_fst)).prodMk measurable_const
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let X := Lines × (Fin (count + 1) → Parameters)
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := fun input : X => M.section14OriginalTreeSurfaceDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon input.1 (input.2 (Fin.last count))
      have hdraw : Measurable draw :=
        (M.measurable_section14OriginalTreeSurfaceDraw uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations index epsilon).comp
          (f := fun input : X => (input.1, input.2 (Fin.last count)))
          (measurable_fst.prodMk ((measurable_pi_apply (Fin.last count)).comp measurable_snd))
      let updated := fun input : X =>
        Function.update (Function.update input.1 owners.1 (draw input).2.1.2.1) owners.2 (draw input).2.1.2.2
      have hupdated : Measurable updated := by dsimp only [updated]; fun_prop
      let earlier := fun input : X => fun coordinate : Fin count => input.2 coordinate.castSucc
      have hearlier : Measurable earlier := by
        apply measurable_pi_lambda
        intro coordinate
        exact (measurable_pi_apply coordinate.castSucc).comp measurable_snd
      let previous := fun input : X => M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count (Nat.le_trans (Nat.le_succ count) bound) (updated input) (earlier input)
      have hprevious : Measurable previous := (ih (Nat.le_trans (Nat.le_succ count) bound)).comp
        (f := fun input : X => (updated input, earlier input)) (hupdated.prodMk hearlier)
      let current := fun input : X => Function.update input.1
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) (draw input).1
      have hcurrent : Measurable current := by dsimp only [current]; fun_prop
      let recorded := fun input : X => actualTopOutputPair schedule presentations index (current input)
      have hrecorded : Measurable recorded := (measurable_actualTopOutputPair schedule presentations index).comp (f := current) hcurrent
      have restored : Measurable (fun input : X =>
          Function.update (Function.update (previous input).1.1 owners.1 (recorded input).1) owners.2 (recorded input).2) := by fun_prop
      have history : Measurable (fun input : X => definition73GrowingHistoryAppend count
          ((previous input).1.2, (recorded input, (draw input).2.1.1))) :=
        (measurable_definition73GrowingHistoryAppend (M := (B).data.incidence) count).comp
          (f := fun input : X => ((previous input).1.2, (recorded input, (draw input).2.1.1)))
          (hprevious.fst.snd.prodMk (hrecorded.prodMk hdraw.snd.fst.fst))
      exact (restored.prodMk history).prodMk (hdraw.snd.snd.mul hprevious.snd)

/-- At positive diameter the surface expression is the entire existing
original reconstruction, including its history and all flux factors. -/
theorem section14OriginalTreeAngularRealization_eq_surface
    {epsilon : ℝ} (positive : 0 < epsilon)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Lines) (parameters : Fin count → Parameters) :
    M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters =
    M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
      have draw (index : Fin M.data.incidence.atomCount) (background : Lines) (point : Parameters) :
          M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations index epsilon background point =
          M.section14OriginalTreeSurfaceDraw uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations index epsilon background point :=
        section14AngularDraw_eq_surface _ _ positive _ _
      simp only [section14OriginalTreeAngularRealization, section14OriginalTreeSurfaceRealization, draw, ih]

end

end Boltzmann.Molecule.LabeledMolecule
