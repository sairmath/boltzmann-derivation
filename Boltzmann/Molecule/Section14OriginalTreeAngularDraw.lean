module

public import Boltzmann.Molecule.Section14AngularDraw
public import Boltzmann.Molecule.Section14OriginalTreeFreeAngular

/-!
# Section 14: actual original-tree angular draw and its native source

The original tree determines the kind, anchored slot and anchor owner of
the already established angular tuple. The same complete actual backward
prefix identity is recorded with that tuple; no kernel is defined here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixJoint
open scoped ENNReal

noncomputable section

private theorem measurable_background_draw {ι : Type*} {d : ℕ}
    (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) (anchor : ι) :
    Measurable (fun point : (ι → PhasePoint d) × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      section14AngularDraw (d := d) kind slot epsilon (point.1 anchor) point.2) := by
  have reader : Measurable (fun point : (ι → PhasePoint d) × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      (point.1 anchor, point.2)) :=
    ((measurable_pi_apply (X := fun _ : ι => PhasePoint d) anchor).comp
      (measurable_fst : Measurable (Prod.fst : ((ι → PhasePoint d) ×
        (ℝ × (HardSphere.CollisionNormal d × Velocity d))) → (ι → PhasePoint d)))).prodMk measurable_snd
  exact (measurable_section14AngularDraw (d := d) kind slot epsilon).comp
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

/-- The existing angular draw with its kind, slot and anchor all read
from the same original tree and actual schedule. -/
def section14OriginalTreeAngularDraw {d : ℕ} (index : Fin M.data.incidence.atomCount) (epsilon : ℝ)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞) :=
  section14AngularDraw (d := d)
    ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon
    (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index))
    parameters

/-- Joint measurability in the actual entire background and native parameters. -/
theorem measurable_section14OriginalTreeAngularDraw {d : ℕ}
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ) :
    Measurable (fun point : Definition73LinePhaseConfiguration d M.data.incidence ×
      (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        index epsilon point.1 point.2) := by
  exact measurable_background_draw (ι := M.data.incidence.Line) (d := d)
    ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    epsilon
    (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)

/-- Original signed clocks are independent of every background phase. -/
theorem section14OriginalTreeAngularDraw_time {d : ℕ}
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    (M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      index epsilon base parameters).2.1.1 =
      match (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomKind (schedule.atomAt index) with
      | .C => -parameters.1 | .O => parameters.1 :=
  section14AngularDraw_time _ _ _ _ _

/-- The actual original free velocity retains precisely its own parameter norm. -/
theorem section14OriginalTreeAngularDraw_free_velocity_norm {d : ℕ}
    (index : Fin M.data.incidence.atomCount) (epsilon : ℝ)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    ‖(M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      index epsilon base parameters).1.2‖ = ‖parameters.2.2‖ :=
  section14AngularDraw_free_velocity_norm _ _ _ _ _

/-- Exact actual C/O free-top integration in the deterministic tuple
notation, retaining the full current input and complete prior history. -/
theorem section14_lintegral_originalTree_angular_draw {d : ℕ}
    (index : Fin M.data.incidence.atomCount) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    {Q : Definition73LinePhaseConfiguration d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence ×
      Definition73GrowingHistoryPrefix d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
    let owners := actualBottomOwnerPair schedule presentations index
    (∫⁻ phase : PhasePoint d,
      let top := Function.update base freeLine phase
      ∫⁻ history, Q (top, history)
        ∂backwardPrefixKernel schedule B.wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) top) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations index epsilon base (time, (omega, velocity))
          let top := Function.update base freeLine draw.1
          draw.2.2 * ∫⁻ past, Q (top, definition73GrowingHistoryAppend index.val
            (past, (actualTopOutputPair schedule presentations index top, draw.2.1.1)))
            ∂backwardPrefixKernel schedule B.wellFormed.linePathWellFormed presentations epsilon index.val
              (Nat.le_of_lt index.isLt)
              (Function.update (Function.update top owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2)
          ∂volume ∂HardSphere.collisionSphereMeasure d :=
  M.section14_lintegral_originalTree_free_step uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index hd he base hQ

end

end Boltzmann.Molecule.LabeledMolecule
