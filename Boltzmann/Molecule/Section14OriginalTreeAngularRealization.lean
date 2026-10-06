module

public import Boltzmann.Molecule.Section14OriginalTreeAngularDraw
public import Boltzmann.Molecule.Section14OriginalTreePrefixSubstitution

/-!
# Section 14: finite angular reconstruction of the actual original tree

This deterministic finite recursion substitutes the already proved native
angular draw into the actual ordered owner writes. It retains the full
original top tuple, complete history, every signed clock and the product
of existing fluxes. It defines no measure or kernel. Identification with
the native integrated source is a separate theorem, not built into this map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal

noncomputable section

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

/-- Pure finite reconstruction: the original full top, complete past and
literal product of native fluxes, from one angular triple per actual atom. -/
def section14OriginalTreeAngularRealization (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.data.incidence.atomCount → Lines → (Fin count → Parameters) →
      (Lines × Definition73GrowingHistoryPrefix d (B).data.incidence count) × ℝ≥0∞
  | 0, _, base, _ => ((base, backwardZeroHistory (B).wellFormed.linePathWellFormed base), 1)
  | count + 1, bound, base, parameters =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon base (parameters (Fin.last count))
      let recorded := actualTopOutputPair schedule presentations index
        (Function.update base
          (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) draw.1)
      let previous := section14OriginalTreeAngularRealization epsilon count
        (Nat.le_trans (Nat.le_succ count) bound)
        (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2)
        (fun earlier => parameters earlier.castSucc)
      ((Function.update (Function.update previous.1.1 owners.1 recorded.1) owners.2 recorded.2,
        definition73GrowingHistoryAppend count (previous.1.2, (recorded, draw.2.1.1))),
        draw.2.2 * previous.2)

/-- Joint measurability includes the complete background and every finite
angular parameter. Earlier reconstruction sees the actual updated background. -/
theorem measurable_section14OriginalTreeAngularRealization (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) :
    Measurable (fun input : Lines × (Fin count → Parameters) =>
      M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon count bound input.1 input.2) := by
  induction count with
  | zero =>
      exact (measurable_fst.prodMk
        ((measurable_backwardZeroHistory (B).wellFormed.linePathWellFormed).comp measurable_fst)).prodMk measurable_const
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let X := Lines × (Fin (count + 1) → Parameters)
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := fun input : X => M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon input.1 (input.2 (Fin.last count))
      have hdraw : Measurable draw :=
        (M.measurable_section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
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
      let previous := fun input : X => M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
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

end

end Boltzmann.Molecule.LabeledMolecule
