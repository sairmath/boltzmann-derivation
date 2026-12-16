module

public import Boltzmann.Molecule.Section14AngularFluxBound
public import Boltzmann.Molecule.Section14OriginalTreeAngularRawReaders

/-!
# Section 14: all native fluxes are bounded by original top-pair speeds

Finite induction bounds the literal reconstructed flux product by the
same full history's recorded relative speeds. The actual terminal chart
then reads this product in the original raw atom/top-edge labels. No
source density, contact support or AE premise is required for this bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor RegularJointBackwardAssembly FixedTopSlotSurface
open scoped ENNReal BigOperators

noncomputable section

private def pairMajorant {d : ℕ} (pair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖pair.1.2 - pair.2.2‖)

private theorem append_majorants {N : RawIncidence} {d count : ℕ}
    (past : Definition73GrowingHistoryPrefix d N count) (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    (∏ index : Fin (count + 1), pairMajorant (((definition73GrowingHistoryAppend count (past, (pair, time))).2 index).1)) =
      pairMajorant pair * ∏ index : Fin count, pairMajorant ((past.2 index).1) := by
  rw [Fin.prod_univ_castSucc]
  simp only [definition73GrowingHistoryAppend, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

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

/-- The complete native flux product is bounded by the relative speeds
recorded in the SAME complete finite history, for every angular tuple. -/
theorem section14OriginalTreeAngularRealization_flux_le (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) (base : Lines) (parameters : Fin count → Parameters) :
    let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon count bound base parameters
    realized.2 ≤ ∏ index : Fin count,
      ENNReal.ofReal (1 + ‖(realized.1.2.2 index).1.1.2 - (realized.1.2.2 index).1.2.2‖) := by
  induction count generalizing base with
  | zero => simp only [section14OriginalTreeAngularRealization, Finset.univ_eq_empty, Finset.prod_empty, le_refl]
  | succ count ih =>
      let index : Fin M.data.incidence.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let owners := actualBottomOwnerPair schedule presentations index
      let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index epsilon base (parameters (Fin.last count))
      let recorded := actualTopOutputPair schedule presentations index (Function.update base
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) draw.1)
      let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
      let earlier := fun coordinate : Fin count => parameters coordinate.castSucc
      let oldBound := Nat.le_trans (Nat.le_succ count) bound
      let previous := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon count oldBound updated earlier
      have pair := M.section14OriginalTree_free_update_pair uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations index base draw.1
      have step : draw.2.2 ≤ pairMajorant recorded :=
        (section14AngularDraw_flux_le ((B).data.incidence.atomKind (schedule.atomAt index))
          (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
          epsilon (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index))
          (parameters (Fin.last count))).trans_eq (congrArg pairMajorant pair.symm)
      have past := ih oldBound updated earlier
      exact (mul_le_mul' step past).trans_eq (append_majorants previous.1.2 recorded draw.2.1.1).symm

/-- The full angular weight is bounded by the product over every ORIGINAL
raw atom's actual ordered outgoing pair. No atom or original edge is lost. -/
theorem section14OriginalTreeAngularRealization_raw_flux_le (epsilon : ℝ) (base : Lines)
    (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      epsilon M.data.incidence.atomCount le_rfl base parameters
    let state := terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2
    realized.2 ≤ ∏ atom : (B).data.incidence.Atom,
      ENNReal.ofReal (1 + ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
        (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖) := by
  let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    epsilon M.data.incidence.atomCount le_rfl base parameters
  let state := terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2
  let atAtom := fun atom : (B).data.incidence.Atom => pairMajorant ((presentations atom).kernelOutputCoordinates state).1
  have coordinates : (∏ index : Fin M.data.incidence.atomCount, pairMajorant ((realized.1.2.2 index).1)) =
      ∏ index : Fin M.data.incidence.atomCount, atAtom (schedule.atomAt index) := by
    apply Finset.prod_congr rfl
    intro index _
    exact (congrArg (fun output : Definition73LocalPhaseTimeOutput d => pairMajorant output.1)
      (section14_terminal_raw_output schedule (B).wellFormed.linePathWellFormed presentations realized.1.2 index)).symm
  exact (M.section14OriginalTreeAngularRealization_flux_le uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    epsilon M.data.incidence.atomCount le_rfl base parameters).trans_eq (coordinates.trans (schedule.atomAt.prod_comp atAtom))

end

end Boltzmann.Molecule.LabeledMolecule
