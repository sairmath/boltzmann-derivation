module

public import Boltzmann.Molecule.Section14OriginalTreeAngularContinuation

/-!
# Section 14: the actual angular step with all earlier free inputs retained

The original anchor is independent of those earlier inputs. Exact current
pair and previous-background substitutions therefore put the entire native
joint test into the same complete continuation for every earlier tuple.
The earlier law remains the existing actual backwardPrefixKernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixJoint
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

/-- Exact actual C/O step at EACH earlier free tuple, in the common
background and full-history continuation needed for finite iteration. -/
theorem section14_lintegral_originalTree_active_free_step
    (index : Fin M.data.incidence.atomCount) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (base : Lines) (earlier : Fin index.val → PhasePoint d)
    {Q : Definition73LinePhaseConfiguration d (B).data.incidence ×
      Definition73GrowingHistoryPrefix d (B).data.incidence (index.val + 1) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
    let owners := actualBottomOwnerPair schedule presentations index
    let active := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
      (Nat.le_of_lt index.isLt) base earlier
    (∫⁻ phase : PhasePoint d, ∫⁻ history, Q (Function.update active freeLine phase, history)
      ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) (Function.update active freeLine phase)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let parameters := (time, (omega, velocity))
          let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations index epsilon base parameters
          let updated := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
          let previous := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
            (Nat.le_of_lt index.isLt) updated earlier
          draw.2.2 * ∫⁻ past,
            Q (M.section14OriginalTreeAngularContinue uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
              index epsilon base parameters (previous, past))
            ∂backwardPrefixKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon index.val
              (Nat.le_of_lt index.isLt) previous
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
  let owners := actualBottomOwnerPair schedule presentations index
  let active : Lines := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
    (Nat.le_of_lt index.isLt) base earlier
  let law := backwardPrefixKernel (d := d) schedule (B).wellFormed.linePathWellFormed presentations epsilon index.val
    (Nat.le_of_lt index.isLt)
  have source := M.section14_lintegral_originalTree_angular_draw uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index hd he active hQ
  refine source.trans ?_
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro omega
  apply lintegral_congr
  intro velocity
  let parameters : Parameters := (time, (omega, velocity))
  let draw := M.section14OriginalTreeAngularDraw uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base parameters
  let top : Lines := Function.update active freeLine draw.1
  let updated : Lines := Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
  let previous : Lines := M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
    (Nat.le_of_lt index.isLt) updated earlier
  let value := fun candidate : PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞) =>
    candidate.2.2 * ∫⁻ past,
      Q (Function.update active freeLine candidate.1, definition73GrowingHistoryAppend index.val
        (past, (actualTopOutputPair schedule presentations index (Function.update active freeLine candidate.1), candidate.2.1.1)))
      ∂law (Function.update (Function.update (Function.update active freeLine candidate.1)
        owners.1 candidate.2.1.2.1) owners.2 candidate.2.1.2.2)
  have drawEqual := M.section14OriginalTreeAngularDraw_active uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index epsilon base earlier parameters
  have previousEqual := M.section14OriginalTreeActiveTop_previous uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index base earlier draw.1 draw.2.1.2.1 draw.2.1.2.2
  have continuation (past : Definition73GrowingHistoryPrefix d (B).data.incidence index.val) :=
    M.section14OriginalTreeAngularContinue_active uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations index epsilon base earlier parameters past
  calc
    _ = value draw := congrArg value drawEqual
    _ = draw.2.2 * ∫⁻ past, Q (top, definition73GrowingHistoryAppend index.val
        (past, (actualTopOutputPair schedule presentations index top, draw.2.1.1))) ∂law previous :=
      congrArg (fun result : ℝ≥0∞ => draw.2.2 * result)
        (congrArg (fun input : Lines => ∫⁻ past, Q (top, definition73GrowingHistoryAppend index.val
          (past, (actualTopOutputPair schedule presentations index top, draw.2.1.1))) ∂law input) previousEqual)
    _ = _ := congrArg (fun result : ℝ≥0∞ => draw.2.2 * result)
      (lintegral_congr fun past => congrArg Q (continuation past).symm)

end

end Boltzmann.Molecule.LabeledMolecule
