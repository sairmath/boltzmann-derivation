module

public import Boltzmann.Molecule.ActualFinitePrefixRadialReadback
public import Boltzmann.Molecule.ActualPrefixAngularMeasure

/-!
# The actual polar replacement is the attached successor integrand

The whole original clock function commutes with the next update, because
the actual next terminal's original atom does not occur in the earlier
prefix. The angular equivalence then gives the exact successor state and
complete accumulated weight. The final pointwise equality retains the
same vector extraction mask, residual tuple, fixed values, signed clocks,
remaining original factors and joint test. One radius Jacobian occurs.

This is pointwise finite execution, not a source/measure or limit theorem.
No incoming-pair alignment, measurability, positivity or source premise is
needed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPrefixPolarAppend

open Classical Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor ActualTerminalLocalLaws
open ActualTreeConsumedMasks ActualOrderedNativeElimination ActualJointZeroAnchor
open ActualOrderedComplementZero ActualNativePolarPrefix ActualFinitePrefixIntegral
open ActualFinitePrefixRadialReadback ActualPrefixFreshness
open ActualAttachedPrefixSuccessor ActualPrefixAngularMeasure FiniteOriginalRadialRemainder
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}

/-- The actual next original clock update commutes with the ENTIRE earlier
clock fold. The distinct atom labels are proved from the actual enumeration. -/
theorem prefixClocks_update_next
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d)
    (times : data.incidence.Atom → ℝ) (time : ℝ) :
    let next := (selectedExecutionOrder tree active)[m]'hasNext
    let originalAtom := terminalAtomSigmaEquiv tree ⟨next.val, atom next⟩
    prefixClocks tree active atom d m theta (Function.update times originalAtom time) =
      Function.update (prefixClocks tree active atom d m theta times) originalAtom time := by
  intro next originalAtom
  let advance := fun (current : data.incidence.Atom → ℝ) (i : PrefixIndex tree active m) =>
    Function.update current (terminalAtomSigmaEquiv tree ⟨i.val.val, atom i.val⟩) (theta i).2.1
  let replace := fun current : data.incidence.Atom → ℝ =>
    Function.update current originalAtom time
  have different (i : PrefixIndex tree active m) :
      originalAtom ≠ terminalAtomSigmaEquiv tree ⟨i.val.val, atom i.val⟩ := by
    intro equal
    have sameTerminal : next.val = i.val.val :=
      congrArg Sigma.fst ((terminalAtomSigmaEquiv tree).injective equal)
    have same : next = i.val := Subtype.ext sameTerminal
    apply (actualPrefix_next_fresh_and_earlier tree active m hasNext).1
    change next ∈ (List.take m (selectedExecutionOrder tree active)).toFinset
    rw [same]
    exact List.mem_toFinset.mpr i.property
  have commute (current : data.incidence.Atom → ℝ) (i : PrefixIndex tree active m) :
      advance (replace current) i = replace (advance current i) :=
    Function.update_comm (different i) time (theta i).2.1 current
  exact List.foldl_hom replace (g₁ := advance) (g₂ := advance)
    (l := ((selectedExecutionOrder tree active).take m).attach) (init := times) commute

/-- With the actual successor angular tuple, the original clock function
is exactly the old fold with its next original clock replaced at the input. -/
theorem prefixClocks_polar_append
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d) (nextAngular : Angular d)
    (times : data.incidence.Atom → ℝ) :
    let next := (selectedExecutionOrder tree active)[m]'hasNext
    let thetaSucc := prefixAngularEquiv tree active m hasNext d (theta, nextAngular)
    prefixClocks tree active atom d (m + 1) thetaSucc times =
      prefixClocks tree active atom d m theta
        (Function.update times (terminalAtomSigmaEquiv tree ⟨next.val, atom next⟩)
          nextAngular.2.1) := by
  intro next thetaSucc
  have previous : (fun i : PrefixIndex tree active m =>
      thetaSucc (prefixIndexInclusion tree active m i)) = theta :=
    funext (prefixAngularEquiv_previous tree active m hasNext d theta nextAngular)
  have nextRead : thetaSucc (nextPrefixIndex tree active m hasNext) = nextAngular :=
    prefixAngularEquiv_next tree active m hasNext d theta nextAngular
  have append := prefixClocks_succ tree active atom d m hasNext thetaSucc times
  dsimp only at append
  rw [previous, nextRead] at append
  exact append.trans (prefixClocks_update_next tree active atom d m hasNext theta times
    nextAngular.2.1).symm

/-- Complete successor tuple and weight, with the polar phase inserted
into the SAME original spectator tuple before the old prefix reconstruction. -/
theorem prefixReconstruction_polar_append
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d) (nextAngular : Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) :
    let next := (selectedExecutionOrder tree active)[m]'hasNext
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming next, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing next⟩
    let rebuild := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta
    let anchor := residualOffset tree active outgoing d (Sum.inr (copy next).1.val) residual +
      (rebuild spectators).1 (spectatorRetraction tree active incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr (copy next).1.val))
    let phase : PhasePoint d :=
      (anchor.1 + nextAngular.2.1 • (anchor.2 - nextAngular.1) -
        nextAngular.2.2.1.val • (nextAngular.2.2.2 : Velocity d), nextAngular.1)
    let weight := ENNReal.ofReal (nextAngular.2.2.1.val ^ (d - 1)) *
      (radial (terminalAtomSigmaEquiv tree ⟨next.val, atom next⟩)
        (nextAngular.2.2.1.val - epsilon) *
        (ENNReal.ofReal (nextAngular.2.2.1.val / epsilon) * ENNReal.ofReal
          (-min (⟪anchor.2 - nextAngular.1, (nextAngular.2.2.2 : Velocity d)⟫_ℝ) 0)))
    prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual (m + 1)
      (prefixAngularEquiv tree active m hasNext d (theta, nextAngular)) spectators =
      ((rebuild (Function.update spectators selected phase)).1,
        (rebuild spectators).2 * weight) := by
  intro next selected rebuild anchor phase weight
  let thetaSucc := prefixAngularEquiv tree active m hasNext d (theta, nextAngular)
  have previous : (fun i : PrefixIndex tree active m =>
      thetaSucc (prefixIndexInclusion tree active m i)) = theta :=
    funext (prefixAngularEquiv_previous tree active m hasNext d theta nextAngular)
  have nextRead : thetaSucc (nextPrefixIndex tree active m hasNext) = nextAngular :=
    prefixAngularEquiv_next tree active m hasNext d theta nextAngular
  have append := prefixReconstruction_succ tree active incoming outgoing different ownIncoming
    ownOutgoing atom copy d epsilon radial residual m hasNext thetaSucc spectators
  dsimp only at append
  rw [previous, nextRead] at append
  change prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
    atom copy d epsilon radial residual (m + 1) thetaSucc spectators =
      (Function.update (rebuild spectators).1 selected phase,
        (rebuild spectators).2 * weight) at append
  have commute := (actualPrefix_next_source_readback tree active incoming outgoing different
    ownIncoming ownOutgoing atom copy d epsilon radial residual m hasNext theta spectators
    (fun _ => 0)).2.1 phase
  have phaseRead := congrArg Prod.fst commute
  exact append.trans (congrArg (fun sp => (sp, (rebuild spectators).2 * weight)) phaseRead.symm)

/-- The literal pointwise C2079 polar integrand is the actual successor
integrand. This retains both original vector branches through the unchanged
extraction mask, the full residual product and SAME arbitrary joint Q. -/
theorem actualPrefix_polar_integrand_eq_succ
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d) (nextAngular : Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (times : data.incidence.Atom → ℝ) :
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming next, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing next⟩
    let extracted := (order.take m).toFinset.image originalAtom
    let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
      (fun i : ↥active => (originalAtom i, true))
    let rebuild := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta
    let anchor := residualOffset tree active outgoing d (Sum.inr (copy next).1.val) residual +
      (rebuild spectators).1 (spectatorRetraction tree active incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr (copy next).1.val))
    let phase : PhasePoint d :=
      (anchor.1 + nextAngular.2.1 • (anchor.2 - nextAngular.1) -
        nextAngular.2.2.1.val • (nextAngular.2.2.2 : Velocity d), nextAngular.1)
    let chart := simultaneousResidualChart tree active incoming outgoing different
      ownIncoming ownOutgoing d
    let original := (allEdgeReader tree d fixed (rootBlockReader tree d
      (chart.symm (residual, (rebuild (Function.update spectators selected phase)).1))),
      prefixClocks tree active atom d m theta
        (Function.update times (originalAtom next) nextAngular.2.1))
    let thetaSucc := prefixAngularEquiv tree active m hasNext d (theta, nextAngular)
    let successor := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual (m + 1) thetaSucc spectators
    let originalSucc := (allEdgeReader tree d fixed
      (rootBlockReader tree d (chart.symm (residual, successor.1))),
      prefixClocks tree active atom d (m + 1) thetaSucc times)
    let vectorProduct := ∏ i : ↥active, vectors (originalAtom i) true (residual i)
    ENNReal.ofReal (nextAngular.2.2.1.val ^ (d - 1)) *
      (radial (originalAtom next) (nextAngular.2.2.1.val - epsilon) *
        (ENNReal.ofReal (nextAngular.2.2.1.val / epsilon) * ENNReal.ofReal
          (-min (⟪anchor.2 - nextAngular.1, (nextAngular.2.2.2 : Velocity d)⟫_ℝ) 0)) *
        ((rebuild spectators).2 * (vectorProduct *
          remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
            (insert (originalAtom next) extracted) Q original))) =
      successor.2 * (vectorProduct *
        remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
          ((order.take (m + 1)).toFinset.image originalAtom) Q originalSucc) := by
  intro order next originalAtom selected extracted extractionMask rebuild anchor phase chart
    original thetaSucc successor originalSucc vectorProduct
  let weight := ENNReal.ofReal (nextAngular.2.2.1.val ^ (d - 1)) *
    (radial (originalAtom next) (nextAngular.2.2.1.val - epsilon) *
      (ENNReal.ofReal (nextAngular.2.2.1.val / epsilon) * ENNReal.ofReal
        (-min (⟪anchor.2 - nextAngular.1, (nextAngular.2.2.2 : Velocity d)⟫_ℝ) 0)))
  have rebuilt : successor =
      ((rebuild (Function.update spectators selected phase)).1,
        (rebuild spectators).2 * weight) :=
    prefixReconstruction_polar_append tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m hasNext theta nextAngular spectators
  have clock := prefixClocks_polar_append tree active atom d m hasNext theta nextAngular times
  have phaseRead := congrArg
    (fun value : ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) ×
      ℝ≥0∞ => value.1) rebuilt
  change successor.1 = (rebuild (Function.update spectators selected phase)).1 at phaseRead
  have state : originalSucc = original :=
    Prod.ext (congrArg (fun sp => allEdgeReader tree d fixed
      (rootBlockReader tree d (chart.symm (residual, sp)))) phaseRead) clock
  have setSucc : (order.take (m + 1)).toFinset.image originalAtom =
      insert (originalAtom next) extracted :=
    (actualPrefix_extracted_sets_succ tree active incoming outgoing different ownIncoming
      ownOutgoing atom m hasNext).2
  have remainder : remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
      ((order.take (m + 1)).toFinset.image originalAtom) Q originalSucc =
      remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
        (insert (originalAtom next) extracted) Q original := by
    rw [setSucc, state]
  calc
    _ = ((rebuild spectators).2 * weight) * (vectorProduct *
        remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
          (insert (originalAtom next) extracted) Q original) := by
      dsimp only [weight]
      ac_rfl
    _ = _ := congrArg₂ (fun w r : ℝ≥0∞ => w * (vectorProduct * r))
      (congrArg Prod.snd rebuilt).symm remainder.symm

end

end Boltzmann.Molecule.ActualPrefixPolarAppend
