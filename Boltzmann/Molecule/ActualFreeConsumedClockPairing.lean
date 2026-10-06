module

public import Boltzmann.Molecule.ActualFreeSelectedNeighborOrder
public import Boltzmann.Molecule.Definition814ActualStarVectorMeasureGluing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual free-child consumed-chain law on native STAR and clock coordinates

Each actual affected class carries the independently recursive residual-Dirac
chain in its stable selected-bond order. The untouched native volume and all
class chains are then put on the actual child STAR carrier by its exact
coordinate equivalence. The measure is not defined using the old free vector
source, its desired diagonal normalization, or a supplied source identity.

The actual inherited mask rows are linked to the recursive chain's consecutive
coordinates by the stable-order and native residual theorems. The existing
coefficient-one normalization compares the two genuine chain constructions.
Full signed clocks and arbitrary real joint tests are retained by a measurable
equivalence; no completed contact operator or separate fixed-parameter limit
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFreeConsumedClockPairing

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts SelectedBondConditionalMeasure
open RawIncidence.OvSegment.OriginalChainBranchResidual
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualCutStarVectorSplit ActualClassConditionalMeasure ActualCutClassProduct
open ActualStarVectorMeasureGluing ActualFreeConsumedBranchEquiv
open ActualFreeConsumedNativeResidual ActualFreeSelectedNeighborOrder
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "Class" => AffectedOriginalClass hp selection
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "UF" d => UntouchedOnSide data wf selection true → PhasePoint d
local notation "BF" d => VectorPhaseBlocksOnSide data wf selection d true
local notation "TF" => Definition73RealAtomTimes (Free)

/-- The stable actual free order, with nonemptiness derived from the actual
anchor. Its codomain labels literal original bonds on this actual child. -/
def freeNativeChainOrder (c : Class) :
    Fin ((selectedBondList (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c)).length - 1 + 1) ≃
      BondOnSide data wf selection true c :=
  (selectedChainOrder (canonicalOriginalSegment hp c.val)
    (freeBondFinset data wf selection c)
    (freeBondFinset_nonempty data wf selection c)).trans
      (freeBondFinsetSubtypeEquiv data wf selection c)

private theorem freeNativeChainOrder_apply (c : Class)
    (index : Fin ((selectedBondList (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c)).length - 1 + 1)) :
    freeNativeChainOrder data wf selection c index =
      freeBondFinsetSubtypeEquiv data wf selection c
        (selectedOrder (canonicalOriginalSegment hp c.val)
          (freeBondFinset data wf selection c)
          ⟨index.val, by
            have positive := selectedBondList_length_pos
              (canonicalOriginalSegment hp c.val) (freeBondFinset data wf selection c)
              (freeBondFinset_nonempty data wf selection c)
            have bound := index.isLt
            omega⟩) := by
  have castValue {first second : ℕ} (equal : first = second) (i : Fin first) :
      ((Equiv.cast (congrArg Fin equal)) i).val = i.val := by
    subst second
    rfl
  unfold freeNativeChainOrder selectedChainOrder
  apply congrArg (freeBondFinsetSubtypeEquiv data wf selection c)
  apply congrArg (selectedOrder (canonicalOriginalSegment hp c.val)
    (freeBondFinset data wf selection c))
  apply Fin.ext
  exact castValue (by
    have positive := selectedBondList_length_pos
      (canonicalOriginalSegment hp c.val) (freeBondFinset data wf selection c)
      (freeBondFinset_nonempty data wf selection c)
    omega) index

/-- Every literal inherited consumed row is the consecutive native chain
difference on arbitrary actual STAR inputs, including all fixed parameters
and signed clocks. The printed orientation is upper minus lower; the recursive
translated zero-Dirac uses lower minus upper, with the same exact zero fiber. -/
theorem freeNativeChain_row_residual
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (c : Class)
    (index : Fin ((selectedBondList (canonicalOriginalSegment hp c.val)
      (freeBondFinset data wf selection c)).length - 1))
    (d : ℕ) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d (Free))
    (input : Definition73RealAssociatedVariables d (Free)) :
    let row := (freeChainNeighborEquivInheritedRows data wf selection p ⟨c, index⟩).val
    let pA := generalCutOutputBranchPresentationFamily data wf selection true
      (generalCutOriginalBranchPresentationFamily hp wf.parentAcyclic selection p)
    branchPrintedResidual pA epsilon
        (definition73GlueFixedPhase d (Free) fixed input.1, input.2) row =
      input.1 (starBlocksOutputEquiv data wf selection true
        (Sum.inr ⟨c, freeNativeChainOrder data wf selection c index.castSucc⟩)) -
      input.1 (starBlocksOutputEquiv data wf selection true
        (Sum.inr ⟨c, freeNativeChainOrder data wf selection c index.succ⟩)) := by
  intro row pA
  let entry := freeChainNeighborOriginal data wf selection p ⟨c, index⟩
  have residual := free_row_native_residual data wf selection p entry
    d epsilon fixed input
  change branchPrintedResidual pA epsilon
      (definition73GlueFixedPhase d (Free) fixed input.1, input.2) row =
    input.1 (starBlocksOutputEquiv data wf selection true
      (Sum.inr ⟨c, freeRowTopBond data wf selection p entry⟩)) -
    input.1 (starBlocksOutputEquiv data wf selection true
      (Sum.inr ⟨c, freeRowBottomBond data wf selection p entry⟩)) at residual
  have bonds := freeChainNeighbor_native_bonds data wf selection p c index
  dsimp only at bonds
  rw [bonds.1, bonds.2] at residual
  rw [freeNativeChainOrder_apply, freeNativeChainOrder_apply]
  exact residual

/-- Genuine recursive residual integrations on the actual class coordinates,
retaining one native phase-volume root, not a probability root. -/
def freeNativeClassMeasure (d : ℕ) (c : Class) :
    Measure (BondOnSide data wf selection true c → PhasePoint d) :=
  definition814ChainMeasureOnCarrier (d := d) (freeNativeChainOrder data wf selection c)

private theorem freeNativeClassMeasure_eq_actual (d : ℕ) (c : Class) :
    freeNativeClassMeasure data wf selection d c =
      actualFreeChainMeasure data wf selection d c := by
  rw [freeNativeClassMeasure, definition814ChainMeasureOnCarrier_eq_diagonal,
    actualFreeChainMeasure_eq_diagonal]

/-- Independent actual STAR partial law: untouched native volume times the
recursive chain for every actual class, in the child's actual STAR chart. -/
def freeNativeStarMeasure (d : ℕ) :
    Measure (Definition73StarPhaseConfiguration d (Free)) :=
  ((volume : Measure (UF d)).prod
    (Measure.pi (freeNativeClassMeasure data wf selection d))).map
      (vectorStarPhaseEquiv data wf selection d true)

/-- Equality follows from exact normalization of independently constructed
chains. Coinciding supports alone would not supply this identity. -/
theorem map_freeVectorBlock_eq_nativeStar (d : ℕ) :
    (freeVectorBlockMeasure data wf selection d).map
        (vectorStarPhaseEquiv data wf selection d true) =
      freeNativeStarMeasure data wf selection d := by
  have classMeasures : Measure.pi (freeNativeClassMeasure data wf selection d) =
      freeClassChainProduct data wf selection d := by
    unfold freeClassChainProduct
    congr 1
    funext c
    exact freeNativeClassMeasure_eq_actual data wf selection d c
  unfold freeNativeStarMeasure
  rw [classMeasures]
  rfl

private instance phaseVolume_sigmaFinite (d : ℕ) :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance clockVolume_sigmaFinite : SigmaFinite (volume : Measure TF) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The actual STAR chart together with the identity on every signed clock. -/
def freeNativeClockChart (d : ℕ) :
    ((BF d) × TF) ≃ᵐ Definition73RealAssociatedVariables d (Free) :=
  MeasurableEquiv.prodCongr (vectorStarPhaseEquiv data wf selection d true)
    (MeasurableEquiv.refl TF)

/-- The native partial source retains the complete signed clock volume. -/
theorem map_freeVectorClock_eq_native (d : ℕ) :
    ((freeVectorBlockMeasure data wf selection d).prod (volume : Measure TF)).map
        (freeNativeClockChart data wf selection d) =
      (freeNativeStarMeasure data wf selection d).prod (volume : Measure TF) := by
  letI := sigmaFinite_freeVectorBlockMeasure data wf selection d
  have mapped := Measure.map_prod_map (freeVectorBlockMeasure data wf selection d)
    (volume : Measure TF) (vectorStarPhaseEquiv data wf selection d true).measurable
      (MeasurableEquiv.refl TF).measurable
  rw [map_freeVectorBlock_eq_nativeStar data wf selection d] at mapped
  have refl_eq : (MeasurableEquiv.refl TF : TF → TF) = id := rfl
  rw [refl_eq, Measure.map_id] at mapped
  exact mapped.symm

/-- SAME real test on the actual free STAR/full-clock carrier. Measurable
equivalence transports the total Bochner integral without adding an L1 input. -/
theorem integral_freeVectorClock_eq_native (d : ℕ)
    (F : Definition73RealAssociatedVariables d (Free) → ℝ) :
    (∫ outer : (BF d) × TF,
      F (vectorStarReader data wf selection d true outer.1, outer.2)
        ∂(freeVectorBlockMeasure data wf selection d).prod (volume : Measure TF)) =
      ∫ input, F input
        ∂(freeNativeStarMeasure data wf selection d).prod (volume : Measure TF) := by
  rw [← map_freeVectorClock_eq_native data wf selection d, integral_map_equiv]
  rfl

end
end Boltzmann.Molecule.ActualFreeConsumedClockPairing
