module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBFiber

/-!
# The serial leaf's fixed carrier and the record of a two-sided cut

Locked arXiv:2408.07818v3, Definition 8.12 (printed pp. 71–72) at a cut whose
fixed output is a two-atom C–C `{33B}` leaf with one fixed top (at `F`) and
one fixed bottom (at `G`), and Proposition 9.3(2), Cases 1 and 2 with the
stated symmetry (pp. 79–81).

* The serial leaf's two fixed ends are exactly its fixed ends
  (`Geometry.topEdge_fixed`, `Geometry.bottomEdge_fixed`,
  `Geometry.fixed_cases`), its ordered chart reads them (`Geometry.chart_apply`),
  its density of the zero test vanishes (`Geometry.density_zero`), and its leaf
  integral is the density at the charted fixed tuple (`Geometry.leafIntegral_eq`,
  in the fiber file).
* `TwoSidedCut` collects the incidence facts of such a cut, in the literal
  output coordinates (no measure or law is a field): the new free bottom
  (`freeBottom`, the copy of `F`'s top bond at its upper atom), the
  reassembly of the parent's bottom ends from the other bottom ends of the two
  outputs (`bottomSplit`) with the reading identities in both directions, the
  copied top read at `freeBottom` (`copiedTop`), the causal independence of
  the copied bottom from the new free bottom (`causal`), and the recovery of
  regular parent states (`reverse`). The one-step law is proved from the same
  facts, keyed on the two fixed ends, in `MixedFixedRootCompositionThirtyThreeBNode`.

Nonclaims: the incidence facts are produced separately; no measure statement
and no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open GeneralCutRawStateRecovery MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

variable {d : ℕ}

/-! ## The serial leaf's fixed carrier -/

section Extras

variable {L : MoleculeData} {lwf : L.WellFormed}

theorem Geometry.topEdge_fixed (g : Geometry L lwf) : g.topEdge ∈ L.incidence.fixedEndEdges := by
  cases g with
  | bothSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape _).mpr (Or.inl rfl)
  | topSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape _).mpr (Or.inl rfl)
  | bottomSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape _).mpr (Or.inl rfl)

theorem Geometry.bottomEdge_fixed (g : Geometry L lwf) :
    g.bottomEdge.1 ∈ L.incidence.fixedEndEdges := by
  cases g with
  | bothSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape _).mpr (Or.inr rfl)
  | topSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape _).mpr (Or.inr rfl)
  | bottomSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape _).mpr (Or.inr rfl)

/-- The leaf's fixed ends are exactly its top and bottom copies. -/
theorem Geometry.fixed_cases (g : Geometry L lwf) (edge : L.incidence.Edge)
    (fixed : edge ∈ L.incidence.fixedEndEdges) : edge = g.topEdge ∨ edge = g.bottomEdge.1 := by
  cases g with
  | bothSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape edge).mp fixed
  | topSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape edge).mp fixed
  | bottomSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      exact (fixed_shape edge).mp fixed

theorem Geometry.chart_apply (g : Geometry L lwf)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    g.chart d fixed =
      (fixed ⟨g.topEdge, g.topEdge_fixed⟩, fixed ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩) := by
  cases g <;> rfl

theorem Geometry.density_zero (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d) (pair : PhasePoint d × PhasePoint d) :
    g.density d epsilon omega0 (fun _ => 0) pair = 0 := by
  cases g with
  | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact opposed_densityZero L lwf F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty epsilon omega0 pair
  | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact crossBottom_densityZero L lwf F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty epsilon omega0 pair
  | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact crossTop_densityZero L lwf F G different exhaustive
        (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty hCF hCG) bond bondForm uniqueBond
        (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
          uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
        noEmpty epsilon omega0 pair

theorem collisionNormal_nonempty (hd : 0 < d) : Nonempty (HardSphere.CollisionNormal d) :=
  ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), by simp⟩⟩

end Extras

/-! ## The incidence facts of a two-sided cut -/

section Cut

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "awf" => generalCutOutputData_wellFormed data wf selection true
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false

/-- The literal incidence facts of a two-sided `{33B}` cut (see the module
docstring). Every field is a combinatorial or regular-contact statement about
the SAME cut; none is a source law. -/
structure TwoSidedCut (full : data.IsFull) (g : Geometry (Out data wf selection false) bwf) :
    Type where
  /-- The new bottom end of the free output. -/
  freeBottom : (Out data wf selection true).incidence.BottomEnd
  /-- The parent's bottom ends are the other bottom ends of the outputs. -/
  bottomSplit : data.incidence.BottomEnd ≃
    {edge : (Out data wf selection true).incidence.BottomEnd // edge ≠ freeBottom} ⊕
      {edge : (Out data wf selection false).incidence.BottomEnd // edge ≠ g.bottomEdge}
  readFree : ∀ {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {edge : (Out data wf selection true).incidence.BottomEnd // edge ≠ freeBottom}),
    (generalCutOutputState data wf selection true
        (generalCutOriginalState hp ha selection state)).1 edge.1.1 =
      state.1 (bottomSplit.symm (Sum.inl edge)).1
  readLeaf : ∀ {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {edge : (Out data wf selection false).incidence.BottomEnd // edge ≠ g.bottomEdge}),
    (generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state)).1 edge.1.1 =
      state.1 (bottomSplit.symm (Sum.inr edge)).1
  recoverFree : ∀ {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
    (fixed : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence)
    (edge : {edge : (Out data wf selection true).incidence.BottomEnd // edge ≠ freeBottom}),
    (recoverOriginalCutPair data wf selection d (free, fixed)).1
        (bottomSplit.symm (Sum.inl edge)).1 = free.1 edge.1.1
  recoverLeaf : ∀ {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
    (fixed : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence)
    (edge : {edge : (Out data wf selection false).incidence.BottomEnd // edge ≠ g.bottomEdge}),
    (recoverOriginalCutPair data wf selection d (free, fixed)).1
        (bottomSplit.symm (Sum.inr edge)).1 = fixed.1 edge.1.1
  copiedTop : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    copiedBoundary data wf selection full d free ⟨g.topEdge, g.topEdge_fixed⟩ =
      free.1 freeBottom.1
  causal : ∀ {d : ℕ} (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d
      (Out data wf selection true).incidence),
    (∀ atom, first ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, second ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : {edge : (Out data wf selection true).incidence.BottomEnd // edge ≠ freeBottom},
      first.1 edge.1.1 = second.1 edge.1.1) →
    copiedBoundary data wf selection full d first ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩ =
      copiedBoundary data wf selection full d second ⟨g.bottomEdge.1, g.bottomEdge_fixed⟩
  reverse : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
    (fixed : Definition73AllEdgeRealAssociatedVariables d (Out data wf selection false).incidence),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : Definition73FixedEdge (Out data wf selection false).incidence,
      fixed.1 edge.val = copiedBoundary data wf selection full d free edge) →
    ∀ atom, recoverOriginalCutPair data wf selection d (free, fixed) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon

end Cut

/-! ## A reading lemma for joined bottom tuples -/

section Law

theorem joinAt_ne {M : RawIncidence} (edge : M.BottomEnd)
    (pair : PhasePoint d × ({other : M.BottomEnd // other ≠ edge} → PhasePoint d))
    {other : M.BottomEnd} (different : other ≠ edge) :
    joinAt edge pair other = pair.2 ⟨other, different⟩ := by
  simp only [joinAt, dite_eq_right different]

end Law

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
