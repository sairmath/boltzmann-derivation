module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSiteCopied
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBFacts

/-!
# The incidence facts of every two-ends `{33B}` cut

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.12 (printed pp. 68–72).

`TwoEndsFacts` is the `TwoSiteFacts` bookkeeping keyed on the literal
`TwoEndsData` of the fixed leaf (two collision atoms `F` above `G`, one bond,
fixed top at `F`, fixed bottom at `G`, no slot fixed), so that it applies to
the serial leaves of `Geometry` and to the nonserial printed Case 3 alike.

* `twoEndsFacts`: for EVERY actual cut of a FULL parent whose fixed output
  carries `TwoEndsData`, the seven facts are produced: the new free bottom
  end (`freeBottom`, the free copy of the bond `e₀` at the fixed top), the
  inherited bottom ends of both outputs, the copied top, the causality of the
  copied bottom, and the reverse regular-contact correspondence.
* `Geometry.twoEnds`: the `TwoEndsData` of each of the three serial
  constructors, with `Geometry.twoEnds_topEdge`/`Geometry.twoEnds_bottomEdge`.
* `twoSiteFacts`: the requested `TwoSiteFacts` for every serial `{33B}` cut,
  with no hypothesis beyond the cut, the fullness of the parent and the leaf
  geometry.

Nonclaims: no measure, law or estimate; the one-step law itself is assembled
from these facts elsewhere (`TwoSiteFacts.toCut`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutInheritedEnds
open GeneralCutRawStateRecovery GeneralCutOutputBoundaryKernels ActualNativeFreeSpine

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

section Facts

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "awf" => generalCutOutputData_wellFormed data wf selection true
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- The new/inherited bottom ends of a two-ends cut and its regular-contact
facts, keyed on the literal `TwoEndsData` of the fixed leaf (the same seven
fields as `TwoSiteFacts`). -/
structure TwoEndsFacts (full : data.IsFull) (ends : TwoEndsData (Out data wf selection false)) :
    Type where
  freeBottom : (OutT).BottomEnd
  freeBottom_new : ∀ original : data.incidence.BottomEnd,
    generalCutOutputBottomEndDecoder data wf selection true freeBottom ≠
      generalCutBottomEndEmbedding hp ha selection original
  free_inherited : ∀ edge : (OutT).BottomEnd, edge ≠ freeBottom →
    ∃ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true edge =
        generalCutBottomEndEmbedding hp ha selection original
  leaf_inherited : ∀ edge : (OutF).BottomEnd, edge ≠ ends.bottomEdge →
    ∃ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection false edge =
        generalCutBottomEndEmbedding hp ha selection original
  copiedTop : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT)),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    copiedBoundary data wf selection full d free ⟨ends.topEdge, ends.topEdge_fixed⟩ =
      free.1 freeBottom.1
  causal : ∀ {d : ℕ} (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d (OutT)),
    (∀ atom, first ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, second ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom},
      first.1 edge.1.1 = second.1 edge.1.1) →
    copiedBoundary data wf selection full d first ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩ =
      copiedBoundary data wf selection full d second ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩
  reverse : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF)),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : Definition73FixedEdge (OutF),
      fixed.1 edge.val = copiedBoundary data wf selection full d free edge) →
    ∀ atom, recoverOriginalCutPair data wf selection d (free, fixed) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon

/-- **The incidence facts of every two-ends cut of a full parent.** -/
def twoEndsFacts (full : data.IsFull) (ends : TwoEndsData (Out data wf selection false)) :
    TwoEndsFacts data wf selection full ends where
  freeBottom := ends.freeBottom full
  freeBottom_new := ends.freeBottom_new full
  free_inherited := ends.free_inherited full
  leaf_inherited := ends.leaf_inherited
  copiedTop := fun epsilon free regular => ends.copiedTop full epsilon free regular
  causal := fun epsilon first second firstRegular secondRegular agree =>
    ends.causal full epsilon first second firstRegular secondRegular agree
  reverse := fun epsilon free fixed freeRegular fixedRegular copied =>
    twoSite_recovered_regular data wf selection full ends.allC (canonicalFamily wf)
      (canonicalFamily awf) (canonicalFamily bwf) epsilon free fixed freeRegular fixedRegular
      copied

theorem twoEndsFacts_freeBottom (full : data.IsFull)
    (ends : TwoEndsData (Out data wf selection false)) :
    (twoEndsFacts data wf selection full ends).freeBottom = ends.freeBottom full := rfl

variable {data wf selection}

/-- Re-key two-ends facts on any leaf geometry with the same two fixed ends. -/
def TwoEndsFacts.toTwoSiteFacts {full : data.IsFull}
    {ends : TwoEndsData (Out data wf selection false)}
    (facts : TwoEndsFacts data wf selection full ends)
    (g : Geometry (Out data wf selection false) bwf)
    (topSame : g.topEdge = ends.topEdge) (bottomSame : g.bottomEdge = ends.bottomEdge) :
    TwoSiteFacts data wf selection full g where
  freeBottom := facts.freeBottom
  freeBottom_new := facts.freeBottom_new
  free_inherited := facts.free_inherited
  leaf_inherited := by
    rw [bottomSame]
    exact facts.leaf_inherited
  copiedTop := by
    intro d epsilon free regular
    have fixedSame : (⟨g.topEdge, g.topEdge_fixed⟩ : Definition73FixedEdge (OutF)) =
        ⟨ends.topEdge, ends.topEdge_fixed⟩ := Subtype.ext topSame
    rw [fixedSame]
    exact facts.copiedTop epsilon free regular
  causal := by
    intro d epsilon first second firstRegular secondRegular agree
    have valSame : g.bottomEdge.1 = ends.bottomEdge.1 := by rw [bottomSame]
    have fixedSame : (⟨g.bottomEdge.1, g.bottomEdge_fixed⟩ : Definition73FixedEdge (OutF)) =
        ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩ := Subtype.ext valSame
    rw [fixedSame]
    exact facts.causal epsilon first second firstRegular secondRegular agree
  reverse := facts.reverse

end Facts

/-! ## The two ends of the three serial geometries -/

section Serial

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The literal two-ends data of a serial `{33B}` leaf. -/
def Geometry.twoEnds (g : Geometry L lwf) : TwoEndsData L :=
  match g with
  | .bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      { F := F, G := G, different := different, exhaustive := exhaustive,
        kindF := hCF, kindG := hCG, bond := bond, bondForm := bondForm,
        uniqueBond := uniqueBond
        bondAtF := by
          rw [← firstBond]
          exact (presentations F).bottomEdgeAtSlot_incidence 0
        bondAtG := by
          rw [← secondBond]
          exact (presentations G).topEdgeAtSlot_incidence 0
        noEmpty := noEmpty
        topEdge := (presentations F).topEdgeAtSlot 0
        topPort := (presentations F).topPortAtSlot 0
        topPort_mem := (presentations F).topPortAtSlot_mem 0
        topPort_edge := rfl
        bottomEdge := ⟨(presentations G).bottomEdgeAtSlot 0,
          bottomSlot_isBottomEnd _ 0 ((fixed_shape _).mpr (Or.inr rfl))⟩
        bottomPort := (presentations G).bottomPortAtSlot 0
        bottomPort_mem := (presentations G).bottomPortAtSlot_mem 0
        bottomPort_edge := rfl
        fixed_shape := fixed_shape }
  | .topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      { F := F, G := G, different := different, exhaustive := exhaustive,
        kindF := hCF, kindG := hCG, bond := bond, bondForm := bondForm,
        uniqueBond := uniqueBond
        bondAtF := by
          rw [← firstBond]
          exact (presentations F).bottomEdgeAtSlot_incidence 0
        bondAtG := by
          rw [← secondBond]
          exact (presentations G).topEdgeAtSlot_incidence 0
        noEmpty := noEmpty
        topEdge := (presentations F).topEdgeAtSlot 0
        topPort := (presentations F).topPortAtSlot 0
        topPort_mem := (presentations F).topPortAtSlot_mem 0
        topPort_edge := rfl
        bottomEdge := ⟨(presentations G).bottomEdgeAtSlot 1,
          bottomSlot_isBottomEnd _ 1 ((fixed_shape _).mpr (Or.inr rfl))⟩
        bottomPort := (presentations G).bottomPortAtSlot 1
        bottomPort_mem := (presentations G).bottomPortAtSlot_mem 1
        bottomPort_edge := rfl
        fixed_shape := fixed_shape }
  | .bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      { F := F, G := G, different := different, exhaustive := exhaustive,
        kindF := hCF, kindG := hCG, bond := bond, bondForm := bondForm,
        uniqueBond := uniqueBond
        bondAtF := by
          rw [← firstBond]
          exact (presentations F).bottomEdgeAtSlot_incidence 1
        bondAtG := by
          rw [← secondBond]
          exact (presentations G).topEdgeAtSlot_incidence 1
        noEmpty := noEmpty
        topEdge := (presentations F).topEdgeAtSlot 0
        topPort := (presentations F).topPortAtSlot 0
        topPort_mem := (presentations F).topPortAtSlot_mem 0
        topPort_edge := rfl
        bottomEdge := ⟨(presentations G).bottomEdgeAtSlot 1,
          bottomSlot_isBottomEnd _ 1 ((fixed_shape _).mpr (Or.inr rfl))⟩
        bottomPort := (presentations G).bottomPortAtSlot 1
        bottomPort_mem := (presentations G).bottomPortAtSlot_mem 1
        bottomPort_edge := rfl
        fixed_shape := fixed_shape }

theorem Geometry.twoEnds_topEdge (g : Geometry L lwf) : g.topEdge = g.twoEnds.topEdge := by
  cases g <;> rfl

theorem Geometry.twoEnds_bottomEdge (g : Geometry L lwf) :
    g.bottomEdge = g.twoEnds.bottomEdge := by
  cases g <;> rfl

end Serial

/-! ## The incidence facts of every serial `{33B}` cut -/

/-- **The incidence facts of every serial `{33B}` cut of a full parent.** -/
def twoSiteFacts (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull)
    (g : Geometry (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) :
    TwoSiteFacts data wf selection full g :=
  (twoEndsFacts data wf selection full g.twoEnds).toTwoSiteFacts g g.twoEnds_topEdge
    g.twoEnds_bottomEdge

theorem twoSiteFacts_freeBottom (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull)
    (g : Geometry (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)) :
    (twoSiteFacts data wf selection full g).freeBottom = g.twoEnds.freeBottom full := rfl

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
