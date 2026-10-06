module

public import Boltzmann.Molecule.ActualBothChildFamilySource
public import Boltzmann.Molecule.Definition814ActualCutClassProduct

/-!
# Actual new-child chain family: selected outer / translated-copy inner

Only the actual ChildClassFamily subfamily is split. Both target measures
are independently defined from the genuine per-class selected chains and
translated complement fibers. Their established normalizations prove the
ordered SAME-Q law on this subfamily's own native roots, without taking a
marginal of an infinite larger product. No contact or whole-tree law follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNewChildFamilyCut

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorMeasure
open MoleculeData.GeneralCutComponents
open ActualCutStarVectorSplit ActualClassConditionalMeasure
open ActualBothChildClassFamily ActualBothChildFamilySource
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection side)).Atom) (d : ℕ)

local notation "ChildData" => generalCutOutputData data wf selection side
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection side
local notation "Class" => ChildClassFamily data wf selection side childSelection
local notation "Original" => ChildFamilyPhases data wf selection side childSelection d

/-- Actual selected child bond phases, on the new-class SUBFAMILY only. -/
abbrev FreeFamilyPhases := ∀ c : Class, FreePhase ChildData ChildWF childSelection d c.val
/-- Actual complementary child bond phases, including empty complements. -/
abbrev FixedFamilyPhases := ∀ c : Class, FixedPhase ChildData ChildWF childSelection d c.val

local notation "F" => FreeFamilyPhases data wf selection side childSelection d
local notation "X" => FixedFamilyPhases data wf selection side childSelection d
local notation "Roots" => Class → PhasePoint d

/-- Independent actual selected-chain product; native roots are not probability. -/
def freeFamilyMeasure : Measure F :=
  Measure.pi fun c : Class => actualFreeChainMeasure ChildData ChildWF childSelection d c.val

/-- Independent actual translated residual fibers, conditioned on the SAME free tuple. -/
def fixedFamilyFiber (free : F) : Measure X :=
  Measure.pi fun c : Class => actualFixedCopyFiber ChildData ChildWF childSelection d c.val (free c)

/-- Literal restriction at every actual original bond, without collapsing phases. -/
def familySplit (original : Original) : F × X :=
  ((fun c bond => original c bond.val), fun c bond => original c bond.val)

/-- Each pair is precisely the already defined actual child bond split. -/
theorem familySplit_class (original : Original) (c : Class) :
    ((familySplit data wf selection side childSelection d original).1 c,
      (familySplit data wf selection side childSelection d original).2 c) =
      actualBondSplit ChildData ChildWF childSelection d c.val (original c) :=
  (actualBondSplit_apply ChildData ChildWF childSelection d c.val (original c)).symm

theorem measurable_familySplit : Measurable (familySplit data wf selection side childSelection d) :=
  (measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun bond =>
    (measurable_pi_apply bond.val).comp (measurable_pi_apply c)).prodMk
    (measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun bond =>
      (measurable_pi_apply bond.val).comp (measurable_pi_apply c))

/-- Exact actual all-bond reassembly; neither child coordinate is a supplied alignment. -/
def familyJoin (pair : F × X) : Original :=
  fun c => (actualBondSplit ChildData ChildWF childSelection d c.val).symm (pair.1 c, pair.2 c)

theorem measurable_familyJoin : Measurable (familyJoin data wf selection side childSelection d) :=
  measurable_pi_iff.mpr fun c =>
    (actualBondSplit ChildData ChildWF childSelection d c.val).symm.measurable.comp
      (((measurable_pi_apply c).comp measurable_fst).prodMk
        ((measurable_pi_apply c).comp measurable_snd))

theorem familyJoin_split (original : Original) :
    familyJoin data wf selection side childSelection d
      (familySplit data wf selection side childSelection d original) = original := by
  funext c
  change (actualBondSplit ChildData ChildWF childSelection d c.val).symm
    ((familySplit data wf selection side childSelection d original).1 c,
      (familySplit data wf selection side childSelection d original).2 c) = original c
  rw [familySplit_class]
  exact (actualBondSplit ChildData ChildWF childSelection d c.val).symm_apply_apply _

/-- Reassembly reads back every supplied free AND complementary bond phase. -/
theorem familySplit_join (pair : F × X) :
    familySplit data wf selection side childSelection d
      (familyJoin data wf selection side childSelection d pair) = pair := by
  have each (c : Class) :
      ((familySplit data wf selection side childSelection d
        (familyJoin data wf selection side childSelection d pair)).1 c,
       (familySplit data wf selection side childSelection d
        (familyJoin data wf selection side childSelection d pair)).2 c) = (pair.1 c, pair.2 c) :=
    (familySplit_class data wf selection side childSelection d _ c).trans
      ((actualBondSplit ChildData ChildWF childSelection d c.val).apply_symm_apply _)
  apply Prod.ext
  · funext c bond
    exact congrFun (congrArg Prod.fst (each c)) bond
  · funext c bond
    exact congrFun (congrArg Prod.snd (each c)) bond

def originalsFromRoots (roots : Roots) : Original := fun c _ => roots c
def freeFromRoots (roots : Roots) : F := fun c _ => roots c
def copiesFromFree (free : F) : X :=
  fun c _ => free c (freeAnchorBond ChildData ChildWF childSelection c.val)

theorem measurable_originalsFromRoots :
    Measurable (originalsFromRoots data wf selection side childSelection d) :=
  measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun _ => measurable_pi_apply c

theorem measurable_freeFromRoots :
    Measurable (freeFromRoots data wf selection side childSelection d) :=
  measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun _ => measurable_pi_apply c

theorem measurable_copiesFromFree :
    Measurable (copiesFromFree data wf selection side childSelection d) :=
  measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply (freeAnchorBond ChildData ChildWF childSelection c.val)).comp
      (measurable_pi_apply c)

theorem source_eq_root_map : childFamilyMeasure data wf selection side childSelection d =
    (volume : Measure Roots).map (originalsFromRoots data wf selection side childSelection d) := by
  letI : ∀ c : Class, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root : PhasePoint d =>
        fun _ : OriginalBond (canonicalOriginalSegment (ChildWF).linePathWellFormed c.val.val) => root)) :=
    fun c => (measurableEmbedding_affectedOriginalConstantPhases
      (ChildWF).linePathWellFormed (ChildWF).parentAcyclic childSelection d c.val).sigmaFinite_map
  calc
    _ = Measure.pi (fun c : Class => (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : OriginalBond (canonicalOriginalSegment (ChildWF).linePathWellFormed c.val.val) => root)) := by
      unfold childFamilyMeasure
      congr 1
      funext c
      exact affectedOriginalVectorChainMeasure_eq_diagonal
        (ChildWF).linePathWellFormed (ChildWF).parentAcyclic childSelection d c.val
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : Class => (volume : Measure (PhasePoint d)))
      (f := fun (c : Class) (root : PhasePoint d)
        (_ : OriginalBond (canonicalOriginalSegment (ChildWF).linePathWellFormed c.val.val)) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

theorem free_eq_root_map : freeFamilyMeasure data wf selection side childSelection d =
    (volume : Measure Roots).map (freeFromRoots data wf selection side childSelection d) := by
  letI : ∀ c : Class, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root : PhasePoint d =>
        fun _ : BondOnSide ChildData ChildWF childSelection true c.val => root)) :=
    fun c => (measurableEmbedding_actualFreeConstant ChildData ChildWF childSelection d c.val).sigmaFinite_map
  calc
    _ = Measure.pi (fun c : Class => (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : BondOnSide ChildData ChildWF childSelection true c.val => root)) := by
      unfold freeFamilyMeasure
      congr 1
      funext c
      exact actualFreeChainMeasure_eq_diagonal ChildData ChildWF childSelection d c.val
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : Class => (volume : Measure (PhasePoint d)))
      (f := fun (c : Class) (root : PhasePoint d)
        (_ : BondOnSide ChildData ChildWF childSelection true c.val) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

theorem fixedFamilyFiber_eq_dirac (free : F) :
    fixedFamilyFiber data wf selection side childSelection d free =
      Measure.dirac (copiesFromFree data wf selection side childSelection d free) := by
  unfold fixedFamilyFiber
  simp_rw [actualFixedCopyFiber_eq_dirac]
  exact ActualCutClassProduct.finitePiDirac _

/-- Actual translated-copy fiber measurability, with no new kernel interface. -/
theorem measurable_fixedFamilyFiber :
    Measurable (fixedFamilyFiber data wf selection side childSelection d) := by
  have same : fixedFamilyFiber data wf selection side childSelection d =
      fun free => Measure.dirac (copiesFromFree data wf selection side childSelection d free) :=
    funext (fixedFamilyFiber_eq_dirac data wf selection side childSelection d)
  rw [same]
  exact Measure.measurable_dirac.comp (measurable_copiesFromFree data wf selection side childSelection d)

theorem sigmaFinite_freeFamilyMeasure :
    SigmaFinite (freeFamilyMeasure data wf selection side childSelection d) := by
  letI : ∀ c : Class, SigmaFinite (actualFreeChainMeasure ChildData ChildWF childSelection d c.val) :=
    fun c => sigmaFinite_actualFreeChainMeasure ChildData ChildWF childSelection d c.val
  unfold freeFamilyMeasure
  exact Measure.pi.sigmaFinite _

/-- SAME jointly measurable test on BOTH actual subfamily outputs: selected
chains are outer, genuine translated complement-copy factors are inner. -/
theorem lintegral_childFamilyMeasure_actualSplit
    (Q : F × X → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q (familySplit data wf selection side childSelection d original)
      ∂childFamilyMeasure data wf selection side childSelection d) =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂fixedFamilyFiber data wf selection side childSelection d free
        ∂freeFamilyMeasure data wf selection side childSelection d := by
  rw [source_eq_root_map]
  have originalMap := lintegral_map
    (hQ.comp (measurable_familySplit data wf selection side childSelection d))
    (measurable_originalsFromRoots data wf selection side childSelection d)
      (μ := (volume : Measure Roots))
  simp only [Function.comp_apply] at originalMap
  rw [originalMap]
  symm
  simp_rw [fixedFamilyFiber_eq_dirac, lintegral_dirac]
  rw [free_eq_root_map]
  have freeMap := lintegral_map
    (hQ.comp (measurable_id.prodMk (measurable_copiesFromFree data wf selection side childSelection d)))
    (measurable_freeFromRoots data wf selection side childSelection d)
      (μ := (volume : Measure Roots))
  simp only [Function.comp_apply, id_eq] at freeMap
  rw [freeMap]
  rfl

/-- Direct original-family observable consumer, preserving its full joint
assignment through exact actual bond reassembly. -/
theorem lintegral_childFamilyMeasure_actualJoin
    (Q : Original → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original ∂childFamilyMeasure data wf selection side childSelection d) =
      ∫⁻ free, ∫⁻ fixed, Q (familyJoin data wf selection side childSelection d (free, fixed))
        ∂fixedFamilyFiber data wf selection side childSelection d free
        ∂freeFamilyMeasure data wf selection side childSelection d := by
  have split := lintegral_childFamilyMeasure_actualSplit data wf selection side childSelection d
    (fun pair => Q (familyJoin data wf selection side childSelection d pair))
    (hQ.comp (measurable_familyJoin data wf selection side childSelection d))
  simpa only [familyJoin_split] using split

end

end Boltzmann.Molecule.ActualNewChildFamilyCut
