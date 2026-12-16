module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.AllLineAtomPrefixClockAndDomain
public import Boltzmann.Molecule.Definition73AssembledCompletedBeforeHistory

/-!
# Actual prefix reductions on the FULL ORIGINAL layer interval

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8,
3.22 and 7.3, Remarks 3.24 and 7.4(1), printed pages 25--28,
32--33 and 64--65. The COMPLETE original-bounds prefix molecule and
its literally restricted regular state satisfy every hypothesis of the
existing general associated-reduction construction. Its horizon and
clock origin remain those of the FULL ORIGINAL layer interval.

Actual restriction commutes with inverse clock change on every retained
edge, synthetic original-bottom phase and real atom time. Equality of
the resulting actual assemblies therefore transports the entire existing
associated reduction, including its actual maximal-piece equivalence,
collision bijection, overlap embedding, incidence and layer conditions.

For the actual original reduction's completedBefore atom set, its proved
strict-past selection identifies this assembly with the original closed
history's incoming terminal free continuation. This constructs an ACTUAL
AssociatedTopologicalReduction of that continuation, not an assumed
target reduction or merely a predicate asserting existence.

The certificate keeps the ORIGINAL horizon even when the history
terminal lies before it, at zero or beyond it. It is NOT the shortened
Footnote 6 PrescribedTopologicalReduction, and does not satisfy that
different layer convention by fiat. Complete source regular C/O, whole
real domain D and explicit time injectivity remain explicit. No grazing
removal, governing oracle, prescribed flow or physical indicator is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Construct the entire actual associated reduction of the original-bounds
prefix assembly. Only retained atoms require original regularity; all
target state and clock compatibility is derived. -/
def allLineAtomPrefixOriginalBoundsAssociatedReduction
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (hd : 2 ≤ d) (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom ∈ selected,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    AssociatedTopologicalReduction
      (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed) epsilon
      (data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels shifted) tau.1 := by
  let prefixData := data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed
  let prefixWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  let targetPresentations := data.allLineAtomPrefixBranchPresentationFamily selected presentations
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have regular : ∀ atom,
      restricted ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon :=
    data.allLineAtomPrefixRealAssociatedState_regular hWF selected presentations epsilon state hregular
  have inDomain : restricted.2 ∈ definition73RealAssociatedTimeDomain prefixData.layers tau :=
    data.allLineAtomPrefixRealAssociatedState_mem_originalBoundsRealDomain hWF selected tau state hD
  have injective : Function.Injective restricted.2 :=
    data.allLineAtomPrefixRealAssociatedState_time_injective hWF selected state hinjective
  let reduction := prefixWF.definition73AssembledGeneralAssociatedReduction
    hd hlowest labels targetPresentations tau hepsilon restricted regular inDomain injective
  have assembly : data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels shifted =
      prefixWF.linePathWellFormed.definition73AssembledTrajectory labels
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm restricted).1
        ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm restricted).2 :=
    congrArg (fun coordinates : Definition73AllEdgeRealAssociatedVariables d prefixData.incidence ↦
      prefixWF.linePathWellFormed.definition73AssembledTrajectory labels coordinates.1 coordinates.2)
      (data.allLineAtomPrefixRealAssociatedState_clockOrigin_symm hWF selected origin state)
  exact Eq.mp (congrArg (fun trajectory : RawTrajectory d data.incidence.lineCount ↦
    AssociatedTopologicalReduction prefixData epsilon trajectory tau.1) assembly.symm) reduction

namespace WellFormed

/-- The ACTUAL completed-before prefix has a full associated reduction of
the original history's free continuation, on the ORIGINAL layer horizon.
This does not identify it with the shortened Footnote 6 certificate. -/
def definition73AssembledGeneralCompletedBeforeOriginalBoundsReduction
    {data : MoleculeData} {d : ℕ} (hWF : data.WellFormed)
    (hd : 2 ≤ d) (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2) (terminal : ℝ≥0) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let sourceReduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective
    AssociatedTopologicalReduction
      (data.allLineAtomPrefixOriginalBoundsMolecule hWF (sourceReduction.completedBefore terminal)
        (sourceReduction.completedBefore_descendant_closed terminal)) epsilon
      (historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2)
        terminal)) tau.1 := by
  let sourceReduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  let reduction := data.allLineAtomPrefixOriginalBoundsAssociatedReduction hWF hd hlowest
    (sourceReduction.completedBefore terminal) (sourceReduction.completedBefore_descendant_closed terminal)
    labels presentations tau hepsilon state (fun atom _ ↦ hregular atom) hD hinjective
  exact Eq.mp (congrArg (fun trajectory : RawTrajectory d data.incidence.lineCount ↦
    AssociatedTopologicalReduction
      (data.allLineAtomPrefixOriginalBoundsMolecule hWF (sourceReduction.completedBefore terminal)
        (sourceReduction.completedBefore_descendant_closed terminal)) epsilon trajectory tau.1)
    (hWF.definition73AssembledGeneralAssociatedReduction_completedBefore_history
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective terminal)) reduction

end WellFormed

end

end Boltzmann.Molecule.MoleculeData
