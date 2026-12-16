module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsReduction
public import Boltzmann.Molecule.Definition73FirstTieStrictPast

/-!
# Actual original-bounds prefix reductions with retained-only time injectivity

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8,
3.22 and 7.3, Remarks 3.24 and 7.4(1), printed pages 25--28,
32--33 and 64--65. The actual all-line prefix retains the complete
ORIGINAL layer interval and every original particle line and initial
link. Its literal restricted phase/time state constructs the complete
existing AssociatedTopologicalReduction.

Only the selected original atoms need distinct times. Injectivity of
the actual target tuple is derived by its inverse retained-atom naming;
the omitted original atoms may have equal times, including a first tie.
No globally injective replacement tuple or source associated reduction
is constructed or assumed. Only selected atoms need regular contact.

The whole original domain D supplies the actual target layer windows
and parent inequalities. Restriction commutes with the same inverse
clock change on retained edges, synthetic original-bottom phases and
real times. The exact trajectory equality transports the full actual
certificate, including its maximal-piece chart and event correspondence.
The resulting horizon is the FULL ORIGINAL layer horizon, not the
strict-past terminal or a newly shortened layer interval.

This removes a global-injectivity requirement from the original-bounds
prefix construction. It does not infer injectivity from D, construct a
particular first-tie selection, prove that ties have zero mass, or identify
the certificate with Footnote 6's shortened prescribed reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The actual original-bounds prefix assembly has its complete associated
reduction when the literal clock is injective only on selected atoms.
All target regularity, domain, clock and trajectory compatibility is derived. -/
def allLineAtomPrefixOriginalBoundsAssociatedReduction_of_injOn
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
    (hinjective : Set.InjOn state.2 (selected : Set data.incidence.Atom)) :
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
    data.allLineAtomPrefixRealAssociatedState_time_injective_of_injOn hWF selected state hinjective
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

end

end Boltzmann.Molecule.MoleculeData
