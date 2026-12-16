module

public import Boltzmann.Molecule.AllLineAtomPrefixBottomPhase
public import Boltzmann.Molecule.AllLineAtomPrefixInitialLinkFactor
public import Boltzmann.Molecule.Definition73InputSignIsolation

/-!
# Exact normalized bottom input of the COMPLETE original-bounds prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1(2)--(3), 3.6,
3.22--3.23 and 7.3, equations (3.9) and (3.13), with Remark 7.4(1),
printed pages 26--27, 32--33 and 64--65. The actual all-line prefix
retains every original particle and its actual bottom phase. Normalizing
those bottom phases by the SAME original line labeling gives exactly
the original normalized bottom configuration.

On the complete original-bounds molecule, every input start layer and
the original spatial shift duration remain literal. The actual transported
admissible initial-link factor has the SAME value function, with its
equation-(3.9) semantics proved from exact unordered link-pair transport.
The entire existing equation-(3.13) input evaluated on the actual
restricted bottom configuration therefore equals the original input.

No bottom alignment, link-factor equality, sign compatibility, epsilon
positivity, time ordering or contact premise is supplied. All original
empty lines and empty selections remain. This is preservation of the
SAME equation-(3.13) input; it does not equate its plus shift with the
different printed minus shift of (7.8), replace separate magnitudes by
an unsigned product, transport an integral, or identify prescribed flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Every normalized particle reads precisely its original bottom phase
after actual prefix restriction, with the SAME original labels. -/
theorem allLineAtomPrefixRealAssociatedState_normalizedBottom
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    definition73NormalizedBottomEndConfiguration
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed).lineEndWellFormed
        labels (data.allLineAtomPrefixRealAssociatedState hWF selected state).1 =
      definition73NormalizedBottomEndConfiguration hWF.lineEndWellFormed labels state.1 := by
  let targetEnds :=
    (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed).lineEndWellFormed
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  funext particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  calc
    definition73NormalizedBottomEndConfiguration targetEnds labels restricted.1 (labels line) =
        restricted.1 (targetEnds.bottomEndOf line).1 :=
      definition73NormalizedBottomEndConfiguration_apply targetEnds labels restricted.1 line
    _ = state.1 (hWF.lineEndWellFormed.bottomEndOf line).1 :=
      data.allLineAtomPrefixRealAssociatedState_bottomEndOf hWF selected hclosed state line
    _ = definition73NormalizedBottomEndConfiguration hWF.lineEndWellFormed labels state.1
        (labels line) :=
      (definition73NormalizedBottomEndConfiguration_apply
        hWF.lineEndWellFormed labels state.1 line).symm

/-- The actual COMPLETE original-bounds prefix has exactly the original
equation-(3.13) bottom input, with the actual transported admissible factor. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_associatedInputQ
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    {epsilon : ℝ} (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    associatedInputQ
        (data := data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed)
        (wellFormed := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
        hlowest labels tau fA
        (data.allLineAtomPrefixOriginalBoundsAdmissibleInitialLinkFactor
          hWF selected hclosed labels epsilon factor)
        (definition73NormalizedBottomEndConfiguration
          (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed).lineEndWellFormed
          labels (data.allLineAtomPrefixRealAssociatedState hWF selected state).1) =
      associatedInputQ hlowest labels tau fA factor
        (definition73NormalizedBottomEndConfiguration hWF.lineEndWellFormed labels state.1) := by
  let targetFactor := data.allLineAtomPrefixOriginalBoundsAdmissibleInitialLinkFactor
    hWF selected hclosed labels epsilon factor
  let input : Boltzmann.Configuration d data.incidence.lineCount → ℝ :=
    associatedInputQ hlowest labels tau fA factor
  have sameInput (configuration : Boltzmann.Configuration d data.incidence.lineCount) :
      associatedInputQ
        (data := data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed)
        (wellFormed := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
        hlowest labels tau fA targetFactor configuration = input configuration := rfl
  exact (sameInput _).trans (congrArg input
    (data.allLineAtomPrefixRealAssociatedState_normalizedBottom hWF selected hclosed labels state))

end

end Boltzmann.Molecule.MoleculeData
