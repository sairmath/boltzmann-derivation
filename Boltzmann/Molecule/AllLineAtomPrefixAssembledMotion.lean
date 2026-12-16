module

public import Boltzmann.Molecule.AllLineAtomPrefixLinePath
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState
public import Boltzmann.Molecule.Definition73AssembledFreeFlightLaw

/-!
# Actual admissible motion assembled on every original prefix line

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions
3.1, 3.7--3.8, 3.15--3.17 and 7.3, printed pages 4, 25--30
and 64--65. The proved all-line raw prefix and its full line-path
certificate assemble an ACTUAL trajectory from the exact restricted
original phases and real atom times, on the SAME normalized particle
labels. No target trajectory or phase alignment is supplied.

Only selected original atoms need satisfy regular C/O contact equations.
Original Parent order reflects to the actual target relation; injective
original real times remain injective on its literal retained atom carrier.
The existing constructive C/O results prove global admissibility and the
original pointwise free-flight motion law for this actual trajectory.

Every original line is retained, including synthetic empty lines with
their original bottom phases. Queries range over the entire nonnegative
axis, including zero; other original atom times need not be nonnegative.
This does NOT yet identify the target trajectory with the source history's
free continuation. No layer completion, associated reduction, governing
oracle, nonoverlap or prescribed-trajectory identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.HardSphere

noncomputable section

/-- The actual trajectory on the complete original particle label set,
assembled from the constructed prefix and its exact restricted state. -/
def allLineAtomPrefixAssembledTrajectory {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    RawTrajectory d data.incidence.lineCount :=
  (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).definition73AssembledTrajectory
      labels
      (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
      (data.allLineAtomPrefixRealAssociatedState hWF selected state).2

/-- Global admissibility and the original free-flight motion law both
hold for the actual all-line prefix assembly. Only retained original
atoms require regularity, with source order and injectivity explicit. -/
theorem allLineAtomPrefixAssembledTrajectory_admissible_and_freeFlight
    {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom ∈ selected,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) :
    AdmissibleTrajectory epsilon
        (data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels state) ∧
      OriginalFreeFlightTrajectory epsilon
        (data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels state) := by
  let path := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  let targetPresentations := data.allLineAtomPrefixBranchPresentationFamily selected presentations
  have regular : ∀ atom,
      restricted ∈ (targetPresentations atom).definition73RegularContactStateSet epsilon :=
    data.allLineAtomPrefixRealAssociatedState_regular hWF selected presentations epsilon state hregular
  have ordered : ∀ parent child, (data.allLineAtomPrefixRawIncidence selected).Parent parent child →
      restricted.2 child < restricted.2 parent := by
    intro parent child relation
    exact horder _ _ (data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
  have injective : Function.Injective restricted.2 := by
    intro first second equal
    apply (data.allLineAtomPrefixAtomEquivIdentity selected).symm.injective
    apply Subtype.ext
    exact hinjective equal
  exact ⟨path.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels targetPresentations hepsilon restricted regular ordered injective,
    path.originalFreeFlightTrajectory_definition73AssembledTrajectory_of_allRegular
      labels targetPresentations hepsilon restricted regular ordered injective⟩

end

end Boltzmann.Molecule.MoleculeData
