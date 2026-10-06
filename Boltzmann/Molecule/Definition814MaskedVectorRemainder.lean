module

public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors

/-!
# Coordinatewise remainder profiles after selected O-vector constraints

The explicit finite mask names ORIGINAL `(atom, serial branch)` pairs.
Here `false` means the FIRST ordered serial branch and `true` the SECOND;
this Bool is not the free/fixed output selector. An O atom loses only the
marked branch's ordinary vector profile. Both C vector profiles are kept
regardless of the mask, and every atom keeps its radius-minus-epsilon
profile and exactly one original printed incoming-flux factor.

These are genuine measurable nonnegative remainder DENSITIES for ordinary
profiles, retaining the literal residual coordinates (including C shears),
arbitrary real epsilon, every signed atom clock and arbitrary dimension.
The mask is an explicit finite parameter which will be specialized to the
proved original bond-neighbor/O-branch occurrence carrier. This file does
not claim that an arbitrary mask is that carrier, or that the remaining
singular radial/C/O distributions possess such an ordinary density.

Existing pointwise original-to-cut factor identities and the actual atom
partition transport these profiles without reinserting any masked factor.
The SAME arbitrary global Q remains a single joint factor; it is not
replaced by independent component tests. No source-measure equality,
singular-fiber restriction, or Proposition 8.14 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MaskedVectorRemainder

open Classical MeasureTheory
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- O-only coordinate masking: `false` is the first serial branch and
`true` the second. A marked C coordinate is deliberately NOT omitted. -/
def maskedVectorCoordinateProfile
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (atom : M.Atom) (branch : Bool) (residual : PhasePoint d) : ℝ≥0∞ :=
  if M.atomKind atom = .O ∧ (atom, branch) ∈ consumed then 1
  else vectorProfiles atom branch residual

/-- The remaining local profile reads the original two ordered phase
residuals and scalar radius residual. No flux is inserted at this level. -/
def maskedResidualProfiles
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (atom : M.Atom) (residual : Definition73LocalPhaseTimeOutput d) : ℝ≥0∞ :=
  maskedVectorCoordinateProfile consumed vectorProfiles atom false residual.1.1 *
    maskedVectorCoordinateProfile consumed vectorProfiles atom true residual.1.2 *
      radialProfiles atom residual.2

/-- Exactly the named O branch becomes the unit factor, with no deletion
of that atom's other branch, radial profile or incoming flux. -/
theorem maskedVectorCoordinateProfile_of_marked_overlap
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (atom : M.Atom) (branch : Bool) (kind : M.atomKind atom = .O)
    (marked : (atom, branch) ∈ consumed) (residual : PhasePoint d) :
    maskedVectorCoordinateProfile consumed vectorProfiles atom branch residual = 1 := by
  simp [maskedVectorCoordinateProfile, kind, marked]

/-- An unmarked coordinate retains its complete ordinary vector profile. -/
theorem maskedVectorCoordinateProfile_of_unmarked
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (atom : M.Atom) (branch : Bool) (unmarked : (atom, branch) ∉ consumed)
    (residual : PhasePoint d) :
    maskedVectorCoordinateProfile consumed vectorProfiles atom branch residual =
      vectorProfiles atom branch residual := by
  simp [maskedVectorCoordinateProfile, unmarked]

/-- C atoms retain BOTH original vector profiles irrespective of the
mask. Their input residual already includes the printed position shear. -/
theorem maskedResidualProfiles_of_collision
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (atom : M.Atom) (kind : M.atomKind atom = .C)
    (residual : Definition73LocalPhaseTimeOutput d) :
    maskedResidualProfiles consumed vectorProfiles radialProfiles atom residual =
      vectorProfiles atom false residual.1.1 *
        vectorProfiles atom true residual.1.2 * radialProfiles atom residual.2 := by
  simp [maskedResidualProfiles, maskedVectorCoordinateProfile, kind]

/-- Coordinate masking is measurable because the actual finite mask and
atom kind do not depend on any phase or clock variable. -/
theorem measurable_maskedVectorCoordinateProfile
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (measurableVector : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (atom : M.Atom) (branch : Bool) :
    Measurable (maskedVectorCoordinateProfile consumed vectorProfiles atom branch) := by
  unfold maskedVectorCoordinateProfile
  split_ifs
  · exact measurable_const
  · exact measurableVector atom branch

/-- The genuine masked local profile is measurable in its full ordered
residual tuple, without geometric or contact assumptions. -/
theorem measurable_maskedResidualProfiles
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (measurableVector : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (measurableRadial : ∀ atom, Measurable (radialProfiles atom))
    (atom : M.Atom) :
    Measurable (maskedResidualProfiles consumed vectorProfiles radialProfiles atom) := by
  exact (((measurable_maskedVectorCoordinateProfile consumed vectorProfiles
      measurableVector atom false).comp (measurable_fst.comp measurable_fst)).mul
    ((measurable_maskedVectorCoordinateProfile consumed vectorProfiles
      measurableVector atom true).comp (measurable_snd.comp measurable_fst))).mul
        ((measurableRadial atom).comp measurable_snd)

/-- A single arbitrary joint observable times the remaining profile and
the printed flux ONCE per original atom, on the complete original state. -/
def maskedRemainderDensity
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  Q state * definition73AllEdgeProfileFluxProduct presentations epsilon
    (maskedResidualProfiles consumed vectorProfiles radialProfiles) state

/-- Exact factor inventory: the masked vector factors, each radial
profile and each original printed flux occur once; Q is not factorized. -/
theorem maskedRemainderDensity_eq_factor_once
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    maskedRemainderDensity presentations epsilon consumed vectorProfiles radialProfiles Q state =
      Q state * ((∏ atom : M.Atom,
        maskedVectorCoordinateProfile consumed vectorProfiles atom false
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.1 *
        maskedVectorCoordinateProfile consumed vectorProfiles atom true
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.2 *
        radialProfiles atom
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).2) *
        definition73AllEdgePrintedFluxProduct presentations epsilon state) := by
  exact congrArg (fun value : ℝ≥0∞ => Q state * value)
    (definition73AllEdgeProfileFluxProduct_eq presentations epsilon
      (maskedResidualProfiles consumed vectorProfiles radialProfiles) state)

/-- Measurability holds on the original shared-edge and signed-time
carrier, for any measurable Q and measurable ordinary residual profiles. -/
theorem measurable_maskedRemainderDensity
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (measurableVector : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (measurableRadial : ∀ atom, Measurable (radialProfiles atom))
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    Measurable (maskedRemainderDensity presentations epsilon consumed
      vectorProfiles radialProfiles Q) := by
  exact hQ.mul (measurable_definition73AllEdgeProfileFluxProduct presentations epsilon
    (maskedResidualProfiles consumed vectorProfiles radialProfiles)
    (measurable_maskedResidualProfiles consumed vectorProfiles radialProfiles
      measurableVector measurableRadial))

/-- Source-to-whole-cut transport of the remaining factors. The same
original finite mask, profiles and single joint Q are used on both sides.
The original affected-bond diagonal is the exact existing phase premise. -/
theorem generalCut_maskedRemainderDensity_sameQ
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (selection : Finset M.Atom)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (consumed : Finset (M.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (diagonal : OriginalAffectedBondDiagonal hpath selection d state.1) :
    Q state * definition73AllEdgeProfileFluxProduct
        (generalCutOriginalBranchPresentationFamily hpath hacyclic selection presentations)
        epsilon (maskedResidualProfiles consumed vectorProfiles radialProfiles)
        (generalCutOriginalState hpath hacyclic selection state) =
      maskedRemainderDensity presentations epsilon consumed vectorProfiles radialProfiles Q state := by
  exact congrArg (fun value : ℝ≥0∞ => Q state * value)
    (generalCutOriginal_profileFluxProduct hpath hacyclic selection presentations epsilon
      (maskedResidualProfiles consumed vectorProfiles radialProfiles) state diagonal)

/-- The actual free/fixed output products contain the SAME remaining
original factors once each. Their masks/profiles are decoded by the real
original-atom equivalences; Q stays one joint source observable. -/
theorem generalCutOutputs_maskedRemainderDensity_sameQ
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (consumed : Finset (data.incidence.Atom × Bool))
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wellFormed.linePathWellFormed selection d state.1) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let cutState := generalCutOriginalState
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state
    let profiles := maskedResidualProfiles consumed vectorProfiles radialProfiles
    Q state *
      (definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection true wholePresentations)
        epsilon (fun atom => profiles
          (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
        (generalCutOutputState data wellFormed selection true cutState) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection false wholePresentations)
        epsilon (fun atom => profiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (generalCutOutputState data wellFormed selection false cutState)) =
      maskedRemainderDensity presentations epsilon consumed vectorProfiles radialProfiles Q state := by
  dsimp only
  have partition := generalCutOutputs_profileFluxProduct_mul data wellFormed selection
    (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations) epsilon
    (maskedResidualProfiles consumed vectorProfiles radialProfiles)
    (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state)
  have original := generalCutOriginal_profileFluxProduct wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection presentations epsilon
    (maskedResidualProfiles consumed vectorProfiles radialProfiles) state diagonal
  exact congrArg (fun value : ℝ≥0∞ => Q state * value) (partition.trans original)

end

end Boltzmann.Molecule.MaskedVectorRemainder
