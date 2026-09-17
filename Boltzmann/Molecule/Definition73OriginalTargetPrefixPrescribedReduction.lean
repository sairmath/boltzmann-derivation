import Boltzmann.Molecule.Definition73OriginalTargetPrefixWordReduction
import Boltzmann.Molecule.AssociatedPrescribedRelayer

/-!
# The actual original-prefix word has a genuine prescribed reduction

Locked source: Definitions 3.7--3.8 and COMPLETE Definition 3.17 / Footnote 6,
arXiv:2408.07818v3, printed pages 27--30.
The SAME actual chronological word, with its proved original-prefix
coordinates and assembled history continuation, first gives a genuine
associated reduction on an internal one-layer interval of width query.
Every printed prescribed layer window is then proved for the original tau
using the SAME actual collision clock. The explicit relayer transports all
physical pieces, event maps, side incidences, parent order and ownership.

The resulting existing PrescribedTopologicalReduction and positive candidate
refer to the actual incoming-history free continuation and the ORIGINAL
tau, prescribed final layer count and query. No ModifiedDynamicsCertificate,
target reduction, contact separation, slot alignment, source fullness or
source one-layer upper bound is assumed. Dimension at least two, original
lowest layer one, complete regular original D, injective source clocks and
the printed positive band remain explicit.

This is not acceptance by a supplied history-reduction oracle, the original
trajectory's unrestricted future, a repair of the zero-layer first band, or
a physical prescription-indicator identity. Initial links and layers of the
candidate are those of the exact prescribed-word constructor, not an
assertion that the whole original source is isomorphic to that word.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private theorem query_pos_of_positive_band
    (ell : ℕ) (positive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (query : ℝ≥0) (band : InPrescribedLayerBand ell tau.1 query) : 0 < query := by
  have ellPositive : 0 < (ell : ℝ≥0) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le positive)
  exact (mul_pos ellPositive tau.2).trans_le band.1

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word

/-- The complete genuine prescribed reduction at the ORIGINAL width and
printed terminal band, derived from actual word coordinates and geometry. -/
def definition73OriginalTargetPrefixPrescribedReduction
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query) :
    PrescribedTopologicalReduction
      ((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau)
      epsilon (historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) query))
      tau.1 query := by
  have queryPos := query_pos_of_positive_band prescribedEll positive tau query band
  let actual := definition73OriginalTargetPrefixWordReduction hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd queryPos
  let prescribed := (Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau
  refine actual.toPrescribedWithLayers prescribed.layers prescribed.links tau.1 query rfl tau.2
    (definition73OriginalTargetPrefixWordReduction_horizon hWF labels presentations
      tau hepsilon state hregular hD hinjective query queryPos)
    ((Regular).strictPastCollisionWordPrescribedMoleculeData_wellFormed prescribedEll positive tau)
    ((Regular).strictPastCollisionWordPrescribedMoleculeData_terminal_in_band
      prescribedEll positive tau band) ?_
  intro atom
  rw [definition73OriginalTargetPrefixWordReduction_eventTime hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd queryPos atom]
  exact (Regular).strictPastCollisionWordPrescribedMoleculeData_layer_time prescribedEll positive tau atom

/-- Relayering keeps the SAME actual strict collision clock at every atom. -/
theorem definition73OriginalTargetPrefixPrescribedReduction_eventTime
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query) (atom : (WordRaw).Atom) :
    (definition73OriginalTargetPrefixPrescribedReduction hWF hC firstLayer labels presentations
      tau hepsilon state hregular hD hinjective query hd prescribedEll positive band).events.eventTime atom =
        (Regular).strictPastCollisionWordAtomTime atom := by
  unfold definition73OriginalTargetPrefixPrescribedReduction
  rw [AssociatedTopologicalReduction.toPrescribedWithLayers_eventTime]
  exact definition73OriginalTargetPrefixWordReduction_eventTime hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd
      (query_pos_of_positive_band prescribedEll positive tau query band) atom

/-- The existing positive Footnote-6 candidate with its actual supplied
word data and the complete derived prescribed reduction. No oracle is selected. -/
def definition73OriginalTargetPrefixPrescribedCandidate
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query) :
    PrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2) query))
      tau.1 query where
  data := (Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau
  isCMolecule := physicalCollisionWordRawIncidence_isCMolecule Word
  reduction := definition73OriginalTargetPrefixPrescribedReduction hWF hC firstLayer labels presentations
    tau hepsilon state hregular hD hinjective query hd prescribedEll positive band

end

end Boltzmann.Molecule.MoleculeData.WellFormed
