module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixSubmolecule

/-!
# Exact layer comparison for the original strict-prefix incidence certificate

Locked source: Definition 3.17, including its complete Footnote 6, and
Definition 8.1(3), arXiv:2408.07818v3, printed pages 30 and 68.
The existing actual atom-incidence certificate uses the SAME chronological
original atom decoder. Its literal candidate layer is the minimum of the
prescribed final layer and that original atom's layer.

Consequently, the UNCHANGED uncapped layer field of the stronger auxiliary
positive-candidate certificate holds exactly when every retained original
atom lies at or below the prescribed final layer. This criterion is derived,
not postulated. The original upper-layer bound supplies a sufficient
condition, in particular for an original [1,1] molecule and any positive
prescribed layer count.

These statements do not construct a trajectory-reduction candidate, a line
piece realization or oracle acceptance. The original lowest layer remains
ONE and the printed positive band is explicit. No shifted original domain,
first-band zero-layer semantics or terminal-germ invariance is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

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
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))


local notation "Realization" => definition73OriginalTargetPrefixSubmoleculeRealization
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query

/-- The genuine certificate retains the SAME original atom in the clipped
positive-band layer formula. -/
theorem definition73OriginalTargetPrefixSubmoleculeRealization_clippedLayer
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query)
    (atom : RetainedSubmoleculeAtom target Selected) :
    (((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau).layers.atomLayer
      ((Realization hfull prescribedEll positive).atomEquiv atom)).1 =
        min prescribedEll (target.layers.atomLayer atom.1).1 := by
  rw [definition73OriginalTargetPrefixAtomEquiv_clippedLayer hWF hC firstLayer labels
    presentations tau hepsilon state hregular hD hinjective query prescribedEll positive band]
  rw [definition73OriginalTargetPrefixSubmoleculeRealization_atom hWF hC firstLayer
    labels presentations tau hepsilon state hregular hD hinjective query hfull prescribedEll positive]

/-- Exact criterion for the existing strong certificate's UNCHANGED
uncapped layer field. No layer alignment is added as an assumption. -/
theorem definition73OriginalTargetPrefixSubmoleculeRealization_uncappedLayers_iff
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query) :
    (∀ atom : RetainedSubmoleculeAtom target Selected,
      (((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau).layers.atomLayer
        ((Realization hfull prescribedEll positive).atomEquiv atom)).1 +
          (target.layers.bounds.ellLo - 1) = (target.layers.atomLayer atom.1).1) ↔
      ∀ atom : RetainedSubmoleculeAtom target Selected,
        (target.layers.atomLayer atom.1).1 ≤ prescribedEll := by
  simp only [definition73OriginalTargetPrefixSubmoleculeRealization_clippedLayer hWF hC
    firstLayer labels presentations tau hepsilon state hregular hD hinjective query hfull
      prescribedEll positive band, firstLayer, Nat.sub_self, Nat.add_zero,
    min_eq_right_iff]

/-- Original bounded layers imply the exact existing uncapped field.
For an original [1,1] molecule this needs only prescribedEll >= 1. -/
theorem definition73OriginalTargetPrefixSubmoleculeRealization_uncappedLayers_of_upper_le
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query)
    (upper : target.layers.bounds.ellHi ≤ prescribedEll)
    (atom : RetainedSubmoleculeAtom target Selected) :
    (((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau).layers.atomLayer
      ((Realization hfull prescribedEll positive).atomEquiv atom)).1 +
        (target.layers.bounds.ellLo - 1) = (target.layers.atomLayer atom.1).1 :=
  (definition73OriginalTargetPrefixSubmoleculeRealization_uncappedLayers_iff hWF hC firstLayer
    labels presentations tau hepsilon state hregular hD hinjective query hfull prescribedEll
      positive band).mpr (fun retained => (target.layers.atomLayer retained.1).le_upper.trans upper) atom

end

end Boltzmann.Molecule.MoleculeData.WellFormed
