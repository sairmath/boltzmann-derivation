module

public import Boltzmann.Molecule.Definition73AssembledChronologicalCollisionAtoms
public import Boltzmann.Molecule.Definition73ODeletionTimeDomain
public import Boltzmann.HardSphere.CanonicalPositiveBandPrescribedReduction

/-!
# Actual original-target atoms and clipped positive-prefix layers

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
Definition 3.17 with its COMPLETE Footnote 6 and final all-O-deletion
paragraph, printed pages 27--30, and Definition 8.1(3), page 68.

The target below is an ORIGINAL well-formed C-molecule, not a renamed
collision-word molecule. Its actual regular whole-domain state constructs
the trajectory and its chronological collision word. The existing exact
chronological event equivalence identifies EVERY word atom with an actual
original target atom strictly before the query. C-classification removes
only the collision-kind subtype; positivity from the original domain
removes only the redundant nonnegative-time proof. No atom is discarded
on a particle-pair coincidence, and no bijection is assumed.

For an actual `AllODeletion source target`, instantiate the original target
with `deletion.target_wellFormed` and `deletion.target_isCMolecule`, and the
state with `deletion.definition73RealAssociatedStateTransport state`.
The existing all-O transport theorems derive its complete regularity,
whole-domain membership and injective clocks from the source. This does
not replace the supplied terminal target by the word or choose a new
deletion. Fullness is not required for this atom-only result.

The lowest original layer is explicitly ONE, so no clock-origin shift is
introduced. On the literal positive Footnote-6 band the actual prescribed
word layer is `min prescribedEll originalLayer`, at the SAME decoded atom.
The un-clipped physical-layer field of the stronger auxiliary
`Definition317PositiveCandidateSubmoleculeRealization` is not asserted or
changed. No original/word boundary, port or line realization, oracle
acceptance, zero-layer first-band repair or terminal-germ invariance is
claimed. The cutoff remains strict, including at a terminal collision.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem closedLayer_eq_of_strict_original_window
    (tau : PositiveLayerWidth) (layer : ℕ) (layerPositive : 1 ≤ layer)
    (time : ℝ≥0)
    (window : ((layer : ℝ) - 1) * (tau.1 : ℝ) < (time : ℝ) ∧
      (time : ℝ) < (layer : ℝ) * (tau.1 : ℝ)) :
    physicalCollisionWordClosedLayer tau time = layer := by
  have widthPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have predecessor : ((layer - 1 : ℕ) : ℝ) = (layer : ℝ) - 1 := by
    rw [Nat.cast_sub layerPositive, Nat.cast_one]
  have ceiling : Nat.ceil ((time : ℝ) / (tau.1 : ℝ)) = layer := by
    apply (Nat.ceil_eq_iff (by omega : layer ≠ 0)).mpr
    constructor
    · rw [predecessor]
      exact (lt_div_iff₀ widthPositive).mpr window.1
    · exact (div_le_iff₀ widthPositive).mpr window.2.le
  simp only [physicalCollisionWordClosedLayer, ceiling]
  exact max_eq_right layerPositive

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

include firstLayer in
private def originalStrictCollisionAtomEquiv :
    {atom : target.incidence.CollisionAtom //
      0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} ≃
      {atom : target.incidence.Atom // state.2 atom < (query : ℝ)} where
  toFun atom := ⟨atom.1.1, atom.2.2⟩
  invFun atom := ⟨⟨atom.1, hC atom.1⟩,
    (mem_definition73NonnegativeTimeOrthant_iff.mp
      (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant target.layers tau
        (by simpa only [firstLayer] using (le_refl 1)) hD)) atom.1, atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv atom := by
    apply Subtype.ext
    rfl

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular

/-- The ACTUAL word atoms are exactly the retained ORIGINAL target atoms.
The forward map is the existing chronological event reader, not a new
matching of equal counts or an assumed source/word correspondence. -/
def definition73OriginalTargetPrefixAtomEquiv :
    (physicalCollisionWordRawIncidence Word).Atom ≃
      {atom : target.incidence.Atom // state.2 atom < (query : ℝ)} :=
  (physicalCollisionWordAtomEquivIdentity Word).symm.trans
    ((finCongr (RegularTrajectoryOn.strictPastCollisionOrderedPairs_length Regular)).trans
      ((hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
        labels presentations hepsilon state hregular hD.2 hinjective query).trans
        (originalStrictCollisionAtomEquiv hC firstLayer tau state hD query)))

/-- Decode the same actual word atom and recover its literal original
real clock. In particular repeated particle pairs remain distinct atoms. -/
theorem definition73OriginalTargetPrefixAtomEquiv_time
    (atom : (physicalCollisionWordRawIncidence Word).Atom) :
    state.2 ((definition73OriginalTargetPrefixAtomEquiv hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query) atom).1 =
        (RegularTrajectoryOn.strictPastCollisionWordAtomTime Regular atom : ℝ) := by
  change state.2 ((hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
    labels presentations hepsilon state hregular hD.2 hinjective query)
      (Fin.cast (RegularTrajectoryOn.strictPastCollisionOrderedPairs_length Regular)
        ((physicalCollisionWordAtomEquivIdentity Word).symm atom))).1.1 = _
  exact hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv_time
    labels presentations hepsilon state hregular hD.2 hinjective query
    (Fin.cast (RegularTrajectoryOn.strictPastCollisionOrderedPairs_length Regular)
      ((physicalCollisionWordAtomEquivIdentity Word).symm atom))

/-- The literal positive-band word layer is the clipped ORIGINAL layer at
the SAME decoded target atom. The original Footnote-6 band is retained;
the strict original domain proves the unique un-clipped closed layer. -/
theorem definition73OriginalTargetPrefixAtomEquiv_clippedLayer
    (prescribedEll : ℕ) (prescribedEllPositive : 1 ≤ prescribedEll)
    (_band : InPrescribedLayerBand prescribedEll tau.1 query)
    (atom : (physicalCollisionWordRawIncidence Word).Atom) :
    ((RegularTrajectoryOn.strictPastCollisionWordPrescribedMoleculeData Regular
      prescribedEll prescribedEllPositive tau).layers.atomLayer atom).1 =
      min prescribedEll
        (target.layers.atomLayer
          ((definition73OriginalTargetPrefixAtomEquiv hWF hC firstLayer labels
            presentations tau hepsilon state hregular hD hinjective query) atom).1).1 := by
  change min prescribedEll
    (physicalCollisionWordClosedLayer tau
      (RegularTrajectoryOn.strictPastCollisionWordAtomTime Regular atom)) = _
  apply congrArg (fun layer : ℕ ↦ min prescribedEll layer)
  apply closedLayer_eq_of_strict_original_window
  · have lower := (target.layers.atomLayer
      ((definition73OriginalTargetPrefixAtomEquiv hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query) atom).1).lower_le
    simpa only [firstLayer] using lower
  · rw [← definition73OriginalTargetPrefixAtomEquiv_time hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query atom]
    exact hD.1 _

end

end Boltzmann.Molecule.MoleculeData.WellFormed
