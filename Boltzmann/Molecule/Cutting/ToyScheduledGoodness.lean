module

public import Boltzmann.Molecule.Cutting.ToyLayerScheduleTimes
public import Boltzmann.Molecule.Cutting.ToyGoodnessNeighborhood

/-!
# A separated original reader from the existing atom schedule

The constructed reader uses actual edge indices for one velocity coordinate
and the proved strict scheduled layer times. This supplies the original
all-33 goodness predicate on a nonempty singleton and, for a strict gap,
an open neighborhood. The original Q splitting interfaces can then be used
on those sets. These reader coordinates do not assert collision equations,
membership in Delta support, or a nonzero molecular operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- An actual all-edge reader with original scheduled atom times and
distinct original-edge velocities spaced by the same positive time gap. -/
def toyScheduledGoodnessReader (M : RawIncidence) (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) : Definition73AllEdgeRealAssociatedVariables d M :=
  ⟨fun edge => ⟨0, EuclideanSpace.single (⟨0, hd⟩ : Fin d)
      ((tau.1 : ℝ) / (M.atomCount + 1 : ℝ) * (edge.val.val : ℝ))⟩,
    definition73AtomTimeCoe M (layers.toyScheduledLayerTimes schedule tau)⟩

private theorem scheduledReader_velocity_gap
    (M : RawIncidence) (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) {first second : M.Edge} (hne : first ≠ second) :
    (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) ≤
      dist ((M.toyScheduledGoodnessReader layers schedule tau d hd).1 first).2
        ((M.toyScheduledGoodnessReader layers schedule tau d hd).1 second).2 := by
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hstep : (0 : ℝ) < (tau.1 : ℝ) / (M.atomCount + 1 : ℝ) := by positivity
  have hi : first.val.val ≠ second.val.val :=
    fun heq => hne (Identity.equivFin.injective (Fin.ext heq))
  have hgap : (1 : ℝ) ≤ |(first.val.val : ℝ) - (second.val.val : ℝ)| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have h : (first.val.val : ℝ) + 1 ≤ (second.val.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h : (second.val.val : ℝ) + 1 ≤ (first.val.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  simp only [toyScheduledGoodnessReader, PiLp.dist_single_same, Real.dist_eq]
  rw [← mul_sub, abs_mul, abs_of_pos hstep]
  simpa using mul_le_mul_of_nonneg_left hgap hstep.le

/-- The constructed reader has the original strict associated time domain.
This is a time assertion, independent of any collision velocity equation. -/
theorem toyScheduledGoodnessReader_time_domain
    (M : RawIncidence) (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (hpositive : 1 ≤ layers.bounds.ellLo)
    (hmono : layers.ParentLayersMonotone) :
    definition73AtomTimeToNNReal M (M.toyScheduledGoodnessReader layers schedule tau d hd).2 ∈
      definition73AssociatedTimeDomain layers tau := by
  change definition73AtomTimeToNNReal M
    (definition73AtomTimeCoe M (layers.toyScheduledLayerTimes schedule tau)) ∈ _
  rw [definition73AtomTimeToNNReal_coe]
  exact layers.toyScheduledLayerTimes_mem_domain schedule tau hpositive hmono

/-- At the stated original epsilon gap, the actual singleton reader set
is nonempty and every original 33 piece is good on its entire support. -/
theorem toyScheduledGoodnessReader_good
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (hpositive : 1 ≤ layers.bounds.ellLo)
    (epsilon : ℝ) (hsmall : initialLinkFarFactor d epsilon ≤
      (tau.1 : ℝ) / (M.atomCount + 1 : ℝ)) :
    ({M.toyScheduledGoodnessReader layers schedule tau d hd} :
      Set (Definition73AllEdgeRealAssociatedVariables d M)).Nonempty ∧
      M.ToyAllThirtyThreeGood layers d epsilon
        {M.toyScheduledGoodnessReader layers schedule tau d hd} := by
  apply M.toy_allThirtyThreeGood_of_separation hpath hC hacyclic htop hbottom
    layers d epsilon _ (Set.singleton_nonempty _)
  · intro first second hne reader hreader
    have heq := Set.mem_singleton_iff.mp hreader
    subst reader
    exact hsmall.trans (layers.toyScheduledLayerTimes_separated schedule tau hpositive hne)
  · intro first second hne reader hreader
    have heq := Set.mem_singleton_iff.mp hreader
    subst reader
    exact hsmall.trans (scheduledReader_velocity_gap M layers schedule tau d hd hne)

/-- A strict original gap supplies an open all-good neighborhood of this
same reader, keeping the actual atom and edge identities throughout. -/
theorem toyScheduledGoodnessReader_open_good
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (layers : LayerData M)
    (schedule : M.Definition73AtomLinearization) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (hpositive : 1 ≤ layers.bounds.ellLo)
    (epsilon : ℝ) (hsmall : initialLinkFarFactor d epsilon <
      (tau.1 : ℝ) / (M.atomCount + 1 : ℝ)) :
    ∃ U : Set (Definition73AllEdgeRealAssociatedVariables d M),
      IsOpen U ∧ M.toyScheduledGoodnessReader layers schedule tau d hd ∈ U ∧
        M.ToyAllThirtyThreeGood layers d epsilon U := by
  apply M.toy_exists_open_good_neighborhood hpath hC hacyclic htop hbottom
    layers d epsilon (M.toyScheduledGoodnessReader layers schedule tau d hd)
  · intro first second hne
    exact hsmall.trans_le (layers.toyScheduledLayerTimes_separated schedule tau hpositive hne)
  · intro first second hne
    exact hsmall.trans_le (scheduledReader_velocity_gap M layers schedule tau d hd hne)

end

end Boltzmann.Molecule.RawIncidence
