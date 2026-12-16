module

public import Boltzmann.Molecule.ActualOrderedDistributionRealization
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition818RegularIntegralSplitting

/-!
# Actual literal Q_M and Q_M 1_P in the ordered joint distribution

Definition 7.3 (7.6), literal (7.8), Proposition 8.14 / Remark 8.15 and
the splitting step of Proposition 8.18. The ROOT molecule is full, as in
P8.18; no output is required full. The existing normalized full regular
associated functional is identified with the positive joint realization of
the actual FF/FX/X hybrid profile composition. Projection from the joint
carrier is proved using the SAME residual-Dirac history measure, not by
inserting independent fixed-coordinate volume.

The actual printed-minus input, strict signed-time domain, initial links,
labels, bottom ends and source epsilon normalization are retained literally.
The positive measure permits measurable event restrictions and finite
splitting without Q L1, compactness or indicator-profile convergence. This
is a local regular-source distributional consumer, not physical prescribed
acceptance, every-fixed classical kernels or arbitrary complete sequences.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOrderedLiteralIntegral

open Classical MeasureTheory Set
open NonfullFixedCoordinateTransfer ActualOrderedDistributionRealization
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open scoped ENNReal

noncomputable section

variable {d : ℕ} {M : RawIncidence}

/-- At the genuinely full ROOT, forgetting the retained fixed block recovers
the existing full source. Both sides are exact images of the same history
measure; no constant-volume or conditional-measure argument is used. -/
theorem nonfullFixedRegularJointMeasure_map_fst
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon).map Prod.fst =
      schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon := by
  rw [nonfullFixedRegularJointMeasure_eq_residual_map schedule hpath presentations epsilon,
    Measure.map_map measurable_fst
      (((definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations).symm.trans
        nonfullFixedCoordinateMeasurableEquiv).measurable)]
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedMeasure
  congr 1

private theorem lintegral_nonfull_fst
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ joint, Q joint.1
      ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫⁻ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon := by
  rw [← nonfullFixedRegularJointMeasure_map_fst schedule hfull hpath presentations epsilon]
  exact (lintegral_map hQ measurable_fst).symm

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (childSelection : Finset
    (MoleculeData.incidence (generalCutOutputData data wellFormed selection true)).Atom)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
  (radialProfiles : data.incidence.Atom → ℝ → ℝ)
  (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
  (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
  (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
  (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
  (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
  (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
  (hfull : data.IsFull)

local notation "Ordered" => orderedDistributionMeasure data wellFormed selection schedule
  presentations childSelection hd hepsilon vectorProfiles radialProfiles
  vectorNonnegative radialNonnegative vectorCompact radialCompact vectorMass radialMass

private theorem associatedLIntegral_eq_ordered
    {Q : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon Q = ∫⁻ joint, Q joint.1 ∂Ordered := by
  rw [orderedDistributionMeasure_eq_original, lintegral_smul_measure,
    lintegral_nonfull_fst schedule hfull wellFormed.linePathWellFormed presentations epsilon hQ]
  rfl

variable (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
local notation "positiveQ" => (fun input => ENNReal.ofReal (literalQ input))

private theorem measurable_positiveLiteral : Measurable positiveQ :=
  ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input
        hfull lowest labels tau fA initialLinks))

/-- The original literal Q_M is evaluated by the actual positive ordered
joint distribution, with the source epsilon factor present exactly once. -/
theorem fullRegularAssociatedLIntegral_literal_eq_ordered :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon positiveQ =
      ∫⁻ joint, ENNReal.ofReal (literalQ joint.1) ∂Ordered := by
  exact associatedLIntegral_eq_ordered data wellFormed selection schedule presentations
    childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass hfull
    (measurable_positiveLiteral data wellFormed hfull lowest labels tau fA initialLinks)

/-- SAME actual literal Q_M and SAME measurable subcase P, pulled back
together to the joint carrier. No profile convergence for 1_P is asserted. -/
theorem fullRegularAssociatedLIntegral_literal_indicator_eq_ordered
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon (event.indicator positiveQ) =
      ∫⁻ joint, event.indicator positiveQ joint.1 ∂Ordered := by
  exact associatedLIntegral_eq_ordered data wellFormed selection schedule presentations
    childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass hfull
    ((measurable_positiveLiteral data wellFormed hfull lowest labels tau fA initialLinks).indicator
      hevent)

/-- Literal finite subcases on the actual ordered distribution. Only the
original literal support must be covered; lower infinite values are kept.
The existing splitting theorem supplies the algebra, not a new partition
or a replacement physical-event assumption. -/
theorem fullRegularAssociatedLIntegral_literal_eq_sum_ordered
    {ι : Type*} (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d data.incidence))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    (hcover : Function.support literalQ ⊆ ⋃ j ∈ pieces, cells j) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
      presentations epsilon positiveQ =
      ∑ j ∈ pieces, ∫⁻ joint, (cells j).indicator positiveQ joint.1 ∂Ordered := by
  have positiveCover : Function.support positiveQ ⊆ ⋃ j ∈ pieces, cells j := by
    intro input nonzero
    apply hcover
    change literalQ input ≠ 0
    intro zero
    exact nonzero (by simp only [zero, ENNReal.ofReal_zero])
  calc
    _ = ∑ j ∈ pieces,
        schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
          presentations epsilon ((cells j).indicator positiveQ) :=
      schedule.definition73FullRegularAssociatedLIntegral_eq_sum_indicator
        hfull wellFormed.linePathWellFormed presentations epsilon pieces cells
        hmeasurable hdisjoint
        (measurable_positiveLiteral data wellFormed hfull lowest labels tau fA initialLinks)
        positiveCover
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact fullRegularAssociatedLIntegral_literal_indicator_eq_ordered
        data wellFormed selection schedule presentations childSelection hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass hfull lowest labels tau fA initialLinks
        (cells j) (hmeasurable j hj)

end

end Boltzmann.Molecule.ActualOrderedLiteralIntegral
