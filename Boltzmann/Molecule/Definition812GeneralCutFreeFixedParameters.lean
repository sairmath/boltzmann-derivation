module

public import Boltzmann.Molecule.Definition814TerminalFreeFixedEndsAreTop
public import Boltzmann.Molecule.Definition812GeneralCutAnchoredIntegral

/-!
# Actual inherited free parameters and joint dependent fixed parameters

For every actual general cut, all fixed ends in its free output are
inherited original fixed ends. The existing incident-port proof excludes
every newly created fixed copy from the free output. The resulting free
fixed tuple therefore depends measurably ONLY on the original fixed tuple,
not on a default or subsequently sampled free state.

The fixed output still reads its new copies from the SAME actual outer
free coordinates. This dependence is jointly measurable in the original
fixed tuple and the complete outer star/time tuple. These are exact finite
coordinate readers for ordinary profile-operator recursion, not native
mixed-fixed disintegration or an assumed source identity. No all-C,
terminality, fullness, fixed-end orientation, dimension or epsilon premise
is used, and empty carriers are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutFreeFixedParameters

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutFixedData
open TerminalFreeFixedEndsAreTop

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)

private theorem freeFixed_inherited (edge : Definition73FixedEdge Free) :
    ∃ original : Definition73FixedEdge M,
      generalCutFixedEdgeEquiv hp ha selection
        (generalCutOutputFixedEdge data wellFormed selection true edge) = Sum.inl original := by
  let whole : Definition73FixedEdge Whole :=
    generalCutOutputFixedEdge data wellFormed selection true edge
  have free : GeneralCutEdgeFree data wellFormed selection whole.val :=
    of_decide_eq_true
      (generalCutOutputEdgeEquiv_allocation data wellFormed selection true edge.val)
  obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited
    data wellFormed selection whole.val whole.property free
  refine ⟨original, ?_⟩
  have named : (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inl original) = whole := by
    apply Subtype.ext
    exact (generalCutFixedEdgeEquiv_symm_original_val hp ha selection original).trans inherited
  simpa only [Equiv.apply_symm_apply] using
    (congrArg (generalCutFixedEdgeEquiv hp ha selection) named).symm

/-- The actual free output's fixed tuple reads each literal inherited
original fixed edge. Its construction never evaluates a chosen free state. -/
def generalCutFreeFixedParameters (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M) :
    Definition73FixedPhaseConfiguration d Free :=
  fun edge => originalFixed (Classical.choose (freeFixed_inherited data wellFormed selection edge))

/-- Jointly varying the supplied original fixed tuple gives a measurable
free-output fixed tuple, including empty original or output carriers. -/
theorem measurable_generalCutFreeFixedParameters (d : ℕ) :
    Measurable (generalCutFreeFixedParameters data wellFormed selection d) := by
  apply measurable_pi_lambda
  intro edge
  exact measurable_pi_apply (Classical.choose (freeFixed_inherited data wellFormed selection edge))

/-- Restricting the actual anchored whole-cut parameters to the free output
is the SAME constant inherited tuple at every complete outer input. -/
theorem generalCutOutputFixedParameters_anchored_free (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (outer : Definition73RealAssociatedVariables d Free) :
    generalCutOutputFixedParameters data wellFormed selection d true
        (generalCutAnchoredParameters data wellFormed selection d originalFixed outer) =
      generalCutFreeFixedParameters data wellFormed selection d originalFixed := by
  funext edge
  change (match generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wellFormed selection true edge) with
    | Sum.inl original => originalFixed original
    | Sum.inr block => outer.1 (generalCutAnchorFreeStar data wellFormed selection block.1)) =
      originalFixed (Classical.choose (freeFixed_inherited data wellFormed selection edge))
  exact congrArg (fun named => match named with
    | Sum.inl original => originalFixed original
    | Sum.inr block => outer.1 (generalCutAnchorFreeStar data wellFormed selection block.1))
      (Classical.choose_spec (freeFixed_inherited data wellFormed selection edge))

/-- All fixed-output parameters are jointly measurable in the original
fixed tuple and SAME outer free tuple. New copies retain their actual
free-anchor dependence; inherited values retain their original identity. -/
theorem measurable_generalCutAnchoredFixedOutputParameters (d : ℕ) :
    Measurable (fun input : Definition73FixedPhaseConfiguration d M ×
        Definition73RealAssociatedVariables d Free =>
      generalCutOutputFixedParameters data wellFormed selection d false
        (generalCutAnchoredParameters data wellFormed selection d input.1 input.2)) := by
  apply measurable_pi_lambda
  intro edge
  change Measurable (fun input : Definition73FixedPhaseConfiguration d M ×
      Definition73RealAssociatedVariables d Free =>
    match generalCutFixedEdgeEquiv hp ha selection
        (generalCutOutputFixedEdge data wellFormed selection false edge) with
    | Sum.inl original => input.1 original
    | Sum.inr block => input.2.1 (generalCutAnchorFreeStar data wellFormed selection block.1))
  cases generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wellFormed selection false edge) with
  | inl original => exact (measurable_pi_apply original).comp measurable_fst
  | inr block => exact (measurable_pi_apply _).comp measurable_snd.fst

end

end Boltzmann.Molecule.GeneralCutFreeFixedParameters
