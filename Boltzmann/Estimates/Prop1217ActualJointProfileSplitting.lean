module

public import Boltzmann.Estimates.Prop1217ActualFarProfileCost
public import Boltzmann.Estimates.Prop1217ActualGoodProfileSplitting
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability

/-!
# Actual good/far profiles on the original source domain

Combine the fixed native tally's actual good-step profile with the literal
original reached OWN far profile. The classifier is measurably constructed
on original phases and clocks. Its explicit cost is at most
2^(starting atoms + original initial support). Each cell fixes the actual
good count and far identities while keeping the SAME physical output and
cut history. Uniform existential goodness witnesses remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- The product of the native actual-good classifier and original actual
strict-far classifier, pulled back to the unchanged source state space. -/
noncomputable def q1217ActualJointSplitting (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
  let good := q1217ActualGoodSplitting (p1218_actual_output_splittingData M.data M.wellFormed A true D) T
  let far := q1217ActualFarSplitting M lowest A candidate d D.eps
  { numCases := Fintype.card (Fin good.numCases × Fin far.numCases)
    subCase := fun state => Fintype.equivFin _
      (good.subCase (q1217ActualOutputState M.data M.wellFormed A true d state), far.subCase state) }

/-- Both profiles and the original source-to-output state map are
measurable; their finite product code therefore is measurable. -/
theorem q1217_actual_joint_splitting_measurable (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) :
    Measurable (q1217ActualJointSplitting M lowest A candidate D T).subCase := by
  exact (measurable_of_countable (Fintype.equivFin _)).comp
    (((q1217_actual_good_splitting_measurable
      (p1218_actual_output_splittingData M.data M.wellFormed A true D) T).comp
        (q1217_actual_output_state_measurable M.data M.wellFormed A true d)).prodMk
      (q1217_actual_far_splitting_measurable M lowest A candidate d D.eps))

/-- The exact classifier has the exponential atom-plus-support cost
needed before summing the original finite candidate family. -/
theorem q1217_actual_joint_splitting_cost (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) :
    (q1217ActualJointSplitting M lowest A candidate D T).numCases ≤
      2 ^ (T.start.card + (initialLinkLabelSet M).card) := by
  have good := q1217_actual_good_splitting_cost
    (p1218_actual_output_splittingData M.data M.wellFormed A true D) T
  have far := q1217_actual_far_splitting_cost M lowest A candidate d D.eps
  change Fintype.card (Fin _ × Fin _) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]
  exact Nat.mul_le_mul good (by simpa only [Equation571InitialVertex, Fintype.card_coe] using far)

/-- Same-cell states have identical actual native good counts and
literal original far profiles, with no change to physical metadata. -/
theorem q1217_actual_joint_splitting_part_invariants (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (code : Fin (q1217ActualJointSplitting M lowest A candidate D T).numCases)
    (first second : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (firstPart : (q1217ActualJointSplitting M lowest A candidate D T).Part code first)
    (secondPart : (q1217ActualJointSplitting M lowest A candidate D T).Part code second) :
    T.goodCount (q1217_actual_tally_splittingData
      (p1218_actual_output_splittingData M.data M.wellFormed A true (q1217PhysicalStateData D first)) T) =
      T.goodCount (q1217_actual_tally_splittingData
        (p1218_actual_output_splittingData M.data M.wellFormed A true (q1217PhysicalStateData D second)) T) ∧
    q1217ActualFarProfile M lowest A candidate D.eps first =
      q1217ActualFarProfile M lowest A candidate D.eps second := by
  let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
  let nativeFirst := q1217ActualOutputState M.data M.wellFormed A true d first
  let nativeSecond := q1217ActualOutputState M.data M.wellFormed A true d second
  have same := (Fintype.equivFin _).injective (firstPart.trans secondPart.symm)
  have goodSame : (q1217ActualGoodSplitting nativeD T).subCase nativeFirst =
      (q1217ActualGoodSplitting nativeD T).subCase nativeSecond := congrArg Prod.fst same
  have farSame : (q1217ActualFarSplitting M lowest A candidate d D.eps).subCase first =
      (q1217ActualFarSplitting M lowest A candidate d D.eps).subCase second := congrArg Prod.snd same
  constructor
  · exact q1217_actual_good_splitting_part_count_eq nativeD T
      ((q1217ActualGoodSplitting nativeD T).subCase nativeFirst) nativeFirst nativeSecond rfl goodSame.symm
  · exact (Fintype.equivFin _).injective farSame

end Boltzmann.HardSphere
