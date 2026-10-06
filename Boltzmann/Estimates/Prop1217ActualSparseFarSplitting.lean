module

public import Boltzmann.Estimates.Prop1217ActualFarProfileCost
public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCells
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability

/-!
# Sparse uniform original goodness and actual far cells on source states

Pull the actual bounded-slot witness classifier back through the original
physical output-state map and combine it with literal original OWN far
profiles. Each original-source cell fixes a distinct-step code with the
same original clause witnesses throughout the cell. The actual classifier
is measurable and its cost is polynomial^k times 2^original-support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Combine the actual sparse uniform-witness code and original far
profile on the unchanged source physical-state domain. -/
noncomputable def q1217ActualSparseFarSplitting (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
  let good := q1217ActualSparseWitnessSplitting (p1218_actual_output_splittingData M.data M.wellFormed A true D) T k
  let far := q1217ActualFarSplitting M lowest A candidate d D.eps
  { numCases := Fintype.card (Fin good.numCases × Fin far.numCases)
    subCase := fun state => Fintype.equivFin _
      (good.subCase (q1217ActualOutputState M.data M.wellFormed A true d state), far.subCase state) }

/-- Both profiles and the original source-to-output state map are
measurable; their finite product code therefore is measurable. -/
theorem q1217_actual_sparse_far_splitting_measurable (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    Measurable (q1217ActualSparseFarSplitting M lowest A candidate D T k).subCase := by
  exact (measurable_of_countable (Fintype.equivFin _)).comp
    (((q1217_actual_sparse_witness_splitting_measurable
      (p1218_actual_output_splittingData M.data M.wellFormed A true D) T k).comp
        (q1217_actual_output_state_measurable M.data M.wellFormed A true d)).prodMk
      (q1217_actual_far_splitting_measurable M lowest A candidate d D.eps))

/-- The genuine original-source classifier has the bounded-slot
polynomial cost times the original support-profile cost. -/
theorem q1217_actual_sparse_far_splitting_cost (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    (q1217ActualSparseFarSplitting M lowest A candidate D T k).numCases ≤
      (T.start.card * (30 * (generalCutOutputData M.data M.wellFormed A true).incidence.atomCount ^ 3 *
        (generalCutOutputData M.data M.wellFormed A true).incidence.portCount ^ 3) + 1) ^ k *
          2 ^ (initialLinkLabelSet M).card := by
  have good := q1217_actual_sparse_witness_splitting_cost
    (p1218_actual_output_splittingData M.data M.wellFormed A true D) T k
  have far := q1217_actual_far_splitting_cost M lowest A candidate d D.eps
  change Fintype.card (Fin _ × Fin _) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul good (by simpa only [Equation571InitialVertex, Fintype.card_coe] using far)

/-- A source cell fixes an admissible original sparse witness code and
the literal far profile on the SAME actual physical output and history. -/
theorem q1217_actual_sparse_far_part_spec (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualSparseFarSplitting M lowest A candidate D T k).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (part : (q1217ActualSparseFarSplitting M lowest A candidate D T k).Part index state) :
    let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
    let good := q1217ActualSparseWitnessSplitting nativeD T k
    let far := q1217ActualFarSplitting M lowest A candidate d D.eps
    let decoded := (Fintype.equivFin (Fin good.numCases × Fin far.numCases)).symm index
    q1217SparseWitnessAdmissible nativeD T
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm decoded.1)
      (q1217ActualOutputState M.data M.wellFormed A true d state) ∧
      q1217ActualFarProfile M lowest A candidate D.eps state = (Fintype.equivFin _).symm decoded.2 := by
  intro nativeD good far decoded
  have same : (good.subCase (q1217ActualOutputState M.data M.wellFormed A true d state), far.subCase state) =
      decoded := (Fintype.equivFin _).apply_eq_iff_eq_symm_apply.mp part
  constructor
  · exact q1217_actual_sparse_witness_part_admissible nativeD T k decoded.1
      (q1217ActualOutputState M.data M.wellFormed A true d state) (congrArg Prod.fst same)
  · exact (Fintype.equivFin _).apply_eq_iff_eq_symm_apply.mp (congrArg Prod.snd same)

end Boltzmann.HardSphere
