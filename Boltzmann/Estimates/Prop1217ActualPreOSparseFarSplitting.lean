module

public import Boltzmann.Estimates.Prop1217ActualSparsePhysicalReaders
public import Boltzmann.Estimates.Prop1217ActualSparseOriginalFamilyCost

/-!
# The actual sparse/far partition on the original pre-O state space

Pull the existing SAME native sparse/far classifier back along the actual
O-deletion prefix state transport. This retains every original coordinate
in the domain and every finite code, including empty cells. Measurability
comes from the actual physical maps. The decoded original witnesses and
far identities hold on each original cell, and the original family cost
is unchanged. No measure transport or final integral estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- A fixed partition of the original pre-O physical domain through the
SAME prefix and native cut, retaining the complete original code family. -/
noncomputable def q1217ActualPreOSparseFarSplitting (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
  let actual := q1217ActualSparseFarSplitting N lowest A candidate
    (q1218_actual_prefix_splittingData trace D) T k
  { numCases := actual.numCases
    subCase := fun state => actual.subCase (trace.stateTransport state) }

/-- The original-domain classifier is measurable without a source-law
identity: it is a composition of the proved actual measurable readers. -/
theorem q1217_actual_preO_sparse_far_measurable (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    Measurable (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).subCase :=
  (q1217_actual_sparse_far_splitting_measurable N lowest A candidate
    (q1218_actual_prefix_splittingData trace D) T k).comp trace.measurable_stateTransport

/-- Every original-domain cell fixes its actual native original witnesses
and its literal reached-OWN far profile after the SAME physical prefix. -/
theorem q1217_actual_preO_sparse_far_part_spec (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ)
    (index : Fin (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (part : (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).Part index state) :
    let current := q1218_actual_prefix_splittingData trace D
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true current
    let good := q1217ActualSparseWitnessSplitting nativeD T k
    let far := q1217ActualFarSplitting N lowest A candidate d D.eps
    let decoded := (Fintype.equivFin (Fin good.numCases × Fin far.numCases)).symm index
    q1217SparseWitnessAdmissible nativeD T
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm decoded.1)
      (q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)) ∧
      q1217ActualFarProfile N lowest A candidate D.eps (trace.stateTransport state) =
        (Fintype.equivFin _).symm decoded.2 :=
  q1217_actual_sparse_far_part_spec N lowest A candidate
    (q1218_actual_prefix_splittingData trace D) T k index (trace.stateTransport state) part

/-- Keeping the original domain retains every code and its proved total
family cost; empty original cells are not removed from the enumeration. -/
theorem q1217_actual_preO_sparse_far_family_cost (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data) {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ) :
    (∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)),
      (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).numCases) ≤
      (initialLinkLabelSet M).card ^ (2 * (initialLinkLabelSet M).card) *
        ((1920 * M.data.incidence.atomCount ^ 7 + 1) ^ k * 2 ^ (initialLinkLabelSet M).card) :=
  q1217_actual_sparse_original_family_cost M N trace lowest A
    (q1218_actual_prefix_splittingData trace D) T k

end Boltzmann.HardSphere
