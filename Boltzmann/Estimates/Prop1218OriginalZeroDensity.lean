module

public import Boltzmann.Estimates.Prop1213OriginalPhysicalCrossing
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# The original zero-density branch has no atoms and an empty whole tally

An original atom's physical component meets a crossing line by the actual
Definition 3.20 source clause. Its crossing count contributes positively to
original rho. Hence rho = 0 leaves no original atoms, and the literal empty
cutting is a complete whole tally satisfying (12.11) for the SAME original D.
No selector, deletion, geometry, physical regularity or gain input is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Every original atom forces positive original rho through its actual
physical component's crossing line, not through an assumed density bound. -/
theorem q1218_original_rho_pos_of_atom
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (atom : M.data.incidence.Atom) :
    0 < layerSelectionRho M.data.layers M.wellFormed.bondOrientation := by
  let layer := M.data.layers.atomLayer atom
  have belongs : atom ∈ M.data.layers.atomsAt layer := by
    exact (M.data.layers.mem_atomsAt layer atom).mpr rfl
  obtain ⟨line, _witness, crossing, _onLine, _same⟩ :=
    q1213_original_physical_component_crossing M member layer ⟨atom, belongs⟩
  have positive : 0 < layerSelectionCrossingCount M.data.layers layer :=
    Finset.card_pos.mpr ⟨line, (M.data.layers.mem_linesCrossingAt layer line).mpr crossing⟩
  have summed : layerSelectionCrossingCount M.data.layers layer ≤
      ∑ l : AtomLayer M.data.layers.bounds, layerSelectionCrossingCount M.data.layers l := by
    exact Finset.single_le_sum (f := fun l : AtomLayer M.data.layers.bounds =>
      layerSelectionCrossingCount M.data.layers l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ layer)
  exact positive.trans_le (summed.trans (Nat.le_add_right _ _))

/-- Zero original rho makes the entire original atom carrier empty. -/
theorem q1218_original_rho_zero_atoms
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (zero : layerSelectionRho M.data.layers M.wellFormed.bondOrientation = 0) :
    (Finset.univ : Finset M.data.incidence.Atom) = ∅ := by
  ext atom
  exfalso
  have positive := q1218_original_rho_pos_of_atom M member atom
  omega

/-- The original zero-density branch satisfies whole (12.11) with the
literal empty complete tally and unchanged original splitting data. -/
theorem q1218_original_rho_zero_whole_equation
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (zero : layerSelectionRho M.data.layers M.wellFormed.bondOrientation = 0)
    {d : ℕ} (D : M.data.incidence.SplittingData d) (cEleven : ℝ) :
    ∃ whole : M.data.incidence.proposition1217Tally,
      whole.start = Finset.univ ∧ whole.steps = [] ∧ whole.goodCount D = 0 ∧
      whole.fourCount = 0 ∧ whole.thirtyThreeBCount = 0 ∧ whole.fortyFourCount = 0 ∧
      (∀ sa ∈ whole.steps, M.data.incidence.PieceIsThirtyThree sa.1 sa.2 →
        M.data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1211 d (whole.goodCount D) whole.fourCount cEleven
        (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) := by
  classical
  have empty := q1218_original_rho_zero_atoms M member zero
  let whole : M.data.incidence.proposition1217Tally := {
    start := Finset.univ
    steps := []
    piece_subset := by simp
    elementary := by simp
    chain := by simp
    head := by simp
    complete := empty }
  refine ⟨whole, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [whole, List.not_mem_nil, false_implies, implies_true]
  · rw [show whole.goodCount D = 0 from rfl, show whole.fourCount = 0 from rfl, zero]
    norm_num [proposition1217Equation1211, proposition1217Gain]

end Boltzmann.HardSphere
