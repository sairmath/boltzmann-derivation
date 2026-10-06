module

public import Boltzmann.HardSphere.Section5ErrorMarkedPermutationAverage

/-!
# The original error permutation average of positive marked integrals

For every original error representative, retain ALL previous-label subsets
and their actual geometric positive nonroot integrals. Corresponding marks
have exactly the same physical input under a nonroot label permutation.
The complete ENNReal row is therefore invariant, and the original inverse
nonroot factorial gives coefficient one even when the row is infinite.

This is only the coherent absolute E_H contribution after the actual native
operator has legally split its finite marked sum. No real source integral
is substituted for a positive integral, no geometric L1 or measurability is
assumed, and no sum is moved through a geometric lintegral. The actual
residual keeps its own original permutation average elsewhere.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ErrorMarkedPositivePermutationAverage
open Classical Boltzmann.Molecule MeasureTheory
open Section5MarkedCoordinateRelabeling Section5GeometricCSourceWeight
open Section5ErrorMarkedPermutationAverage Definition322323GeometricDynamicsIntegral
open scoped BigOperators NNReal ENNReal
noncomputable section

private instance marksFintype {incidence : RawIncidence} (labels : LineLabeling incidence ℕ) :
    Fintype {previous : Finset ℕ // previous ⊆ labels.labelSet} :=
  Fintype.subtype labels.labelSet.powerset (fun _ => Finset.mem_powerset)

variable {caps : Definition57Parameters} {ell s d : ℕ}
  (M : Definition57ExactFError caps ell s)
  (deleted : AllODeletedCMolecule M.1.data)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)

/-- The complete ALL-mark row of the original geometric positive integrals
at the original native root. Every term has the original epsilon factor,
full nonroot volume and supplied deletion; infinity is retained. -/
def positiveMarkedPermutationRow (permutation : NonrootLinePermutation M.1)
    (root : MoleculeRootConfiguration d M.1.data) : ℝ≥0∞ :=
  ∑ previous : {previous : Finset ℕ // previous ⊆
      (M.1.relabelByNonrootPermutation permutation).labels.labelSet},
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d M.1.data, ENNReal.ofReal
        (geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (sourceInput (M.1.relabelByNonrootPermutation permutation) previous.1 previous.2
            (fun point => |factor point|) (fun phases => |cumulant.value previous.1 phases|))
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))))

private theorem corresponding_mark_eq (permutation : NonrootLinePermutation M.1)
    (previous : {previous : Finset ℕ // previous ⊆ M.1.labels.labelSet})
    (root : MoleculeRootConfiguration d M.1.data) :
    let target := M.1.relabelByNonrootPermutation permutation
    let mapped := marksEquiv M.1.labels target.labels previous
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d M.1.data, ENNReal.ofReal
        (geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (sourceInput target mapped.1 mapped.2 (fun point => |factor point|)
            (fun phases => |cumulant.value mapped.1 phases|))
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))) =
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d M.1.data, ENNReal.ofReal
        (geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (sourceInput M.1 previous.1 previous.2 (fun point => |factor point|)
            (fun phases => |cumulant.value previous.1 phases|))
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))) := by
  let target := M.1.relabelByNonrootPermutation permutation
  let mapped := marksEquiv M.1.labels target.labels previous
  have sameLines := selectedLines M.1.labels target.labels previous
  have prior : (fun phases => |cumulant.value mapped.1 phases|) =
      (fun phases => |cumulant.value previous.1 phases|) ∘
        previousConfiguration M.1 target.labels previous.1 mapped.1 previous.2 mapped.2 sameLines := by
    funext phases
    exact congrArg abs (cumulant.natural
      (previousLabelEquiv M.1 target.labels previous.1 mapped.1 previous.2 mapped.2 sameLines) phases)
  have inputEq :
      sourceInput target mapped.1 mapped.2 (fun point => |factor point|)
          (fun phases => |cumulant.value mapped.1 phases|) =
        sourceInput M.1 previous.1 previous.2 (fun point => |factor point|)
          (fun phases => |cumulant.value previous.1 phases|) := by
    rw [prior]
    exact sourceInput_relabel M.1 target.labels previous.1 mapped.1 previous.2 mapped.2 sameLines
      (fun point => |factor point|) (fun phases => |cumulant.value previous.1 phases|)
  exact congrArg (fun input : Configuration d M.1.data.incidence.lineCount → ℝ =>
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d M.1.data, ENNReal.ofReal
        (geometricUnsignedOperator deleted Identity.equivFin hd positive tau input
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))))) inputEq

/-- Auxiliary nonroot renaming leaves the complete ALL-mark positive row
unchanged pointwise at the same native root, without any integrability
or finiteness requirement on the positive integrals. -/
theorem positiveMarkedPermutationRow_eq_identity (permutation : NonrootLinePermutation M.1)
    (root : MoleculeRootConfiguration d M.1.data) :
    positiveMarkedPermutationRow M deleted hd positive tau factor cumulant permutation root =
      positiveMarkedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
  unfold positiveMarkedPermutationRow
  let names := marksEquiv M.1.labels (M.1.relabelByNonrootPermutation permutation).labels
  let targetValue (previous : {previous : Finset ℕ // previous ⊆
      (M.1.relabelByNonrootPermutation permutation).labels.labelSet}) : ℝ≥0∞ :=
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
      (∫⁻ nonroot : MoleculeNonrootConfiguration d M.1.data, ENNReal.ofReal
        (geometricUnsignedOperator deleted Identity.equivFin hd positive tau
          (sourceInput (M.1.relabelByNonrootPermutation permutation) previous.1 previous.2
            (fun point => |factor point|) (fun phases => |cumulant.value previous.1 phases|))
          (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))))
  refine (names.sum_comp targetValue).symm.trans ?_
  apply Finset.sum_congr rfl
  intro previous _
  exact corresponding_mark_eq M deleted hd positive tau factor cumulant permutation previous root

/-- The complete original nonroot-permutation average has coefficient one
on the coherent ALL-mark positive row. The factorial is nonzero and finite,
so the identity includes infinite rows and zero nonroot lines. -/
theorem positiveMarkedPermutationAverage_eq_identity
    (root : MoleculeRootConfiguration d M.1.data) :
    ENNReal.ofReal (definition48InverseFactorialReal M.1.data.layers.nonrootLineNumber) *
      (∑ permutation : NonrootLinePermutation M.1,
        positiveMarkedPermutationRow M deleted hd positive tau factor cumulant permutation root) =
      positiveMarkedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
  have total : (∑ permutation : NonrootLinePermutation M.1,
      positiveMarkedPermutationRow M deleted hd positive tau factor cumulant permutation root) =
      (M.1.data.layers.nonrootLineNumber.factorial : ℝ≥0∞) *
        positiveMarkedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
    calc
      _ = ∑ _permutation : NonrootLinePermutation M.1,
          positiveMarkedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
        apply Finset.sum_congr rfl
        intro permutation _
        exact positiveMarkedPermutationRow_eq_identity M deleted hd positive tau factor cumulant permutation root
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card, nsmul_eq_mul]
  rw [total, definition48InverseFactorialReal_eq,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos M.1.data.layers.nonrootLineNumber),
    ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel_left
    (by exact_mod_cast Nat.factorial_ne_zero M.1.data.layers.nonrootLineNumber)
    (ENNReal.natCast_ne_top _)

end
end Boltzmann.HardSphere.Section5ErrorMarkedPositivePermutationAverage
