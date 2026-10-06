module

public import Boltzmann.Molecule.AllLineAtomPrefixBottomInput
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory

/-!
# Exact literal equation-(7.8) bottom weight on the actual prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(2)--(3),
Definition 3.6, equation (3.9), Definition 7.3 and equation (7.8),
with Remark 7.4(1), printed pages 26--27, 32--33 and 64--65.
The existing literal bottom weight is unchanged on the actual complete
ORIGINAL-BOUNDS prefix and its actual restricted bottom configuration.

Its initial-link factor is the genuinely transported admissible factor,
with exactly the original value function on the proved equal normalized
bottom configuration. The complete bottom-end product is reindexed
through BOTH actual line/bottom-end equivalences. Each original line's
bottom phase and start layer are unchanged, including every synthetic
empty line. No cardinality-only identification replaces these maps.

The spatial MINUS sign and the separate absolute value of EACH density
factor are preserved literally. This neither uses nor equates the
plus-shift equation-(3.13) input. No fullness, diameter positivity,
regular contact, time order, strict-past selection, endpoint deletion,
volume identity, shortened layer convention or history oracle is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical
open scoped BigOperators NNReal

noncomputable section

/-- The EXISTING literal-minus bottom weight at the actual restricted
target bottom is exactly the original weight, with the actual transported
admissible factor and every original bottom factor retained. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_literalEquation78BottomWeight
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    {epsilon : ℝ} (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    definition73LiteralEquation78BottomWeight
        (data := data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed)
        (wellFormed := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed)
        hlowest labels tau fA
        (data.allLineAtomPrefixOriginalBoundsAdmissibleInitialLinkFactor
          hWF selected hclosed labels epsilon factor)
        (definition73BottomEndPhaseRestriction
          (data.allLineAtomPrefixRealAssociatedState hWF selected state).1) =
      definition73LiteralEquation78BottomWeight hlowest labels tau fA factor
        (definition73BottomEndPhaseRestriction state.1) := by
  let targetEnds :=
    (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed).lineEndWellFormed
  unfold definition73LiteralEquation78BottomWeight
  apply congrArg₂ (fun first second : ℝ ↦ first * second)
  · exact congrArg factor.value
      (data.allLineAtomPrefixRealAssociatedState_normalizedBottom
        hWF selected hclosed labels state)
  · rw [← targetEnds.lineEquivBottomEnd.prod_comp,
      ← hWF.lineEndWellFormed.lineEquivBottomEnd.prod_comp]
    apply Fintype.prod_congr
    intro line
    simp only [definition73LineEquivBottomEnd_apply,
      definition73BottomEndPhaseRestriction_apply,
      definition73BottomEndStartTime_bottomEndOf]
    exact congrArg (fun phase : Boltzmann.PhasePoint d ↦
      |fA (associatedInputStartTime hlowest tau line)
        (phase.1 - (associatedInputStartTime hlowest tau line : ℝ) • phase.2, phase.2)|)
      (data.allLineAtomPrefixRealAssociatedState_bottomEndOf hWF selected hclosed state line)

end

end Boltzmann.Molecule.MoleculeData
