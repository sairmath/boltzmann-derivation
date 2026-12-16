module

public import Boltzmann.HardSphere.ExactPenroseEquation529TransportDomination
public import Boltzmann.HardSphere.Lemma59Equation516

/-!
# Equation (5.12) with the right-hand side of (5.16)

Locked source: arXiv:2408.07818v3, the proof of Definition 5.7(2a) after
equation (5.31), printed page 45: "(5.12) is a simple corollary of the fact
that `1^{Λ,Γ}_M ≤ 1_M` (by Lemma 5.9) and `1_{(M_j,e)≁(M_j',e')} ≤ 1`."

`ExactPenroseEquation529TransportDomination.lean` proves (5.12) with
`1^{Λ,Γ}_M` on the right, and `Lemma59Equation516.lean` proves equation
(5.16), `1^{Λ,Γ}_M ≤ ∏_j 1_{M_j} · ∏ 1_{e overlaps e'} · 1_≺`.  Composing the
two through the monotone transport gives (5.12) with the right-hand side of
(5.16) in place of `1^{Λ,Γ}_M`.

The paper identifies that right-hand side with `1_M`.  That identification is
the only step separating this statement from the printed (5.12); it is not
made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {s_le_N : s ≤ N} {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
  {F : Definition510SelectionForest base s_le_N Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}

/-- The right-hand side of equation (5.16) for the retained molecule, on the
common carrier. -/
def equation516Majorant
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) :
    Definition57Function realization.Phase :=
  fun z => definition57Equation516RightHandSide realization.truncated
    realization.retained realization.equation510Boundary z

/-- Lemma 5.9 on the common carrier: the equation-(5.10) multiplier is at
most the (5.16) majorant. -/
theorem truncatedIndicator_le_equation516Majorant
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau) (z : realization.Phase) :
    realization.truncatedIndicator z ≤ realization.equation516Majorant z :=
  lemma59_equation516 realization.truncated realization.retained
    realization.equation510Boundary z

/-- **Equation (5.12) with the (5.16) right-hand side.**
`|(S o 1)^Pen_M f| ≤ S_M (∏_j 1_{M_j} · ∏ 1_{e overlaps e'} · 1_≺ · |f|)`. -/
theorem abs_artificialPenroseOperator_le_transport_equation516Majorant
    (realization : Definition510Equation529RetainedBoundary (d := d) base s_le_N
      Lambda two_le_Lambda Gamma F epsilon tau)
    (f : Definition57Function realization.Phase) (z0 : realization.Phase) :
    |realization.artificialPenroseOperator f z0| ≤
      realization.transportOnPhase
        (fun w => realization.equation516Majorant w * |f w|) z0 := by
  refine (realization.abs_artificialPenroseOperator_le_truncatedUnsigned f z0).trans ?_
  rw [truncatedUnsignedOperator_apply]
  apply realization.transportOnPhase_mono
  intro w
  exact mul_le_mul_of_nonneg_right (realization.truncatedIndicator_le_equation516Majorant w)
    (abs_nonneg _)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
