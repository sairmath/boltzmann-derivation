module

public import Mathlib
public import Boltzmann.Basic.Definition16Sequences

/-!
# M0 candidate interface for paper Theorem 1

This module freezes only the quantifier skeleton and the explicit rate from
paper equation (1.34). The model fields remain an M0 representation interface;
the concrete paper-facing declaration is scheduled to freeze in M3.

The repaired concrete target for the explicitly classical-along-characteristics
route is `Boltzmann.Main.TheoremOneClassicalConclusionAtRate`, in
`Boltzmann.Main.TheoremOneClassicalStatement`. This abstract skeleton and the
old `concreteMainStatementModel` are compatibility interfaces, not that target.
Neither the general paper solution class nor Theorem 1 itself is frozen or
proved by introducing the repaired target.
-/

@[expose] public section

namespace Boltzmann

/-- The explicit exponent selected in paper equation (1.34). -/
noncomputable def paperTheta (d : ℕ) : ℝ :=
  Real.rpow 3 (-((d : ℝ) + 8)) / 2

/-- The exponent selected in equation (1.34) is positive. -/
theorem paperTheta_pos (d : ℕ) : 0 < paperTheta d := by
  unfold paperTheta
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)

/-- The rate of Theorem 1 is half the initial value of the layer sequence, which
is what equation (1.34) means by `theta = theta_0/2`.

The two were introduced separately -- the rate here, the sequence with the rest
of Definition 1.6 -- so this records that they are the same number and no second
convention has crept in. -/
theorem paperTheta_eq_paperThetaZero_div_two (d : ℕ) :
    paperTheta d = paperThetaZero d / 2 := rfl

/--
An M0 representation interface for the objects occurring in Theorem 1.
This is not itself a paper definition. Each field will be replaced by, or
bridged to, a reviewed concrete definition before statement freeze in M3.
-/
structure MainStatementModel (d : ℕ) where
  InitialDatum : Type
  Solution : Type
  ExternalInput : Type
  initialDataAssumptions : ℝ → ℝ → InitialDatum → Prop
  paperBoltzmannSolution : InitialDatum → Solution → Set ℝ → Prop
  maxwellianBound : ℝ → ℝ → Solution → ℝ → Prop
  correlationError :
    ExternalInput → ℝ → ℕ → ℝ → InitialDatum → Solution → ℝ
  correlationError_nonneg :
    ∀ ext ε s t f₀ f, 0 ≤ correlationError ext ε s t f₀ f

/--
The conclusion of Theorem 1 at a specified exponent. The order places the
smallness threshold before `f₀` and `f`, so it can depend only on
`d`, `T`, `β`, `A`, and `B₀` (with `d` fixed by the surrounding statement).
-/
def TheoremOneConclusionAtRate (d : ℕ) (model : MainStatementModel d)
    (θ : ℝ) : Prop :=
  ∀ (T β A B₀ : ℝ),
    0 ≤ T → 0 < β → 0 ≤ A → 0 ≤ B₀ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (ext : model.ExternalInput)
          (f₀ : model.InitialDatum) (f : model.Solution),
          model.initialDataAssumptions β B₀ f₀ →
          model.paperBoltzmannSolution f₀ f (Set.Icc 0 T) →
          model.maxwellianBound β A f T →
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log ε| →
              ∀ t : ℝ, t ∈ Set.Icc 0 T →
                model.correlationError ext ε s t f₀ f ≤ Real.rpow ε θ

/--
M0 candidate with the explicit dimension-only exponent from equation (1.34).
The concrete types hidden by `MainStatementModel` are not frozen in M0.
-/
def MainConditionalStatement (d : ℕ) (model : MainStatementModel d) : Prop :=
  2 ≤ d →
    0 < paperTheta d ∧
      TheoremOneConclusionAtRate d model (paperTheta d)

/-- The existential-rate wording printed in paper Theorem 1. -/
def MainExistentialStatement (d : ℕ) (model : MainStatementModel d) : Prop :=
  2 ≤ d →
    ∃ θ : ℝ, 0 < θ ∧ TheoremOneConclusionAtRate d model θ

/-- The explicit equation-(1.34) candidate implies the printed existential form. -/
theorem mainConditionalStatement_implies_existential
    {d : ℕ} {model : MainStatementModel d}
    (h : MainConditionalStatement d model) :
    MainExistentialStatement d model := by
  intro hd
  rcases h hd with ⟨hθ, hconclusion⟩
  exact ⟨paperTheta d, hθ, hconclusion⟩

end Boltzmann
