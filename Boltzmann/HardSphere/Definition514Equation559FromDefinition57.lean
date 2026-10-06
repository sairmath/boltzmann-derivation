module

public import Boltzmann.HardSphere.Definition514NormalizedSeparableOperatorProduct

/-!
# Equation (5.59) as a consequence of Definition 5.7(2b)

Locked source: arXiv:2408.07818v3, Definition 5.7(2b) and Remark 5.8, printed
page 41, and Part 2 of the proof of Proposition 5.16, printed page 52.

Part 2 of the proof of Proposition 5.16 derives the component factorization
`(S o 1)^Pen_{M_l} = prod_{r not in H_l} (S o 1)^Pen_{M_l(r)} o (S o 1)^Pen_{M'_l}`
with the single justification "by (5.14)", and Definition 5.7(2) states that
`(S o 1)^Pen` is used only through the properties (5.12)-(5.15), never through
its construction.  So the disconnected-union law (5.14) is the hypothesis, and
the pointwise product of component factors is the conclusion.

This file performs that derivation on the actual normalized ambient carrier.
`Definition514AmbientPenroseIsComponentComposition` is (5.14) for the actual
component decomposition of the ambient molecule, in the paper's
singles-first, retained-last order.  From it alone, the ambient Penrose term
evaluated on a separable input equals the product over components of the
component Penrose terms, and that product is written explicitly as the
retained factor times a `Finset` product over the discarded single roots.

Everything used past the hypothesis is already proved:
`definition514PaperComposeNormalizedComponentLifts_separableInput` supplies
the separable-input law for the lifted operators, from component support
disjointness and linearity alone.

The hypothesis itself is not discharged here. Remark 5.8 permits downstream
proofs to use the properties established for the constructed family, but does
not discharge their realization for an actual Lean operator family.  Nothing here constructs a Penrose family, proves (5.12), (5.13) or
(5.15), supplies the input separability for a particular physical integrand,
or proves (5.58), (5.60), (5.61) or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)

/-- **Equation (5.14) at the actual component decomposition.**  The ambient
Penrose operator is the ordered composition of the lifted component Penrose
operators, in the paper's order: the discarded single components first, the
retained component last.

This expresses the component-composition property in the lifted normalized
representation. It remains a hypothesis here: transporting the paper's literal
disconnected decomposition and establishing this property for the actual
Penrose family are separate obligations. -/
def Definition514AmbientPenroseIsComponentComposition
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (componentPenrose : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (ambientPenrose : Definition57LinearOperator
      (Configuration d M.1.data.incidence.lineCount)) : Prop :=
  ambientPenrose =
    definition57ComposeOperators
      ((definition514PaperComponentOrder M Hprev).map fun part =>
        definition514LiftedComponentOperator M Hprev d ambientLabels part
          (componentLabels part) (componentPenrose part))

/-- **Equation (5.59), in product form.**  Under (5.14) for the actual
component decomposition, the ambient Penrose operator sends the separable
component input to the product of the component Penrose outputs.

No operators are commuted and no sums are interchanged: the composition is
consumed in the printed order, and the product appears only because each
lifted operator reads its own component's coordinates. -/
theorem definition514Equation559_of_ambientPenroseIsComponentComposition
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (componentPenrose : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (ambientPenrose : Definition57LinearOperator
      (Configuration d M.1.data.incidence.lineCount))
    (h514 : Definition514AmbientPenroseIsComponentComposition M Hprev
      ambientLabels d componentLabels componentPenrose ambientPenrose)
    (input : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    ambientPenrose
        (definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
          componentLabels input (definition514PaperComponentOrder M Hprev)) z =
      definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
        componentLabels (fun part => componentPenrose part (input part))
        (definition514PaperComponentOrder M Hprev) z := by
  rw [h514]
  exact definition514PaperComposeNormalizedComponentLifts_separableInput
    M Hprev ambientLabels d componentLabels componentPenrose input z

/-! ## The paper's explicit product: retained factor times the singles -/

/-- The component product over the paper's order is the `Finset` product over
the discarded single roots, times the retained factor.  This is the shape the
printed right-hand sides of (5.58) and (5.60) use. -/
theorem definition514LiftedComponentMultiplierProduct_paperComponentOrder
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
        componentLabels multiplier
        (definition514PaperComponentOrder M Hprev) z =
      (∏ root : Definition514SingleRoot M Hprev,
        multiplier (some root)
          (definition514ComponentConfigurationAt M Hprev d ambientLabels
            (some root) (componentLabels (some root)) z)) *
        multiplier none
          (definition514ComponentConfigurationAt M Hprev d ambientLabels none
            (componentLabels none) z) := by
  rw [definition514LiftedComponentMultiplierProduct,
    definition514PaperComponentOrder, definition514SingleRootEnumeration]
  rw [List.map_append, List.prod_append, List.map_map]
  simp

/-- **Equation (5.59) in the printed shape.**  Under (5.14) for the actual
component decomposition, the ambient Penrose term on a separable input is the
retained Penrose factor times the product of the discarded single-component
Penrose factors. -/
theorem definition514Equation559_retained_mul_singles
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (componentPenrose : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (ambientPenrose : Definition57LinearOperator
      (Configuration d M.1.data.incidence.lineCount))
    (h514 : Definition514AmbientPenroseIsComponentComposition M Hprev
      ambientLabels d componentLabels componentPenrose ambientPenrose)
    (input : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    ambientPenrose
        (definition514LiftedComponentMultiplierProduct M Hprev d ambientLabels
          componentLabels input (definition514PaperComponentOrder M Hprev)) z =
      componentPenrose none (input none)
          (definition514ComponentConfigurationAt M Hprev d ambientLabels none
            (componentLabels none) z) *
        ∏ root : Definition514SingleRoot M Hprev,
          componentPenrose (some root) (input (some root))
            (definition514ComponentConfigurationAt M Hprev d ambientLabels
              (some root) (componentLabels (some root)) z) := by
  rw [definition514Equation559_of_ambientPenroseIsComponentComposition
    M Hprev ambientLabels d componentLabels componentPenrose ambientPenrose
    h514 input z,
    definition514LiftedComponentMultiplierProduct_paperComponentOrder]
  exact mul_comm _ _

end

end Boltzmann.HardSphere
