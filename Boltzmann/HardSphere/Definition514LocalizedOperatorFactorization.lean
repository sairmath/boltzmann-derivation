module

public import Boltzmann.HardSphere.Definition514PaperComponentOrder
public import Boltzmann.HardSphere.Definition514PhysicalLocalityFrontier

/-!
# Actual-support separation of local operators and input multipliers

Each residual/single component is placed on its literal ambient support.
The locality module proves that an arbitrary linear lift from one component commutes with a
local scalar multiplier from every different component.  Consequently an
ordered duplicate-free block of factors `L_i ∘ m_i` separates into the same
ordered block of bare lifts, followed by multiplication by all local factors.

The canonical corollary uses the singles-first, residual-last component list and
retains the residual multiplier even for an empty residual carrier.  No two
bare component operators are commuted.  In particular, the supplied local
operators are not identified with physical flows or Penrose operators, and
this file does not prove (5.58), (5.59), (5.60), or Proposition 5.16.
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

/-- Lift one arbitrary actual component operator to the literal one-based
ambient configuration carrier. -/
def definition514ComponentBareLiftOnAmbient
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (operator : Definition57LinearOperator (Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)) :
    Definition57LinearOperator
      (Definition51FullConfiguration d M.1.data.incidence.lineCount) :=
  Definition510Equation529RetainedBoundary.liftPartialLinearOperator
    (definition514ComponentParticleSubset M Hprev ambientLabels part)
    (definition57ConjugateLinearOperator
      (definition514ComponentConfigurationEquiv M Hprev ambientLabels d part labels)
      operator)

/-- Pull one supplied local scalar back along the actual component reader. -/
def definition514ComponentMultiplierOnAmbient
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ :=
  fun z => multiplier
    (definition514ReadComponentConfiguration M Hprev ambientLabels d part labels z)

/-- The actual-support local factor `bare lift ∘ local multiplication`. -/
def definition514LocalizedComponentOperator
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (operator : Definition57LinearOperator (Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (multiplier : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    Definition57LinearOperator
      (Definition51FullConfiguration d M.1.data.incidence.lineCount) :=
  (definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part labels
    operator).comp
      (definition57MultiplicationOperator
        (definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d part
          labels multiplier))

/-- Ordered actual-support local factors, with repetitions retained in the
definition.  The separation theorem below requires a `Nodup` certificate. -/
def definition514LocalizedComponentOperators
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev))) :
    List (Definition57LinearOperator
      (Definition51FullConfiguration d M.1.data.incidence.lineCount)) :=
  parts.map fun part => definition514LocalizedComponentOperator M Hprev
    ambientLabels d part (componentLabels part) (operator part) (multiplier part)

/-- Pointwise ordered product of the same actual component multipliers. -/
def definition514ComponentMultiplierProductOnAmbient
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev))) :
    Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ :=
  fun z => (parts.map fun part =>
    definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d part
      (componentLabels part) (multiplier part) z).prod

/-- A duplicate-free ordered block of actual component factors separates
into the unchanged ordered bare-operator block followed by the product of
all actual local multipliers.  No two bare operators are commuted. -/
theorem definition514LocalizedComponentOperators_factorization
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (parts : List (Option (Definition514SingleRoot M Hprev)))
    (hnodup : parts.Nodup) :
    definition57ComposeOperators
        (definition514LocalizedComponentOperators M Hprev ambientLabels d
          componentLabels operator multiplier parts) =
      (definition57ComposeOperators (parts.map fun part =>
        definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
          (componentLabels part) (operator part))).comp
        (definition57MultiplicationOperator
          (definition514ComponentMultiplierProductOnAmbient M Hprev
            ambientLabels d componentLabels multiplier parts)) := by
  induction parts with
  | nil =>
      apply LinearMap.ext
      intro f
      funext z
      change f z = 1 * f z
      ring
  | cons first rest ih =>
      have hfirstNotMem : first ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hrest := ih hrestNodup
      let firstMultiplier := definition57MultiplicationOperator
        (definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d first
          (componentLabels first) (multiplier first))
      have hblockCommutes : Definition57OperatorsCommute
          (definition57ComposeOperators (rest.map fun part =>
            definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
              (componentLabels part) (operator part))) firstMultiplier := by
        apply definition57ComposeOperators_commutes_with
        intro lifted hlifted
        rcases List.mem_map.mp hlifted with ⟨second, hsecond, rfl⟩
        have hne : first ≠ second := by
          intro heq
          subst second
          exact hfirstNotMem hsecond
        exact definition514ComponentLift_commutesWith_otherMultiplication
          M Hprev ambientLabels d second first hne
            (componentLabels second) (componentLabels first)
            (operator second) (multiplier first)
      apply LinearMap.ext
      intro f
      funext z
      change definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d first
          (componentLabels first) (operator first)
          (firstMultiplier
            (definition57ComposeOperators
              (definition514LocalizedComponentOperators M Hprev ambientLabels d
                componentLabels operator multiplier rest) f)) z = _
      rw [hrest]
      apply congrArg (fun value =>
        definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d first
          (componentLabels first) (operator first) value z)
      have hswap := congrArg
        (fun composed : Definition57LinearOperator
            (Definition51FullConfiguration d M.1.data.incidence.lineCount) =>
          composed
            (definition57MultiplicationOperator
              (definition514ComponentMultiplierProductOnAmbient M Hprev
                ambientLabels d componentLabels multiplier rest) f))
        hblockCommutes
      change definition57ComposeOperators (rest.map fun part =>
          definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
            (componentLabels part) (operator part))
          (firstMultiplier
            (definition57MultiplicationOperator
              (definition514ComponentMultiplierProductOnAmbient M Hprev
                ambientLabels d componentLabels multiplier rest) f)) =
        firstMultiplier
          (definition57ComposeOperators (rest.map fun part =>
            definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
              (componentLabels part) (operator part))
            (definition57MultiplicationOperator
              (definition514ComponentMultiplierProductOnAmbient M Hprev
                ambientLabels d componentLabels multiplier rest) f)) at hswap
      change firstMultiplier
          (definition57ComposeOperators (rest.map fun part =>
            definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
              (componentLabels part) (operator part))
            (definition57MultiplicationOperator
              (definition514ComponentMultiplierProductOnAmbient M Hprev
                ambientLabels d componentLabels multiplier rest) f)) =
        definition57ComposeOperators (rest.map fun part =>
          definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
            (componentLabels part) (operator part))
          (definition57MultiplicationOperator
            (definition514ComponentMultiplierProductOnAmbient M Hprev
              ambientLabels d componentLabels multiplier (first :: rest)) f)
      rw [← hswap]
      apply congrArg (definition57ComposeOperators (rest.map fun part =>
        definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
          (componentLabels part) (operator part)))
      funext point
      change definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d first
          (componentLabels first) (multiplier first) point *
          (definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
            componentLabels multiplier rest point * f point) =
        definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
          componentLabels multiplier (first :: rest) point * f point
      simp only [definition514ComponentMultiplierProductOnAmbient,
        List.map_cons, List.prod_cons]
      ring

/-- On the canonical paper component list, the actual ambient multiplier
is the finite product of all single-component factors times the retained
residual factor. -/
theorem definition514PaperComponentMultiplierProductOnAmbient_eq
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ComponentMultiplierProductOnAmbient M Hprev ambientLabels d
      componentLabels multiplier (definition514PaperComponentOrder M Hprev) z =
      (∏ root : Definition514SingleRoot M Hprev,
        definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d (some root)
          (componentLabels (some root)) (multiplier (some root)) z) *
        definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d none
          (componentLabels none) (multiplier none) z := by
  simp only [definition514ComponentMultiplierProductOnAmbient,
    definition514PaperComponentOrder, definition514SingleRootEnumeration,
    List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    Finset.prod_map_toList, Function.comp_def]

/-- Canonical singles-first/residual-last separation on the literal ambient
carrier.  The residual local factor acts first inside the displayed ordered
composition; the bare operator order is unchanged. -/
theorem definition514PaperLocalizedComponentOperators_factorization
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (operator : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition57LinearOperator (Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (multiplier : ∀ part : Option (Definition514SingleRoot M Hprev),
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    let parts := definition514PaperComponentOrder M Hprev
    let bare := parts.map fun part =>
      definition514ComponentBareLiftOnAmbient M Hprev ambientLabels d part
        (componentLabels part) (operator part)
    let value := fun z =>
      (∏ root : Definition514SingleRoot M Hprev,
        definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d (some root)
          (componentLabels (some root)) (multiplier (some root)) z) *
        definition514ComponentMultiplierOnAmbient M Hprev ambientLabels d none
          (componentLabels none) (multiplier none) z
    definition57ComposeOperators
        (definition514LocalizedComponentOperators M Hprev ambientLabels d
          componentLabels operator multiplier parts) =
      (definition57ComposeOperators bare).comp
        (definition57MultiplicationOperator value) := by
  intro parts bare value
  have hfactor := definition514LocalizedComponentOperators_factorization
    M Hprev ambientLabels d componentLabels operator multiplier parts
      (definition514PaperComponentOrder_spec M Hprev).1
  have hvalue : definition514ComponentMultiplierProductOnAmbient M Hprev
      ambientLabels d componentLabels multiplier parts = value := by
    funext z
    exact definition514PaperComponentMultiplierProductOnAmbient_eq
      M Hprev ambientLabels d componentLabels multiplier z
  rw [hvalue] at hfactor
  exact hfactor

end

end Boltzmann.HardSphere
