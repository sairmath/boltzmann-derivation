module

public import Boltzmann.HardSphere.Proposition516Equation569ClassSizeRecombination

/-!
# Conditional class-average factorization template for (5.67)--(5.69)

The supplied residual component and every supplied single-root component have different
Definition-5.11 class carriers.  This file records their dependent `Option`
family, its explicit residual/family representation bridge, and the exact
non-root count and class-average summands.  The terminal theorem combines the
real label-allocation count with explicit absolute-summability hypotheses and
removes every fixed size grading in the algebraic pattern of (5.67)--(5.69).

An explicit predicate remains on the retained class.  It is where the paper's
previous-root containment and root-descent conditions belong.  This theorem
does not claim that an ambient molecule decomposition is equivalent to the
dependent class family; that still requires the marked quotient bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators Topology

noncomputable section

universe u

/-- Retained Definition-5.11 classes satisfying the literal eligibility
predicate required in the second class sum of (5.69). -/
abbrev Proposition516Equation569EligibleRetainedClass
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    (eligible : Definition511F parameters ell residualRootCount → Prop) :=
  {definition511Class : Definition511F parameters ell residualRootCount //
    eligible definition511Class}

/-- The dependent class carrier with one retained entry and one single-root
Definition-5.11 entry for every discarded root. -/
abbrev Proposition516Equation569ComponentClass
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u}
    (eligible : Definition511F parameters ell residualRootCount → Prop) :
    Option SingleRoot → Type _
  | none => Proposition516Equation569EligibleRetainedClass parameters ell
      residualRootCount eligible
  | some _ => Definition511T parameters ell

/-- Explicit representation bridge from the dependent component-class
implementation to the paper's retained-class/family-of-single-classes form. -/
def proposition516Equation569ComponentClassFamilyEquiv
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u}
    (eligible : Definition511F parameters ell residualRootCount → Prop) :
    (∀ part : Option SingleRoot,
        Proposition516Equation569ComponentClass (SingleRoot := SingleRoot)
          parameters ell residualRootCount eligible part) ≃
      Proposition516Equation569EligibleRetainedClass parameters ell
          residualRootCount eligible ×
        (SingleRoot → Definition511T parameters ell) :=
  Equiv.piOptionEquivProd

@[simp]
theorem proposition516Equation569ComponentClassFamilyEquiv_apply_retained
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u}
    (eligible : Definition511F parameters ell residualRootCount → Prop)
    (classes : ∀ part : Option SingleRoot,
      Proposition516Equation569ComponentClass (SingleRoot := SingleRoot)
        parameters ell residualRootCount eligible part) :
    (proposition516Equation569ComponentClassFamilyEquiv
      (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
        classes).1 = classes none :=
  rfl

@[simp]
theorem proposition516Equation569ComponentClassFamilyEquiv_apply_single
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u}
    (eligible : Definition511F parameters ell residualRootCount → Prop)
    (classes : ∀ part : Option SingleRoot,
      Proposition516Equation569ComponentClass (SingleRoot := SingleRoot)
        parameters ell residualRootCount eligible part)
    (root : SingleRoot) :
    (proposition516Equation569ComponentClassFamilyEquiv
      (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
        classes).2 root = classes (some root) :=
  rfl

/-- Literal non-root particle count on each residual/single class carrier. -/
def proposition516Equation569ComponentNonrootCount
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u}
    (eligible : Definition511F parameters ell residualRootCount → Prop) :
    ∀ part : Option SingleRoot,
      Proposition516Equation569ComponentClass (SingleRoot := SingleRoot)
        parameters ell residualRootCount eligible part → ℕ
  | none, retained =>
      definition537Definition511FParticleCount retained.1 - residualRootCount
  | some _, single =>
      definition537Definition511FParticleCount single - 1

/-- Descended physical class-average summand on each residual/single class
carrier. -/
def proposition516Equation569ComponentClassAverage
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u}
    (eligible : Definition511F parameters ell residualRootCount → Prop)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm : SingleRoot → LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) :
    ∀ part : Option SingleRoot,
      Proposition516Equation569ComponentClass (SingleRoot := SingleRoot)
        parameters ell residualRootCount eligible part → ℝ
  | none, retained =>
      definition511FRemark513Average parameters ell residualRootCount
        retainedRawTerm retainedInvariant retained.1
  | some root, single =>
      definition511FRemark513Average parameters ell 1
        (singleRawTerm root) (singleInvariant root) single

/-- Total-size fibers of actual residual/single Definition-5.11 class
choices. -/
abbrev Proposition516Equation569ActualClassFiber
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u} [Fintype SingleRoot]
    (eligible : Definition511F parameters ell residualRootCount → Prop) :=
  Σ total : ℕ,
    {classes : ∀ part : Option SingleRoot,
        Proposition516Equation569ComponentClass (SingleRoot := SingleRoot)
          parameters ell residualRootCount eligible part //
      (∑ part, proposition516Equation569ComponentNonrootCount
        (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
          part (classes part)) = total}

/-- The genuine allocation-weighted class-average summand at one exact total
non-root particle count. -/
def proposition516Equation569ActualClassFiberTerm
    {Label : Type*} [DecidableEq Label]
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u} [Fintype SingleRoot]
    (eligible : Definition511F parameters ell residualRootCount → Prop)
    (labelsAtTotal : ℕ → Finset Label)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm : SingleRoot → LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (entry : Proposition516Equation569ActualClassFiber
      (SingleRoot := SingleRoot) parameters ell residualRootCount eligible) : ℝ :=
  proposition516Equation568ActualFiberTerm labelsAtTotal
    (proposition516Equation569ComponentNonrootCount
      (SingleRoot := SingleRoot) parameters ell residualRootCount eligible)
    (proposition516Equation569ComponentClassAverage
      (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant)
    entry

/-- Conditional absolutely summable class-average template for
(5.67)--(5.69).  The allocation carrier is genuine, the supplied retained
eligibility subtype is unchanged, and the conclusion is the retained class
series times all single-root class series.  The theorem does not construct an
ambient-molecule decomposition or prove covariance and summability for the
paper's concrete summand. -/
theorem proposition516Equations567To569_actualClassAverageFactorization
    {Label : Type*} [DecidableEq Label]
    (parameters : Definition57Parameters) (ell residualRootCount : ℕ)
    {SingleRoot : Type u} [Fintype SingleRoot]
    (eligible : Definition511F parameters ell residualRootCount → Prop)
    (labelsAtTotal : ℕ → Finset Label)
    (hlabelCard : ∀ total, (labelsAtTotal total).card = total)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm : SingleRoot → LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (hretained : Summable (fun retained :
        Proposition516Equation569EligibleRetainedClass parameters ell
          residualRootCount eligible ↦
      ‖definition511FRemark513Average parameters ell residualRootCount
        retainedRawTerm retainedInvariant retained.1‖))
    (hsingle : ∀ root : SingleRoot,
      Summable (fun single : Definition511T parameters ell ↦
        ‖definition511FRemark513Average parameters ell 1
          (singleRawTerm root) (singleInvariant root) single‖)) :
    Summable (fun entry : Proposition516Equation569ActualClassFiber
        (SingleRoot := SingleRoot) parameters ell residualRootCount eligible ↦
      ‖proposition516Equation569ActualClassFiberTerm
        (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
          labelsAtTotal retainedRawTerm
          retainedInvariant singleRawTerm singleInvariant entry‖) ∧
      (∑' entry : Proposition516Equation569ActualClassFiber
          (SingleRoot := SingleRoot) parameters ell residualRootCount eligible,
        proposition516Equation569ActualClassFiberTerm
          (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
            labelsAtTotal retainedRawTerm
            retainedInvariant singleRawTerm singleInvariant entry) =
        (∑' retained :
            Proposition516Equation569EligibleRetainedClass parameters ell
              residualRootCount eligible,
          definition511FRemark513Average parameters ell residualRootCount
            retainedRawTerm retainedInvariant retained.1) *
          ∏ root : SingleRoot,
            ∑' single : Definition511T parameters ell,
              definition511FRemark513Average parameters ell 1
                (singleRawTerm root) (singleInvariant root) single := by
  let componentTerm :=
    proposition516Equation569ComponentClassAverage
      (SingleRoot := SingleRoot) parameters ell residualRootCount eligible
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
  have hcomponent : ∀ part, Summable (fun componentClass ↦
      ‖componentTerm part componentClass‖) := by
    intro part
    cases part with
    | none => exact hretained
    | some root => exact hsingle root
  obtain ⟨hsummable, hfactor⟩ :=
    proposition516Equations567To568_actualInfiniteFactorization
      labelsAtTotal
      (proposition516Equation569ComponentNonrootCount
        (SingleRoot := SingleRoot) parameters ell residualRootCount eligible)
      componentTerm hlabelCard hcomponent
  refine ⟨hsummable, ?_⟩
  change
    (∑' entry,
      proposition516Equation568ActualFiberTerm labelsAtTotal
        (proposition516Equation569ComponentNonrootCount
          (SingleRoot := SingleRoot) parameters ell residualRootCount eligible)
        componentTerm entry) = _
  calc
    _ = ∏ part, ∑' componentClass, componentTerm part componentClass :=
      hfactor
    _ = _ := by
      rw [Fintype.prod_option]
      rfl

end

end Boltzmann.HardSphere
