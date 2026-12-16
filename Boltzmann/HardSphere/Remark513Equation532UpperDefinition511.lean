module

public import Boltzmann.HardSphere.Remark513Definition511InvariantLift
public import Boltzmann.HardSphere.Remark513Equation532Definition511
public import Boltzmann.HardSphere.Remark513Equation532UpperCovariance

/-!
# The upper equation-(5.32) term on Definition-5.11 error classes

The second expression in equation (5.32) is the unsigned associated transport
`|(S o 1)_M|` applied to the pointwise absolute value of the preceding-layer
density.  The paper observes that this upper term is already invariant under
Definition-3.3 equivalence.  It therefore descends directly to
`Definition511FError`; no normalization branch, zero extension, physical
`j |-> j - 1` chart, or non-root-label orbit average is needed.

A concrete realization family remains explicit.  For every exact error
representative it supplies the molecule-prescribed dynamics, reduction
certificate, and flow-fiber summability used by the unsigned operator.  Its
naturality fields require stored-chart compatibility and unsigned-operator
conjugacy under every Definition-3.3 isomorphism.  Integrability of the final
non-root integral and finite-coordinate covariance of the density are also
explicit.

The final section defines the error-class upper `tsum` only on an explicit
summability domain.  It does not assert the Proposition-5.12 error inequality:
that statement additionally needs the recurrence error decomposition and
classwise signed-to-upper domination.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Families of concrete upper realizations -/

/-- One concrete unsigned associated-transport realization for every exact
Definition-5.7 error representative. -/
abbrev Definition57ExactFErrorEquation532UpperRealizationFamily
    (d ell : ℕ) (parameters : Definition57Parameters) (s : ℕ)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :=
  (M : Definition57ExactFError parameters ell s) →
    Definition57AssociatedTransportRealization d ell
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
      epsilon tau

/-- Final non-root integrability for the upper term on every exact error
representative. -/
def Definition57ExactFErrorEquation532UpperIntegrableFamily
    (d ell : ℕ) (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ M : Definition57ExactFError parameters ell s,
    Definition57Equation532UpperIntegrable (realizations M) density

/-- Naturality of the complete realization family under the Definition-3.3
relation.  Both clauses remain explicit structural inputs. -/
structure Definition57ExactFErrorEquation532UpperNaturalityFamily
    (d ell : ℕ) (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau) : Prop where
  chartCompatible :
    ∀ (source target : Definition57ExactFError parameters ell s)
      (iso : LabeledMoleculeIso source.1 target.1),
      iso.dataIso.NormalizedLineLabelingCompatible
        (realizations source).flow.dynamics.labels
        (realizations target).flow.dynamics.labels
  operatorCovariant :
    ∀ (source target : Definition57ExactFError parameters ell s)
      (iso : LabeledMoleculeIso source.1 target.1),
      Definition57Equation532UpperOperatorCovariant
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s source)
        (definition57ExactFErrorToOneLayerMolecule
          parameters ell s target)
        iso.dataIso (realizations source) (realizations target)

/-! ## The literal representative term -/

/-- The literal upper equation-(5.32) term on one exact error
representative, evaluated on `PaperConfiguration d s`. -/
noncomputable def definition57ExactFErrorEquation532UpperRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density) :
    Definition57ExactFError parameters ell s →
      PaperConfiguration d s → ℝ :=
  fun M z ↦
    definition57Equation532PaperUpperTerm (realizations M) density
      (integrableFamily M) s
      (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
        parameters ell s M) z

/-- The representative upper term is invariant under the complete
Definition-3.3 relation once the realization family is natural. -/
theorem definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density) :
    Definition57ExactFErrorPointwiseLabeledInvariant
      (definition57ExactFErrorEquation532UpperRawTerm
        parameters s realizations density integrableFamily) := by
  intro z source target iso
  let sourceOne := definition57ExactFErrorToOneLayerMolecule
    parameters ell s source
  let targetOne := definition57ExactFErrorToOneLayerMolecule
    parameters ell s target
  have covariance := definition57Equation532PaperUpperTerm_labeledIso
    sourceOne targetOne iso (realizations source) (realizations target)
    (naturality.operatorCovariant source target iso)
    (naturality.chartCompatible source target iso)
    density densityInvariant (integrableFamily source) s
    (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s source)
    (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s target) z
  simpa only [definition57ExactFErrorEquation532UpperRawTerm,
    sourceOne, targetOne] using covariance.symm

/-! ## Direct Definition-5.11 descent -/

/-- The paper upper equation-(5.32) term as a function on exact error
Definition-5.11 classes.  This is a direct quotient lift, not an orbit
average. -/
noncomputable def definition511FErrorEquation532UpperTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density) :
    Definition511FError parameters ell s → PaperConfiguration d s → ℝ :=
  definition511FErrorSubtypePointwiseInvariantLift parameters ell s
    (definition57ExactFErrorEquation532UpperRawTerm
      parameters s realizations density integrableFamily)
    (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
      parameters s realizations naturality density densityInvariant
        integrableFamily)

/-- Every exact representative computes the descended upper class value
without a factorial average. -/
@[simp]
theorem definition511FErrorEquation532UpperTerm_class
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (M : Definition57ExactFError parameters ell s)
    (z : PaperConfiguration d s) :
    definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily
        (definition511FErrorClass parameters ell s M) z =
      definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily M z :=
  rfl

/-- The representative upper term is nonnegative when `epsilon` is positive.
-/
theorem definition57ExactFErrorEquation532UpperRawTerm_nonneg
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (M : Definition57ExactFError parameters ell s)
    (z : PaperConfiguration d s) :
    0 ≤ definition57ExactFErrorEquation532UpperRawTerm parameters s
      realizations density integrableFamily M z := by
  unfold definition57ExactFErrorEquation532UpperRawTerm
  unfold definition57Equation532PaperUpperTerm
  exact definition57Equation532UpperTerm_nonneg (realizations M) density
    (integrableFamily M) hepsilon
    (remark513PaperConfigurationToMoleculeRoot M.1 s
      (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
        parameters ell s M) z)

/-- Nonnegativity descends to every Definition-5.11 error class. -/
theorem definition511FErrorEquation532UpperTerm_nonneg
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (moleculeClass : Definition511FError parameters ell s)
    (z : PaperConfiguration d s) :
    0 ≤ definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily moleculeClass z := by
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  change 0 ≤ definition57ExactFErrorEquation532UpperRawTerm parameters s
    realizations density integrableFamily M z
  exact definition57ExactFErrorEquation532UpperRawTerm_nonneg parameters s
    realizations density integrableFamily hepsilon M z

/-- If the upper term is inserted into the generic Remark-5.13 construction,
its normalized orbit average collapses exactly to the direct quotient lift.
This records the paper's observation that the upper term is already invariant
under equivalence. -/
theorem
    definition511FErrorEquation532UpperRemark513Average_eq_directTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density) :
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        (definition57ExactFErrorEquation532UpperRawTerm
          parameters s realizations density integrableFamily)
        (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
          parameters s realizations naturality density densityInvariant
            integrableFamily).physicalInvariant =
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily := by
  exact
    definition511FErrorRemark513SubtypePointwiseAverage_eq_invariantLift
      parameters ell s
      (definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily)
      (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
        parameters s realizations naturality density densityInvariant
          integrableFamily)

/-! ## The upper error-class sum in equation (5.33) -/

/-- Pointwise summability domain for the paper's outer upper error-class sum.
-/
def Definition511FErrorEquation532UpperSummable
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s) : Prop :=
  Summable (fun moleculeClass : Definition511FError parameters ell s ↦
    definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily moleculeClass z)

/-- The right-hand side of the Proposition-5.12 error estimate, on its
explicit pointwise summability domain. -/
noncomputable def definition511FErrorEquation532UpperSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (_summable : Definition511FErrorEquation532UpperSummable parameters s
      realizations naturality density densityInvariant integrableFamily z) :
    ℝ :=
  ∑' moleculeClass : Definition511FError parameters ell s,
    definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily moleculeClass z

/-- The complete upper error-class sum is nonnegative on `0 < epsilon`. -/
theorem definition511FErrorEquation532UpperSum_nonneg
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (z : PaperConfiguration d s)
    (summable : Definition511FErrorEquation532UpperSummable parameters s
      realizations naturality density densityInvariant integrableFamily z) :
    0 ≤ definition511FErrorEquation532UpperSum parameters s realizations
      naturality density densityInvariant integrableFamily z summable := by
  unfold definition511FErrorEquation532UpperSum
  apply tsum_nonneg
  intro moleculeClass
  exact definition511FErrorEquation532UpperTerm_nonneg parameters s
    realizations naturality density densityInvariant integrableFamily
      hepsilon moleculeClass z

/-- A finite Definition-5.11 error quotient automatically supplies the outer
summability domain.  No finiteness instance is constructed here. -/
theorem Definition511FErrorEquation532UpperSummable.of_finite
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    [Finite (Definition511FError parameters ell s)] :
    Definition511FErrorEquation532UpperSummable parameters s realizations
      naturality density densityInvariant integrableFamily z :=
  Summable.of_finite

end

end Boltzmann.HardSphere
