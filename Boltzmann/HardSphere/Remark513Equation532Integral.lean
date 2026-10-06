module

public import Boltzmann.HardSphere.Remark513Equation532Normalization
public import Boltzmann.Molecule.AssociatedIntegral

/-!
# Equation (5.32) on exact root and non-root carriers

This file records the two expressions in equation (5.32).  The input is a
real-valued, particle-number-indexed density family evaluated at the exact
left endpoint `(ell - 1) * tau` supplied by `definition53LayerStart`.  The
signed expression uses the carrier-exact Penrose operator, while the upper
expression uses the concrete unsigned associated-transport realization.

Both integrals range over `MoleculeNonrootConfiguration`; their remaining
arguments are exactly `MoleculeRootConfiguration`.  The signed term uses a
supplied `NormalizedLineLabeling`, while the unsigned term uses the exact
labeling stored by its concrete flow realization.  These labelings assemble
the two literal line carriers into the finite configuration carrier of the
operators and are intentionally independent of physical natural-number
labels.

For the signed term, the density is interpreted in the finite coordinate
system selected by the supplied labeling.  No independence from that choice
is claimed: changing the line-to-`Fin` equivalence for a general real density
would require an explicit permutation-covariance or symmetry hypothesis.  The
unsigned term has no such free choice because it uses the labeling stored by
the concrete realization.

The result is deliberately a function on the exact root-line carrier, not on
a separate `PaperConfiguration d s` wrapper.  Identifying root lines with the
printed labels `[1, s]` is a distinct boundary operation and is not built into
the non-root integral.

As in the existing associated-integral API, the algebraic definitions do not
repackage the paper-wide assumptions `2 <= d` and `0 < epsilon` in every
signature.  Their physical use remains on that global domain; outside it,
`associatedIntegralEpsilonFactor` is only Lean's total algebraic extension.

Integrability is a premise of each expression, even though Lean's integral
operator itself is total.  Thus neither definition can be instantiated as a
paper-facing equation-(5.32) integral without proving convergence.  The
signed expression is proved invariant under the canonical Remark-5.13
normalization, conditional on carrier-exact equation (5.15), the printed root
label interval, and positivity of physical labels.  No arbitrary
physical-isomorphism covariance, Definition-5.11 quotient descent, equation
(5.34), or construction of the Penrose family is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped NNReal

noncomputable section

/-! ## The exact equation-(5.32) input -/

/-- A real-valued density family indexed by particle number and time.

This is the carrier-exact real interface needed by the signed Penrose
integral.  In equation (5.32), its `n`th member represents `f_e_n`; no
positivity, symmetry, or evolution equation is silently imposed here.  In
particular, a value used by the signed term is understood in the coordinate
system selected by that term's explicit normalized line labeling. -/
abbrev Definition57RealDensityEvolution (d : ℕ) :=
  (particleNumber : ℕ) → ℝ≥0 →
    Definition57Function (Boltzmann.Configuration d particleNumber)

/-- The literal input `f_e_|M|_p ((ell - 1) * tau, -)` in equation (5.32).
The particle count is the complete particle-line count of `M`. -/
abbrev definition57Equation532Input
    {d ell : ℕ} (density : Definition57RealDensityEvolution d)
    (M : Definition57OneLayerMolecule ell) (tau : PositiveLayerWidth) :
    Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  density M.molecule.data.incidence.lineCount
    (definition53LayerStart ell tau.1)

@[simp]
theorem definition57Equation532Input_apply
    {d ell : ℕ} (density : Definition57RealDensityEvolution d)
    (M : Definition57OneLayerMolecule ell) (tau : PositiveLayerWidth)
    (z : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    definition57Equation532Input density M tau z =
      density M.molecule.data.incidence.lineCount
        (definition53LayerStart ell tau.1) z :=
  rfl

/-! ## Explicit convergence domains -/

/-- Integrability of the signed equation-(5.32) integrand for every fixed
root configuration.  This is the exact analytic domain required by the
signed definition below. -/
def Definition57Equation532SignedIntegrable
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence) : Prop :=
  ∀ root : MoleculeRootConfiguration d M.molecule.data,
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose M (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot)))

/-- Integrability of the unsigned equation-(5.32) upper integrand for every
fixed root configuration.  Pointwise absolute value is applied to the input
before the concrete unsigned operator, exactly as printed. -/
def Definition57Equation532UpperIntegrable
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ root : MoleculeRootConfiguration d M.molecule.data,
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        base.unsignedOperator
          (fun zPrime ↦
            |definition57Equation532Input density M tau zPrime|)
          (assembleMoleculeConfiguration base.flow.dynamics.labels
            (root, nonroot)))

/-! ## The two expressions in equation (5.32) -/

/-- The signed Penrose main term `f_e_M` in equation (5.32).

The proof argument restricts the definition to the integrable source domain;
the prefactor is the existing literal integer power
`epsilon ^ (-(d - 1) * |M|_(p\r))`.  This is a coordinate realization
parameterized by `labels`, not a label-choice-independence theorem. -/
noncomputable def definition57Equation532SignedTerm
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (_integrable : Definition57Equation532SignedIntegrable
      penrose M tau density labels)
    (root : MoleculeRootConfiguration d M.molecule.data) : ℝ :=
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      penrose M
        (density M.molecule.data.incidence.lineCount
          (definition53LayerStart ell tau.1))
        (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume

/-- The unsigned upper term `f_e_M,upp` in equation (5.32).

The operator is the concrete `unsignedOperator` of the supplied associated
transport realization, and its input is pointwise absolute value of the same
particle-number density used in the signed term. -/
noncomputable def definition57Equation532UpperTerm
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (_integrable : Definition57Equation532UpperIntegrable
      base density)
    (root : MoleculeRootConfiguration d M.molecule.data) : ℝ :=
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      base.unsignedOperator
        (fun zPrime ↦
          |density M.molecule.data.incidence.lineCount
            (definition53LayerStart ell tau.1) zPrime|)
        (assembleMoleculeConfiguration base.flow.dynamics.labels
          (root, nonroot)) ∂volume

/-- Definitional expansion of the signed expression, exposing its exact
time, input carrier, non-root measure, and root/non-root assembly. -/
theorem definition57Equation532SignedTerm_eq
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable
      penrose M tau density labels)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    definition57Equation532SignedTerm penrose M epsilon tau density labels
        integrable root =
      associatedIntegralEpsilonFactor d M.molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          penrose M
            (density M.molecule.data.incidence.lineCount
              (definition53LayerStart ell tau.1))
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume :=
  rfl

/-- Definitional expansion of the unsigned upper expression, with the
pointwise absolute input visibly inside the concrete unsigned operator. -/
theorem definition57Equation532UpperTerm_eq
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization
      d ell M epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532UpperIntegrable
      base density)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    definition57Equation532UpperTerm base density integrable root =
      associatedIntegralEpsilonFactor d M.molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          base.unsignedOperator
            (fun zPrime ↦
              |density M.molecule.data.incidence.lineCount
                (definition53LayerStart ell tau.1) zPrime|)
            (assembleMoleculeConfiguration base.flow.dynamics.labels
              (root, nonroot)) ∂volume :=
  rfl

/-! ## Canonical Remark-5.13 normalization of the signed term -/

/-- The signed integrand is pointwise unchanged by the canonical
Remark-5.13 normalization.  The same exact line labeling is used on both
sides because the normalization changes only physical natural-number labels,
not `MoleculeData`. -/
theorem definition57Equation532SignedIntegrand_remark513Normalized
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (root : MoleculeRootConfiguration d M.molecule.data)
    (nonroot : MoleculeNonrootConfiguration d M.molecule.data) :
    penrose (remark513NormalizedOneLayerMolecule M s rootLabels)
        (definition57Equation532Input density
          (remark513NormalizedOneLayerMolecule M s rootLabels) tau)
        (assembleMoleculeConfiguration labels (root, nonroot)) =
      penrose M (definition57Equation532Input density M tau)
        (assembleMoleculeConfiguration labels (root, nonroot)) := by
  change
    penrose (remark513NormalizedOneLayerMolecule M s rootLabels)
        (definition57Equation532Input density M tau)
        (assembleMoleculeConfiguration labels (root, nonroot)) =
      penrose M (definition57Equation532Input density M tau)
        (assembleMoleculeConfiguration labels (root, nonroot))
  exact definition57Equation515CarrierExact_remark513Normalized_apply
    equation515 M s rootLabels positive
      (definition57Equation532Input density M tau)
      (assembleMoleculeConfiguration labels (root, nonroot))

/-- Integrability of the signed normalized-representative integrand follows
from integrability for the source representative; no second convergence
hypothesis is required. -/
theorem definition57Equation532SignedIntegrable_remark513Normalized
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable
      penrose M tau density labels) :
    Definition57Equation532SignedIntegrable penrose
      (remark513NormalizedOneLayerMolecule M s rootLabels)
      tau density labels := by
  unfold Definition57Equation532SignedIntegrable
  change ∀ root : MoleculeRootConfiguration d M.molecule.data,
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose (remark513NormalizedOneLayerMolecule M s rootLabels)
          (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot)))
  intro root
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose (remark513NormalizedOneLayerMolecule M s rootLabels)
          (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose M (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot))) := by
    funext nonroot
    exact definition57Equation532SignedIntegrand_remark513Normalized
      equation515 M s rootLabels positive tau density labels root nonroot
  rw [integrandEquality]
  exact integrable root

/-- The complete signed equation-(5.32) expression is invariant under the
canonical Remark-5.13 normalization.  Integrability on the normalized side
is the transferred theorem above, not an independent assumption. -/
theorem definition57Equation532SignedTerm_remark513Normalized
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable
      penrose M tau density labels)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    definition57Equation532SignedTerm penrose
        (remark513NormalizedOneLayerMolecule M s rootLabels)
        epsilon tau density labels
        (definition57Equation532SignedIntegrable_remark513Normalized
          equation515 M s rootLabels positive tau density labels integrable)
        root =
      definition57Equation532SignedTerm penrose M epsilon tau density labels
        integrable root := by
  unfold definition57Equation532SignedTerm
  change
    associatedIntegralEpsilonFactor d M.molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          penrose (remark513NormalizedOneLayerMolecule M s rootLabels)
            (definition57Equation532Input density M tau)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume =
      associatedIntegralEpsilonFactor d M.molecule.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          penrose M (definition57Equation532Input density M tau)
            (assembleMoleculeConfiguration labels (root, nonroot)) ∂volume
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose (remark513NormalizedOneLayerMolecule M s rootLabels)
          (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d M.molecule.data ↦
        penrose M (definition57Equation532Input density M tau)
          (assembleMoleculeConfiguration labels (root, nonroot))) := by
    funext nonroot
    exact definition57Equation532SignedIntegrand_remark513Normalized
      equation515 M s rootLabels positive tau density labels root nonroot
  rw [integrandEquality]

end

end Boltzmann.HardSphere
