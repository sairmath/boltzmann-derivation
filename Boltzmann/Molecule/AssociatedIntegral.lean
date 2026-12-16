module

public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# Associated integrals from Definition 3.23

This file formalizes equations (3.11)-(3.13).  Root configurations are indexed
by the molecule's root particle lines and the integration variables are indexed
by its non-root particle lines.  An explicit equivalence assembles these two
blocks into the normalized `Fin |M|_p` configuration used by the prescribed
flow, so no root-first numbering convention is imposed.

The input `Q` retains every factor printed in (3.13): the equation-(3.9)
initial-link factor, the product over all particle lines, the start-layer time
`(ell1[p] - 1) * tau`, and the free spatial shift
`x'_p + (ell1[p] - ellLo) * tau * v'_p`.  Since the two branches printed in
(3.9) overlap at equality, an `AdmissibleInitialLinkFactor` supplies a
measurable value together with a proof that it satisfies the exact relational
semantics of that equation.  No boundary value is selected here.

The prefactor is the literal integer power
`epsilon ^ (-(d - 1) * |M|_(p\r))`.  The signed integral uses `(S o 1)_M Q`,
whereas the unsigned integral uses `|(S o 1)_M| |Q|`.  Summability of both
flow-fiber series and Bochner integrability of both non-root integrands are
explicit hypotheses, preventing the fallback values of `tsum` and `integral`
outside their source domains.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open MeasureTheory
open scoped BigOperators NNReal

noncomputable section

/-! ## Exact root/non-root coordinate split -/

/-- Configurations of precisely the root particle lines `r(M)`. -/
abbrev MoleculeRootConfiguration (d : ℕ) (data : MoleculeData) :=
  RootLine data.layers → Boltzmann.PhasePoint d

/-- Configurations of precisely the non-root particle lines `(p\r)(M)`. -/
abbrev MoleculeNonrootConfiguration (d : ℕ) (data : MoleculeData) :=
  NonrootLine data.layers → Boltzmann.PhasePoint d

/-- Split a full normalized configuration into its root and non-root particle
line coordinates.  The normalized labeling is used only as an equivalence of
coordinate identities. -/
def splitMoleculeConfiguration {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data :=
  (
    fun root ↦ z (labels root.1),
    fun nonroot ↦ z (labels nonroot.1)
  )

/-- Assemble fixed root variables and integrated non-root variables into the
full normalized configuration. -/
noncomputable def assembleMoleculeConfiguration
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (parts : MoleculeRootConfiguration d data ×
      MoleculeNonrootConfiguration d data) :
    Boltzmann.Configuration d data.incidence.lineCount := by
  classical
  intro label
  let line := labels.symm label
  exact if hroot : data.layers.IsRootLine line then
    parts.1 ⟨line, hroot⟩
  else
    parts.2 ⟨line, hroot⟩

/-- The root/non-root split is an actual coordinate equivalence, not an
identification based on cardinalities. -/
noncomputable def moleculeConfigurationSplitEquiv
    (d : ℕ) (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence) :
    Boltzmann.Configuration d data.incidence.lineCount ≃
      MoleculeRootConfiguration d data ×
        MoleculeNonrootConfiguration d data where
  toFun := splitMoleculeConfiguration labels
  invFun := assembleMoleculeConfiguration labels
  left_inv := by
    classical
    intro z
    funext label
    let line := labels.symm label
    have hlabel : labels line = label := labels.apply_symm_apply label
    by_cases hroot : data.layers.IsRootLine line
    · simp [assembleMoleculeConfiguration, splitMoleculeConfiguration,
        line, hroot, hlabel]
    · simp [assembleMoleculeConfiguration, splitMoleculeConfiguration,
        line, hroot, hlabel]
  right_inv := by
    classical
    rintro ⟨root, nonroot⟩
    apply Prod.ext
    · funext line
      simp [splitMoleculeConfiguration, assembleMoleculeConfiguration,
        line.2]
    · funext line
      simp [splitMoleculeConfiguration, assembleMoleculeConfiguration,
        line.2]

@[simp]
theorem split_assemble_moleculeConfiguration
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (parts : MoleculeRootConfiguration d data ×
      MoleculeNonrootConfiguration d data) :
    splitMoleculeConfiguration labels
        (assembleMoleculeConfiguration labels parts) = parts :=
  (moleculeConfigurationSplitEquiv d data labels).right_inv parts

@[simp]
theorem assemble_split_moleculeConfiguration
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    assembleMoleculeConfiguration labels
        (splitMoleculeConfiguration labels z) = z :=
  (moleculeConfigurationSplitEquiv d data labels).left_inv z

@[simp]
theorem splitMoleculeConfiguration_root_apply
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (root : RootLine data.layers) :
    (splitMoleculeConfiguration labels z).1 root = z (labels root.1) :=
  rfl

@[simp]
theorem splitMoleculeConfiguration_nonroot_apply
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (nonroot : NonrootLine data.layers) :
    (splitMoleculeConfiguration labels z).2 nonroot = z (labels nonroot.1) :=
  rfl

@[simp]
theorem assembleMoleculeConfiguration_root_apply
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (rootConfiguration : MoleculeRootConfiguration d data)
    (nonrootConfiguration : MoleculeNonrootConfiguration d data)
    (root : RootLine data.layers) :
    assembleMoleculeConfiguration labels (rootConfiguration, nonrootConfiguration)
        (labels root.1) = rootConfiguration root := by
  classical
  simp [assembleMoleculeConfiguration, root.2]

@[simp]
theorem assembleMoleculeConfiguration_nonroot_apply
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (rootConfiguration : MoleculeRootConfiguration d data)
    (nonrootConfiguration : MoleculeNonrootConfiguration d data)
    (nonroot : NonrootLine data.layers) :
    assembleMoleculeConfiguration labels (rootConfiguration, nonrootConfiguration)
        (labels nonroot.1) = nonrootConfiguration nonroot := by
  classical
  simp [assembleMoleculeConfiguration, nonroot.2]

/-- The non-root integration carrier contains exactly `|M|_(p\r)` phase
variables. -/
@[simp]
theorem fintypeCard_moleculeNonrootConfigurationIndex (data : MoleculeData) :
    Fintype.card (NonrootLine data.layers) = data.layers.nonrootLineNumber :=
  fintypeCard_nonrootLine data.layers

/-- The measure `dz_(p\r)(M)` is exactly the finite product of one-particle
Lebesgue phase measures. -/
theorem moleculeNonrootConfiguration_volume_eq_pi (d : ℕ)
    (data : MoleculeData) :
    (volume : Measure (MoleculeNonrootConfiguration d data)) =
      Measure.pi (fun _ : NonrootLine data.layers ↦
        (volume : Measure (Boltzmann.PhasePoint d))) :=
  MeasureTheory.volume_pi

/-- Raw Euclidean coordinates for the integrated non-root phase variables. -/
abbrev MoleculeNonrootCoordinates (d : ℕ) (data : MoleculeData) :=
  NonrootLine data.layers → Boltzmann.PhaseCoordinates d

/-- Coordinate map from the non-root phase variables to their literal
Euclidean position/velocity coordinates. -/
def moleculeNonrootCoordinates (d : ℕ) (data : MoleculeData) :
    MoleculeNonrootConfiguration d data →
      MoleculeNonrootCoordinates d data :=
  fun z line ↦ Boltzmann.phaseCoordinates d (z line)

/-- The coordinate realization of
`R^(2*d*|M|_(p\r))` introduces no measure-normalization factor. -/
theorem measurePreserving_moleculeNonrootCoordinates (d : ℕ)
    (data : MoleculeData) :
    MeasurePreserving (moleculeNonrootCoordinates d data) := by
  change MeasurePreserving
    (fun (z : MoleculeNonrootConfiguration d data) line ↦
      Boltzmann.phaseCoordinates d (z line))
  exact MeasureTheory.volume_preserving_pi
    (fun _ : NonrootLine data.layers ↦
      Boltzmann.measurePreserving_phaseCoordinates d)

/-! ## The exact epsilon prefactor -/

/-- The integer exponent `-(d - 1) * |M|_(p\r)` in (3.11)-(3.12). -/
def associatedIntegralEpsilonExponent (d : ℕ) (data : MoleculeData) : ℤ :=
  -(((d - 1) * data.layers.nonrootLineNumber : ℕ) : ℤ)

/-- The literal prefactor `epsilon ^ (-(d - 1) * |M|_(p\r))`.
The exponent is integral, so this uses integer power rather than `Real.rpow`. -/
def associatedIntegralEpsilonFactor (d : ℕ) (data : MoleculeData)
    (epsilon : ℝ) : ℝ :=
  epsilon ^ associatedIntegralEpsilonExponent d data

theorem associatedIntegralEpsilonFactor_pos
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    0 < associatedIntegralEpsilonFactor d data epsilon :=
  zpow_pos hepsilon _

/-! ## The input Q in equation (3.13) -/

/-- A time-indexed one-particle approximation `f^A`.  Only phase-variable
measurability at each fixed time is required by the integrals in Definition
3.23. -/
structure ApproximateOneParticleDensity (d : ℕ) where
  toFun : ℝ≥0 → Boltzmann.PhasePoint d → ℝ
  measurable_phase : ∀ t, Measurable (toFun t)

namespace ApproximateOneParticleDensity

instance (d : ℕ) : CoeFun (ApproximateOneParticleDensity d)
    (fun _ ↦ ℝ≥0 → Boltzmann.PhasePoint d → ℝ) :=
  ⟨toFun⟩

end ApproximateOneParticleDensity

/-- A measurable total value of the initial-link product, certified pointwise
against the exact relation printed in equation (3.9).  At equality this is
the explicit witness required to choose one of the two admitted values. -/
structure AdmissibleInitialLinkFactor
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (epsilon : ℝ) where
  value : Boltzmann.Configuration d data.incidence.lineCount → ℝ
  satisfies : ∀ z,
    InitialLinkFactorRelation wellFormed labels epsilon z (value z)
  measurable_value : Measurable value

namespace AdmissibleInitialLinkFactor

/-- Build an admissible witness from explicit per-link boundary conventions.
The convention is visible in the input, and the resulting finite product is
measurable by the equation-(3.9) measurability theorem. -/
def ofBoundary
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (epsilon : ℝ)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention) :
    AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon where
  value := initialLinkFactor (d := d) wellFormed labels boundary epsilon
  satisfies := initialLinkFactor_satisfies_printed_relation
    wellFormed labels boundary epsilon
  measurable_value := measurable_initialLinkFactor
    wellFormed labels boundary epsilon

end AdmissibleInitialLinkFactor

/-- The time `(ell1[p] - 1) * tau` at which the factor `f^A` for line `p` is
evaluated in equation (3.13). -/
def associatedInputStartTime {data : MoleculeData}
    (_lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (line : data.incidence.Line) : ℝ≥0 :=
  (((data.layers.startLayer line).1 - 1 : ℕ) : ℝ≥0) * tau.1

/-- Every start layer is at least one on the source domain, so the subtraction
in `(ell1[p] - 1) * tau` is ordinary subtraction rather than saturation at a
layer-zero input. -/
theorem one_le_associatedInput_startLayer {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (line : data.incidence.Line) :
    1 ≤ (data.layers.startLayer line).1 :=
  Nat.le_trans lowestLayerPositive (AtomLayer.lower_le _)

/-- The source-domain proof turns the printed predecessor into exact natural
subtraction: adding the removed layer restores `ell1[p]`. -/
theorem associatedInput_startLayer_sub_one_add_one
    {data : MoleculeData}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (line : data.incidence.Line) :
    (data.layers.startLayer line).1 - 1 + 1 =
      (data.layers.startLayer line).1 :=
  Nat.sub_add_cancel (one_le_associatedInput_startLayer
    lowestLayerPositive line)

/-- The free-flight duration `(ell1[p] - ellLo) * tau` in the spatial shift
of equation (3.13). -/
def associatedInputSpatialShiftDuration {data : MoleculeData}
    (tau : PositiveLayerWidth) (line : data.incidence.Line) : ℝ≥0 :=
  (((data.layers.startLayer line).1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) *
    tau.1

/-- The shift-layer difference is also exact: every line's start layer lies
at or above the molecule's lowest physical layer. -/
theorem associatedInput_startLayer_sub_ellLo_add_ellLo
    {data : MoleculeData} (line : data.incidence.Line) :
    (data.layers.startLayer line).1 - data.layers.bounds.ellLo +
        data.layers.bounds.ellLo = (data.layers.startLayer line).1 :=
  Nat.sub_add_cancel (AtomLayer.lower_le _)

/-- The phase point
`(x'_p + (ell1[p] - ellLo) * tau * v'_p, v'_p)` in equation (3.13). -/
def associatedInputShiftedPhase
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (zPrime : Boltzmann.Configuration d data.incidence.lineCount)
    (line : data.incidence.Line) : Boltzmann.PhasePoint d :=
  (
    Boltzmann.position (zPrime (labels line)) +
      (associatedInputSpatialShiftDuration tau line : ℝ) •
        Boltzmann.velocity (zPrime (labels line)),
    Boltzmann.velocity (zPrime (labels line))
  )

/-- Equation (3.13), parameterized by an admissible value of the relational
initial-link factor.  The finite product is over every particle-line identity
in `p(M)`. -/
def associatedInputQ
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zPrime : Boltzmann.Configuration d data.incidence.lineCount) : ℝ :=
  initialLinks.value zPrime *
    ∏ line : data.incidence.Line,
      fA (associatedInputStartTime lowestLayerPositive tau line)
        (associatedInputShiftedPhase labels tau zPrime line)

/-- The unsigned input `|Q|` in equation (3.12). -/
def absoluteAssociatedInputQ
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zPrime : Boltzmann.Configuration d data.incidence.lineCount) : ℝ :=
  |associatedInputQ lowestLayerPositive labels tau fA initialLinks zPrime|

theorem associatedInputQ_eq_initialLink_mul_product
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (zPrime : Boltzmann.Configuration d data.incidence.lineCount) :
    associatedInputQ lowestLayerPositive labels tau fA initialLinks zPrime =
      initialLinks.value zPrime *
        ∏ line : data.incidence.Line,
          fA (associatedInputStartTime lowestLayerPositive tau line)
            (associatedInputShiftedPhase labels tau zPrime line) :=
  rfl

/-- The phase-space shift used in every `f^A` factor is measurable. -/
theorem measurable_associatedInputShiftedPhase
    {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (line : data.incidence.Line) :
    Measurable (fun zPrime : Boltzmann.Configuration d data.incidence.lineCount ↦
      associatedInputShiftedPhase labels tau zPrime line) := by
  unfold associatedInputShiftedPhase Boltzmann.position Boltzmann.velocity
  fun_prop

/-- Equation (3.13)'s input is measurable under exactly the displayed
measurability hypotheses. -/
theorem measurable_associatedInputQ
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable
      (associatedInputQ lowestLayerPositive labels tau fA initialLinks) := by
  apply initialLinks.measurable_value.mul
  apply Finset.measurable_prod
  intro line _
  exact (fA.measurable_phase _).comp
    (measurable_associatedInputShiftedPhase labels tau line)

/-- The absolute input in (3.12) is measurable as well. -/
theorem measurable_absoluteAssociatedInputQ
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable
      (absoluteAssociatedInputQ lowestLayerPositive labels tau fA initialLinks) :=
  (measurable_associatedInputQ lowestLayerPositive labels tau fA initialLinks).abs

/-! ## Equations (3.11) and (3.12) -/

/-- All analytic hypotheses needed to interpret the two source integrals
without fallback values.

The first two fields give convergence of every flow-fiber series in (3.4)
after inserting `Q` and `|Q|`.  The last two fields give Bochner
integrability in the final non-root variables for every fixed final root
configuration.  `Integrable` includes strong measurability and finite
integral norm. -/
structure AssociatedIntegralConvergence
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (tau : PositiveLayerWidth)
    (q : Boltzmann.Configuration d data.incidence.lineCount → ℝ) : Prop where
  signedSummable : AssociatedTransportSummable flow reducesToM tau q
  unsignedSummable : AssociatedTransportSummable flow reducesToM tau
    (fun zPrime ↦ |q zPrime|)
  signedIntegrable : ∀ root : MoleculeRootConfiguration d data,
    Integrable (fun nonroot : MoleculeNonrootConfiguration d data ↦
      associatedTransportOperator flow reducesToM tau q signedSummable
        (assembleMoleculeConfiguration flow.dynamics.labels (root, nonroot)))
  unsignedIntegrable : ∀ root : MoleculeRootConfiguration d data,
    Integrable (fun nonroot : MoleculeNonrootConfiguration d data ↦
      absoluteAssociatedTransportOperator flow reducesToM tau
        (fun zPrime ↦ |q zPrime|) unsignedSummable
        (assembleMoleculeConfiguration flow.dynamics.labels (root, nonroot)))

/-- Equation (3.11) for an explicitly supplied input function.  The integral
is with respect to product Lebesgue volume on exactly the non-root phase
variables, and therefore leaves a function of the final root variables. -/
noncomputable def associatedIntegralOfInput
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (tau : PositiveLayerWidth)
    (q : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (convergence : AssociatedIntegralConvergence flow reducesToM tau q)
    (root : MoleculeRootConfiguration d data) : ℝ :=
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      associatedTransportOperator flow reducesToM tau q
        convergence.signedSummable
        (assembleMoleculeConfiguration flow.dynamics.labels (root, nonroot)) ∂volume

/-- Equation (3.12) for an explicitly supplied input function.  The unsigned
transport operator is applied to the pointwise absolute value `|Q|` before
integration. -/
noncomputable def absoluteAssociatedIntegralOfInput
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (tau : PositiveLayerWidth)
    (q : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (convergence : AssociatedIntegralConvergence flow reducesToM tau q)
    (root : MoleculeRootConfiguration d data) : ℝ :=
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      absoluteAssociatedTransportOperator flow reducesToM tau
        (fun zPrime ↦ |q zPrime|) convergence.unsignedSummable
        (assembleMoleculeConfiguration flow.dynamics.labels (root, nonroot)) ∂volume

/-- Pointwise formula (3.11), exposing the exact final-coordinate assembly
inside the non-root integral. -/
theorem associatedIntegralOfInput_eq
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (tau : PositiveLayerWidth)
    (q : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (convergence : AssociatedIntegralConvergence flow reducesToM tau q)
    (root : MoleculeRootConfiguration d data) :
    associatedIntegralOfInput flow reducesToM tau q convergence root =
      associatedIntegralEpsilonFactor d data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d data,
          associatedTransportOperator flow reducesToM tau q
            convergence.signedSummable
            (assembleMoleculeConfiguration flow.dynamics.labels
              (root, nonroot)) ∂volume :=
  rfl

/-- Pointwise formula (3.12), with `|Q|` inside the unsigned transport
operator exactly as printed. -/
theorem absoluteAssociatedIntegralOfInput_eq
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (tau : PositiveLayerWidth)
    (q : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (convergence : AssociatedIntegralConvergence flow reducesToM tau q)
    (root : MoleculeRootConfiguration d data) :
    absoluteAssociatedIntegralOfInput flow reducesToM tau q convergence root =
      associatedIntegralEpsilonFactor d data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d data,
          absoluteAssociatedTransportOperator flow reducesToM tau
            (fun zPrime ↦ |q zPrime|) convergence.unsignedSummable
            (assembleMoleculeConfiguration flow.dynamics.labels
              (root, nonroot)) ∂volume :=
  rfl

/-- The convergence package specialized to the literal input `Q` from
equation (3.13). -/
abbrev AssociatedMoleculeIntegralConvergence
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {wellFormed : data.WellFormed}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed
      flow.dynamics.labels epsilon) :=
  AssociatedIntegralConvergence flow reducesToM tau
    (associatedInputQ lowestLayerPositive flow.dynamics.labels tau fA initialLinks)

/-- Equation (3.11), with `Q` definitionally equal to the complete product in
equation (3.13). -/
noncomputable def associatedMoleculeIntegral
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {wellFormed : data.WellFormed}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed
      flow.dynamics.labels epsilon)
    (convergence : AssociatedMoleculeIntegralConvergence flow reducesToM
      lowestLayerPositive tau fA initialLinks) :
    MoleculeRootConfiguration d data → ℝ :=
  associatedIntegralOfInput flow reducesToM tau
    (associatedInputQ lowestLayerPositive flow.dynamics.labels tau fA initialLinks)
    convergence

/-- Equation (3.12), with the absolute value applied to the complete `Q` from
equation (3.13). -/
noncomputable def absoluteAssociatedMoleculeIntegral
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {wellFormed : data.WellFormed}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed
      flow.dynamics.labels epsilon)
    (convergence : AssociatedMoleculeIntegralConvergence flow reducesToM
      lowestLayerPositive tau fA initialLinks) :
    MoleculeRootConfiguration d data → ℝ :=
  absoluteAssociatedIntegralOfInput flow reducesToM tau
    (associatedInputQ lowestLayerPositive flow.dynamics.labels tau fA initialLinks)
    convergence

/-- Equation (3.11) with all factors, the signed operator, and the non-root
integration carrier exposed. -/
theorem associatedMoleculeIntegral_eq
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {wellFormed : data.WellFormed}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed
      flow.dynamics.labels epsilon)
    (convergence : AssociatedMoleculeIntegralConvergence flow reducesToM
      lowestLayerPositive tau fA initialLinks)
    (root : MoleculeRootConfiguration d data) :
    associatedMoleculeIntegral flow reducesToM lowestLayerPositive tau fA
        initialLinks convergence root =
      associatedIntegralEpsilonFactor d data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d data,
          associatedTransportOperator flow reducesToM tau
            (associatedInputQ lowestLayerPositive flow.dynamics.labels tau fA
              initialLinks)
            convergence.signedSummable
            (assembleMoleculeConfiguration flow.dynamics.labels
              (root, nonroot)) ∂volume :=
  rfl

/-- Equation (3.12) with the unsigned operator applied to the literal
pointwise `|Q|`. -/
theorem absoluteAssociatedMoleculeIntegral_eq
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {wellFormed : data.WellFormed}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed
      flow.dynamics.labels epsilon)
    (convergence : AssociatedMoleculeIntegralConvergence flow reducesToM
      lowestLayerPositive tau fA initialLinks)
    (root : MoleculeRootConfiguration d data) :
    absoluteAssociatedMoleculeIntegral flow reducesToM lowestLayerPositive tau
        fA initialLinks convergence root =
      associatedIntegralEpsilonFactor d data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d data,
          absoluteAssociatedTransportOperator flow reducesToM tau
            (absoluteAssociatedInputQ lowestLayerPositive flow.dynamics.labels
              tau fA initialLinks)
            convergence.unsignedSummable
            (assembleMoleculeConfiguration flow.dynamics.labels
              (root, nonroot)) ∂volume :=
  rfl

/-- The unsigned transport of a nonnegative input is nonnegative.  This is a
consequence of its exact preimage-sum formula, not an additional convention
about the bars in `|(S o 1)_M|`. -/
theorem absoluteAssociatedTransportOperator_nonneg_of_nonneg
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (tau : PositiveLayerWidth)
    (q : Boltzmann.Configuration d data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable flow reducesToM tau q)
    (hq : ∀ zPrime, 0 ≤ q zPrime)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    0 ≤ absoluteAssociatedTransportOperator flow reducesToM tau q summable z := by
  rw [absoluteAssociatedTransportOperator_eq_tsum]
  apply tsum_nonneg
  intro zPrime
  apply mul_nonneg
  · rcases moleculeReductionIndicator_mem_zero_one flow reducesToM zPrime.1 with
      hzero | hone
    · rw [hzero]
    · rw [hone]
      norm_num
  · exact hq zPrime.1

/-- The quantity denoted by `|IN_M|` in equation (3.12) is nonnegative on the
paper's domain `epsilon > 0`. -/
theorem absoluteAssociatedMoleculeIntegral_nonneg
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {wellFormed : data.WellFormed}
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (reducesToM : TopologicallyReducesToM d data)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed
      flow.dynamics.labels epsilon)
    (convergence : AssociatedMoleculeIntegralConvergence flow reducesToM
      lowestLayerPositive tau fA initialLinks)
    (hepsilon : 0 < epsilon)
    (root : MoleculeRootConfiguration d data) :
    0 ≤ absoluteAssociatedMoleculeIntegral flow reducesToM lowestLayerPositive
      tau fA initialLinks convergence root := by
  rw [absoluteAssociatedMoleculeIntegral_eq]
  apply mul_nonneg (associatedIntegralEpsilonFactor_pos hepsilon).le
  apply integral_nonneg
  intro nonroot
  apply absoluteAssociatedTransportOperator_nonneg_of_nonneg
  intro zPrime
  exact abs_nonneg _

end


end Boltzmann.Molecule
