module

public import Boltzmann.HardSphere.Remark513Equation532PhysicalCovariance

/-!
# Definition-3.3 covariance of the upper equation-(5.32) term

The upper expression in equation (5.32) uses the unsigned associated
transport `|(S o 1)_M|` applied to the pointwise absolute value of the input
density.  Unlike the signed Penrose family, a concrete unsigned realization
contains molecule-prescribed dynamics, a reduction predicate, summability,
and its own full-line coordinate chart.  Naturality of those data under an
arbitrary Definition-3.3 molecule isomorphism is therefore not automatic.

This file isolates the exact operator-level naturality law.  Together with
compatibility of the two realization charts and finite-coordinate covariance
of the density, it implies pointwise covariance of the upper integrand,
transports integrability, and proves equality of the complete upper terms by
measure-preserving non-root change of variables.  Root labels, rather than
all physical labels, are sufficient; this is precisely the equivalence
relation of Definition 5.11.

No family of realizations, inhabitant of the naturality law, quotient descent,
or outer error-class sum is constructed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Operator and input covariance -/

/-- The unsigned associated realizations commute with the exact full-phase
coordinate rename induced by a molecule-data isomorphism.

This is the upper-operator analogue of carrier-exact equation (5.15).  It is
an explicit property of the supplied pair of concrete dynamics realizations,
not a consequence of their types. -/
def Definition57Equation532UpperOperatorCovariant
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau) : Prop :=
  ∀ (f : Definition57Function
      (Boltzmann.Configuration d source.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount),
    targetBase.unsignedOperator
        (definition57RenameFunctionByMoleculeDataIso iso f) z =
      sourceBase.unsignedOperator f
        (definition57MoleculeDataIsoConfigurationEquiv iso z)

/-- Pointwise absolute value commutes with the equation-(5.32) input rename
when the density is covariant under finite-coordinate equivalences. -/
theorem definition57Equation532AbsoluteInput_rename_of_densityInvariant
    {d ell : ℕ} (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (source target : Definition57OneLayerMolecule ell)
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (tau : PositiveLayerWidth) :
    definition57RenameFunctionByMoleculeDataIso iso
        (fun z ↦ |definition57Equation532Input density source tau z|) =
      fun z ↦ |definition57Equation532Input density target tau z| := by
  funext z
  change
    |definition57RenameFunctionByMoleculeDataIso iso
        (definition57Equation532Input density source tau) z| =
      |definition57Equation532Input density target tau z|
  rw [congrFun
    (definition57Equation532Input_rename_of_densityInvariant
      density densityInvariant source target iso tau) z]

/-! ## Pointwise upper-integrand covariance -/

/-- Exact covariance of the upper equation-(5.32) integrand for two concrete
unsigned realizations satisfying operator naturality and chart compatibility.
-/
theorem definition57Equation532UpperIntegrand_labeledIso
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    (iso : LabeledMoleculeIso source.molecule target.molecule)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (operatorCovariant : Definition57Equation532UpperOperatorCovariant
      source target iso.dataIso sourceBase targetBase)
    (chartCompatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceBase.flow.dynamics.labels targetBase.flow.dynamics.labels)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (root : MoleculeRootConfiguration d target.molecule.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.data) :
    targetBase.unsignedOperator
        (fun zPrime ↦
          |definition57Equation532Input density target tau zPrime|)
        (assembleMoleculeConfiguration targetBase.flow.dynamics.labels
          (root, nonroot)) =
      sourceBase.unsignedOperator
        (fun zPrime ↦
          |definition57Equation532Input density source tau zPrime|)
        (assembleMoleculeConfiguration sourceBase.flow.dynamics.labels
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  have covariance := operatorCovariant
    (fun zPrime ↦
      |definition57Equation532Input density source tau zPrime|)
    (assembleMoleculeConfiguration targetBase.flow.dynamics.labels
      (root, nonroot))
  rw [definition57Equation532AbsoluteInput_rename_of_densityInvariant
      density densityInvariant source target iso.dataIso tau,
    definition57MoleculeDataIsoConfigurationEquiv_eq_canonical,
    iso.dataIso.configurationEquiv_assemble_of_compatible d
      sourceBase.flow.dynamics.labels targetBase.flow.dynamics.labels
      chartCompatible] at covariance
  exact covariance

/-! ## Integrability and complete upper-term covariance -/

/-- Upper integrability transports from a source realization to a naturally
related target realization. -/
theorem definition57Equation532UpperIntegrable_labeledIso
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    (iso : LabeledMoleculeIso source.molecule target.molecule)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (operatorCovariant : Definition57Equation532UpperOperatorCovariant
      source target iso.dataIso sourceBase targetBase)
    (chartCompatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceBase.flow.dynamics.labels targetBase.flow.dynamics.labels)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532UpperIntegrable
      sourceBase density) :
    Definition57Equation532UpperIntegrable targetBase density := by
  intro root
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      sourceBase.unsignedOperator
        (fun zPrime ↦
          |definition57Equation532Input density source tau zPrime|)
        (assembleMoleculeConfiguration sourceBase.flow.dynamics.labels
          (sourceRoot, nonroot))
  have transportedIntegrable : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) :=
    (iso.dataIso.integrable_comp_nonrootConfigurationMeasurableEquiv_iff
      d sourceIntegrand).2 (sourceIntegrable sourceRoot)
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        targetBase.unsignedOperator
          (fun zPrime ↦
            |definition57Equation532Input density target tau zPrime|)
          (assembleMoleculeConfiguration targetBase.flow.dynamics.labels
            (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532UpperIntegrand_labeledIso source target iso
      sourceBase targetBase operatorCovariant chartCompatible density
      densityInvariant root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

/-- The complete upper equation-(5.32) term is unchanged after transporting
its root argument and non-root integration variables along a Definition-3.3
isomorphism. -/
theorem definition57Equation532UpperTerm_labeledIso
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    (iso : LabeledMoleculeIso source.molecule target.molecule)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (operatorCovariant : Definition57Equation532UpperOperatorCovariant
      source target iso.dataIso sourceBase targetBase)
    (chartCompatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceBase.flow.dynamics.labels targetBase.flow.dynamics.labels)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532UpperIntegrable
      sourceBase density)
    (root : MoleculeRootConfiguration d target.molecule.data) :
    definition57Equation532UpperTerm targetBase density
        (definition57Equation532UpperIntegrable_labeledIso source target iso
          sourceBase targetBase operatorCovariant chartCompatible density
          densityInvariant sourceIntegrable)
        root =
      definition57Equation532UpperTerm sourceBase density sourceIntegrable
        (iso.dataIso.rootConfigurationMeasurableEquiv d root) := by
  unfold definition57Equation532UpperTerm
  rw [associatedIntegralEpsilonFactor_eq_of_moleculeDataIso
    iso.dataIso epsilon]
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.data → ℝ :=
    fun nonroot ↦
      sourceBase.unsignedOperator
        (fun zPrime ↦
          |definition57Equation532Input density source tau zPrime|)
        (assembleMoleculeConfiguration sourceBase.flow.dynamics.labels
          (sourceRoot, nonroot))
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        targetBase.unsignedOperator
          (fun zPrime ↦
            |definition57Equation532Input density target tau zPrime|)
          (assembleMoleculeConfiguration targetBase.flow.dynamics.labels
            (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57Equation532UpperIntegrand_labeledIso source target iso
      sourceBase targetBase operatorCovariant chartCompatible density
      densityInvariant root nonroot
  rw [integrandEquality,
    iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv]

/-- The upper equation-(5.32) term is nonnegative on the paper's physical
domain `0 < epsilon`.  The density itself need not be nonnegative because the
unsigned operator receives its pointwise absolute value. -/
theorem definition57Equation532UpperTerm_nonneg
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532UpperIntegrable base density)
    (hepsilon : 0 < epsilon)
    (root : MoleculeRootConfiguration d M.molecule.data) :
    0 ≤ definition57Equation532UpperTerm base density integrable root := by
  unfold definition57Equation532UpperTerm
  apply mul_nonneg (associatedIntegralEpsilonFactor_pos hepsilon).le
  apply integral_nonneg
  intro nonroot
  change 0 ≤ base.unsignedOperator
    (fun zPrime ↦
      |density M.molecule.data.incidence.lineCount
        (definition53LayerStart ell tau.1) zPrime|)
    (assembleMoleculeConfiguration base.flow.dynamics.labels
      (root, nonroot))
  rw [base.unsignedOperator_eq_absoluteAssociatedTransportOperator]
  apply absoluteAssociatedTransportOperator_nonneg_of_nonneg
  intro zPrime
  exact abs_nonneg _

/-! ## Paper root coordinates -/

/-- Reading a paper root configuration on `[1, s]` commutes with every
Definition-3.3 molecule isomorphism.  Only preservation of root labels is
used. -/
theorem remark513PaperConfigurationToMoleculeRoot_labeledIso
    {d : ℕ} {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (s : ℕ)
    (sourceRootLabels :
      source.labels.rootLabelSet source.data.layers = Finset.Icc 1 s)
    (targetRootLabels :
      target.labels.rootLabelSet target.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s) :
    iso.dataIso.rootConfigurationMeasurableEquiv d
        (remark513PaperConfigurationToMoleculeRoot
          target s targetRootLabels z) =
      remark513PaperConfigurationToMoleculeRoot
        source s sourceRootLabels z := by
  funext line
  rw [iso.dataIso.rootConfigurationMeasurableEquiv_apply,
    remark513PaperConfigurationToMoleculeRoot_apply,
    remark513PaperConfigurationToMoleculeRoot_apply]
  apply congrArg z
  apply Subtype.ext
  exact iso.rootLabel_map line.1 line.2

/-- The upper equation-(5.32) term evaluated on the literal paper root
configuration carrier.  No normalization of non-root physical labels is
needed because the concrete realization supplies its own line chart. -/
noncomputable def definition57Equation532PaperUpperTerm
    {d ell : ℕ} {M : Definition57OneLayerMolecule ell}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (base : Definition57AssociatedTransportRealization d ell M epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532UpperIntegrable base density)
    (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s) : ℝ :=
  definition57Equation532UpperTerm base density integrable
    (remark513PaperConfigurationToMoleculeRoot
      M.molecule s rootLabels z)

/-- The paper-coordinate upper term is invariant under every supplied
naturally related pair of Definition-3.3 representatives. -/
theorem definition57Equation532PaperUpperTerm_labeledIso
    {d ell : ℕ} (source target : Definition57OneLayerMolecule ell)
    (iso : LabeledMoleculeIso source.molecule target.molecule)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (sourceBase : Definition57AssociatedTransportRealization
      d ell source epsilon tau)
    (targetBase : Definition57AssociatedTransportRealization
      d ell target epsilon tau)
    (operatorCovariant : Definition57Equation532UpperOperatorCovariant
      source target iso.dataIso sourceBase targetBase)
    (chartCompatible : iso.dataIso.NormalizedLineLabelingCompatible
      sourceBase.flow.dynamics.labels targetBase.flow.dynamics.labels)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (sourceIntegrable : Definition57Equation532UpperIntegrable
      sourceBase density)
    (s : ℕ)
    (sourceRootLabels :
      source.molecule.labels.rootLabelSet source.molecule.data.layers =
        Finset.Icc 1 s)
    (targetRootLabels :
      target.molecule.labels.rootLabelSet target.molecule.data.layers =
        Finset.Icc 1 s)
    (z : PaperConfiguration d s) :
    definition57Equation532PaperUpperTerm targetBase density
        (definition57Equation532UpperIntegrable_labeledIso source target iso
          sourceBase targetBase operatorCovariant chartCompatible density
          densityInvariant sourceIntegrable)
        s targetRootLabels z =
      definition57Equation532PaperUpperTerm sourceBase density
        sourceIntegrable s sourceRootLabels z := by
  unfold definition57Equation532PaperUpperTerm
  rw [definition57Equation532UpperTerm_labeledIso source target iso
    sourceBase targetBase operatorCovariant chartCompatible density
    densityInvariant sourceIntegrable]
  rw [remark513PaperConfigurationToMoleculeRoot_labeledIso iso s
    sourceRootLabels targetRootLabels z]

end

end Boltzmann.HardSphere
