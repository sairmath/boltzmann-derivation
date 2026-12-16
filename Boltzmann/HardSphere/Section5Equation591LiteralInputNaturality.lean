module

public import Boltzmann.HardSphere.Section5Equation591LiteralSourceInput
public import Boltzmann.HardSphere.Section5Equation588CoherentInterfaces
public import Boltzmann.Molecule.AssociatedInputQNaturality

/-!
# Genuine literal input covariance for the coherent (5.87) index

Source: class-independent summand discussion after (5.87), page 57,
and input identity (5.91), page 58, arXiv:2408.07818v3. This proves
the INPUT part for actual forest/density factors and genuine data maps.
It uses neither printed nor unrestricted Penrose naturality. The fixed
boundary convention is identical on every source and target initial link.
Operator, integration and complete weighted summation invariance are
separate; this input covariance is not presented as their replacement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Boltzmann.Molecule
open scoped BigOperators NNReal
noncomputable section

/-- Reindex all actual unshifted density factors with original start times. -/
theorem unshiftedAbsoluteDensityProduct_eq_of_dataIso
    {d : ℕ} {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (positive : 1 ≤ source.layers.bounds.ellLo)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    (∏ line : source.incidence.Line,
      |fA (associatedInputStartTime positive tau line)
        (iso.configurationEquiv d z (sourceLabels line))|) =
      ∏ line : target.incidence.Line,
        |fA (associatedInputStartTime (iso.ellLo_eq ▸ positive) tau line)
          (z (targetLabels line))| := by
  apply Fintype.prod_equiv iso.incidenceIso.lineEquiv
  intro line
  rw [iso.associatedInputStartTime_map positive tau line,
    iso.configurationEquiv_apply, compatible line]

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The source input equals the actual unshifted global link/line product;
this is derived from exact carrier maps, not a weight-factorization premise. -/
theorem literalSourceInput_eq_unshiftedProduct
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (forest : Equation571InitialForestSummand (data.roots (equation588ZeroRootIndex ell)))
    (realizes : forest.Realizes (data.pieces (equation588FirstPositiveLayer ell)).1)
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (firstLabels : NormalizedLineLabeling
      (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (labels : NormalizedLineLabeling
      (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence))
    (boundary : (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
      InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).lineCount) :
    literalSourceInput data forest realizes tau epsilon fA labels boundary z =
      initialLinkFactor
        (equation588CandidateMoleculeData_wellFormed data.toEquation587ExactRegularRepresentativeSequence)
        labels (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink
          data.toEquation587ExactRegularRepresentativeSequence link)) epsilon z *
      ∏ line : (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence).Line,
        |fA (((((equation588CandidateLayerData data.toEquation587ExactRegularRepresentativeSequence).startLayer
          line).1 - 1 : ℕ) : ℝ≥0) * tau.1) (z (labels line))| := by
  rw [candidateInitialLinkFactor_eq_initialBoundaryForestProduct
      data forest realizes firstLabels labels boundary epsilon z,
    inputDensity_product_eq data d tau fA (fun line => z (labels line))]
  rfl

/-- Genuine covariance of the complete original literal source input
under an actual candidate data isomorphism and canonical charts. The only
boundary choice is the SAME constant convention, not a new equality premise. -/
theorem literalSourceInput_eq_of_candidateDataIso
    (source target : Equation588ExactRegularPregluingData parameters ell H)
    (sourceForest : Equation571InitialForestSummand (source.roots (equation588ZeroRootIndex ell)))
    (targetForest : Equation571InitialForestSummand (target.roots (equation588ZeroRootIndex ell)))
    (sourceRealizes : sourceForest.Realizes (source.pieces (equation588FirstPositiveLayer ell)).1)
    (targetRealizes : targetForest.Realizes (target.pieces (equation588FirstPositiveLayer ell)).1)
    (iso : MoleculeDataIso
      (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence)
      (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      target.toEquation587ExactRegularRepresentativeSequence).lineCount) :
    literalSourceInput source sourceForest sourceRealizes tau epsilon fA
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence))
      (fun _ => boundary) (iso.configurationEquiv d z) =
    literalSourceInput target targetForest targetRealizes tau epsilon fA
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
      (fun _ => boundary) z := by
  let sourceLabels := MoleculeDataIso.canonicalNormalizedLineLabeling
    (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence)
  let targetLabels := MoleculeDataIso.canonicalNormalizedLineLabeling
    (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence)
  rw [literalSourceInput_eq_unshiftedProduct source sourceForest sourceRealizes tau epsilon fA
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (source.pieces (equation588FirstPositiveLayer ell)).1.data),
    literalSourceInput_eq_unshiftedProduct target targetForest targetRealizes tau epsilon fA
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (target.pieces (equation588FirstPositiveLayer ell)).1.data)]
  apply congrArg₂ (fun a b : ℝ => a * b)
  · exact iso.initialLinkFactor_comp_configurationEquiv
      (equation588CandidateMoleculeData_wellFormed source.toEquation587ExactRegularRepresentativeSequence)
      (equation588CandidateMoleculeData_wellFormed target.toEquation587ExactRegularRepresentativeSequence)
      sourceLabels targetLabels iso.normalizedLineLabelingCompatible_canonical
      (fun _ => boundary) epsilon z
  · exact unshiftedAbsoluteDensityProduct_eq_of_dataIso iso (by exact Nat.le_refl 1)
      sourceLabels targetLabels iso.normalizedLineLabelingCompatible_canonical tau fA z

/-- The independently defined coherent piece/interface relation really
preserves this actual source input under its induced coordinate change.
No fullness, consumed-free, label-kernel, arbitrary invariant weight or
prescribed-flow conjugacy is assumed. -/
theorem literalSourceInput_eq_of_coherent
    (source target : Equation588ExactRegularPregluingData parameters ell H)
    (sourceForest : Equation571InitialForestSummand (source.roots (equation588ZeroRootIndex ell)))
    (targetForest : Equation571InitialForestSummand (target.roots (equation588ZeroRootIndex ell)))
    (sourceRealizes : sourceForest.Realizes (source.pieces (equation588FirstPositiveLayer ell)).1)
    (targetRealizes : targetForest.Realizes (target.pieces (equation588FirstPositiveLayer ell)).1)
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence
      target.toEquation587ExactRegularRepresentativeSequence)
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d (equation588CandidateRawIncidence
      target.toEquation587ExactRegularRepresentativeSequence).lineCount) :
    literalSourceInput source sourceForest sourceRealizes tau epsilon fA
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence))
      (fun _ => boundary) (iso.candidateIso.dataIso.configurationEquiv d z) =
    literalSourceInput target targetForest targetRealizes tau epsilon fA
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
      (fun _ => boundary) z :=
  literalSourceInput_eq_of_candidateDataIso source target sourceForest targetForest
    sourceRealizes targetRealizes iso.candidateIso.dataIso tau epsilon fA boundary z

end
end Boltzmann.HardSphere.Section5Equation588
