module

public import Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
public import Boltzmann.Estimates.Section6ActualTruncationPreviousResidualOrbitBound
public import Boltzmann.HardSphere.Proposition75InitialGainGeometricPlusIntegral

/-!
# Equation (3.20) in the form its own proof establishes

Locked source: arXiv:2408.07818v3, Proposition 3.25(4) and Definition 3.23
(printed pp. 33-34), the proof of (3.20) in (5.96)-(5.100) (pp. 59-61), and
Proposition 7.5 with (7.9) (pp. 65-66).

The proof of (3.20) produces the factor `2` of (5.98) and (5.100). The error
operator `(S^E - S^T) o 1_E` is bounded by the triangle inequality and the L¹
invariance of both flows. The printed (3.20) drops this factor. The theorem
below keeps it on the class term, where the proof puts it. On the `Err` term
the threshold absorbs it into the printed `epsilon^(-8(d-1)Lambda_ell)`.

Every object is the actual one.
* The left side is the L¹ norm of the actual (4.18) error correlation
  `f^err_s(t_fin)`. It is built on the actual (1.7) law and the actual
  `(Lambda_ell, Gamma)`-truncated dynamics. It holds for every `s ≤ A_L`,
  including `s = 0`.
* The class term sums over the actual classes `[M] ∈ F^{trc.err}_{Lambda_ell}`
  with `r(M) = [s]`. These are the exact corrected Definition 3.20(4)
  representatives, carrying the author-approved isolated initial gain, full,
  with root labels `Icc 1 s`, modulo gain-preserving isomorphism.
* Each class carries `‖|IN_M|‖_{L¹}` written as in (7.9):
  `epsilon^(-(d-1)|M|_{p\r}) ∫ 1_M |Q|`.
  - `1_M` is the actual labeled-reduction event.
  - `f^A` is the actual one.
  - `Q` is the corrected (3.13) input, with the isolated initial gain used
    exactly once.
  - The value is lifted to the quotient. It does not depend on the
    representative because it equals `epsilon^(s(d-1))` times the approved
    full PLUS functional of Proposition 7.5
    (`actualTruncationRepresentativeINNorm_eq`).
* `‖Err((ell-1)tau)‖_{L¹}` is the actual residual family of (3.15) at time
  `(ell-1)tau`. Its norm is the maximum over the particle numbers
  `q ≤ 3 Lambda_ell`, which are the arities at which (5.100) evaluates it.

Not asserted:
* The literal Definition 3.22-3.23 class norm on the geometric prescribed
  dynamics of Definition 3.17. That norm is at most the class norm used here
  (`geometricINNorm_le_actualTruncationRepresentativeINNorm`). The converse
  direction of Proposition 7.5 is not available.
* An `Err` term at the root count `s`. The proof does not give one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualEquation320ProofForm

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open Section5ActualResidualFamilyIteration (actualLayerResidualFamily)
open Section5ActualResidualFamilyNormBound (actualResidualFamilyL1Max)
open Section6ActualPositiveLayerTruncationClassReadback
open Section6ActualFullTruncationClassReadback
open Section6ActualTruncationPreviousResidualFamilyBound (nextLayer)
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- Equation (7.9) for one qualified actual truncation representative:
`epsilon^(-(d-1)|M|_{p\r}) ∫ 1_M |Q|` over the complete initial
configuration of `p(M)`. Here `1_M` is the actual labeled-reduction event
on the original associated time domain. `Q` is the corrected (3.13) input,
with the actual `f^A`, every initial link and the isolated initial gain
used exactly once. -/
def actualTruncationRepresentativeINNorm {d : ℕ}
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (convention : InitialLinkBoundaryConvention)
    (representative : ActualPositiveTruncationWholeRepresentative caps s) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d representative.1.molecule.data epsilon) *
    ∫⁻ initial in definition73PhysicalLabeledReductionTimeSet (d := d)
        representative.1.molecule.data epsilon tau Identity.equivFin
        (definition73RealAssociatedTimeDomain representative.1.molecule.data.layers tau),
      ENNReal.ofReal |representative.1.gain.associatedInputQ representative.2.1.1.symm.le
        Identity.equivFin tau fA
        (AdmissibleInitialLinkFactor.ofBoundary representative.1.molecule.wellFormed
          Identity.equivFin epsilon (fun _ => convention)) initial|

/-- Proposition 7.5 as proved for the actual representative. The (7.9) norm
equals the root factor `epsilon^(s(d-1))` times the approved full PLUS
class value of that same representative. Both use the same gain, links,
`f^A` and boundary convention. -/
theorem actualTruncationRepresentativeINNorm_eq {d : ℕ} (hd : 2 ≤ d)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (representative : ActualPositiveTruncationWholeRepresentative caps s) :
    actualTruncationRepresentativeINNorm epsilon tau fA convention representative =
      ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
        actualPositiveTruncationWholeClassPLUS epsilon positive tau fA convention
          (Quotient.mk _ representative) := by
  let decorated := representative.1
  let data := decorated.molecule.data
  let wf : data.WellFormed := decorated.molecule.wellFormed
  let full : data.IsFull := representative.2.2.1
  let lower : data.layers.bounds.ellLo = 1 := representative.2.1.1
  let links := AdmissibleInitialLinkFactor.ofBoundary (d := d) wf Identity.equivFin epsilon
    (fun _ => convention)
  let event : Set (Configuration d data.incidence.lineCount) :=
    definition73PhysicalLabeledReductionTimeSet data epsilon tau Identity.equivFin
      (definition73RealAssociatedTimeDomain data.layers tau)
  have plusRead : actualPositiveTruncationWholeClassPLUS epsilon positive tau fA convention
      (Quotient.mk _ representative) =
      ENNReal.ofReal (decorated.gain.factor d epsilon) *
        wf.parentAcyclic.definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
          full wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput full lower.symm.le Identity.equivFin tau fA
              links) input)) := rfl
  have identity := Section6ActualPositiveLayerTruncationIntegralSource.fullPLUS_eq_physicalInput
    hd wf full lower positive Identity.equivFin tau fA links
    wf.definition73AtomBranchPresentationFamily wf.parentAcyclic.definition73AtomLinearization
  have gainMass : (∫⁻ initial in event,
      ENNReal.ofReal |decorated.gain.associatedInputQ lower.symm.le Identity.equivFin tau fA
        links initial|) =
      ENNReal.ofReal (decorated.gain.factor d epsilon) *
        ∫⁻ initial in event,
          ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le Identity.equivFin tau fA
            links initial) := by
    calc
      _ = ∫⁻ initial in event, ENNReal.ofReal (decorated.gain.factor d epsilon) *
          ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le Identity.equivFin tau fA
            links initial) := by
        apply lintegral_congr
        intro initial
        change ENNReal.ofReal |decorated.gain.factor d epsilon *
          associatedInputQ lower.symm.le Identity.equivFin tau fA links initial| = _
        rw [abs_mul, abs_of_pos (decorated.gain.factor_pos d positive),
          ENNReal.ofReal_mul (decorated.gain.factor_pos d positive).le]
        rfl
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have rootCount : data.layers.rootLineNumber = s :=
    rootLineNumber_eq_of_rootLabelSet_eq_Icc decorated.molecule s representative.2.2.2
  have factor : ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) =
      ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) := by
    rw [← ENNReal.ofReal_mul (pow_pos positive _).le]
    apply congrArg ENNReal.ofReal
    have algebra := proposition75_full_epsilon_prefactor_algebra d data wf full
      (Equiv.refl (RootLine data.layers)) positive
    rw [definition75_nonrootCarrier_card_eq_nonrootLineNumber,
      definition75_rootCarrier_card_eq_rootLineNumber data (Equiv.refl _), rootCount] at algebra
    calc
      associatedIntegralEpsilonFactor d data epsilon =
          epsilon ^ (-((d - 1 : ℕ) : ℤ) * (data.layers.nonrootLineNumber : ℤ)) := by
        unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
        congr 1
        push_cast
        ring
      _ = epsilon ^ (((d - 1 : ℕ) : ℤ) * (s : ℤ)) *
          definition73AssociatedEpsilonFactor d data.incidence epsilon := algebra.symm
      _ = _ := by
        congr 1
        rw [show ((d - 1 : ℕ) : ℤ) * (s : ℤ) = ((s * (d - 1) : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast]
  calc
    actualTruncationRepresentativeINNorm epsilon tau fA convention representative =
        ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
          ∫⁻ initial in event, ENNReal.ofReal |decorated.gain.associatedInputQ lower.symm.le
            Identity.equivFin tau fA links initial| := rfl
    _ = ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
        (ENNReal.ofReal (decorated.gain.factor d epsilon) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            ∫⁻ initial in event, ENNReal.ofReal (absoluteAssociatedInputQ lower.symm.le
              Identity.equivFin tau fA links initial))) := by
      rw [gainMass, factor]
      ac_rfl
    _ = _ := by
      rw [plusRead, identity]

/-- The (7.9) norm on an actual truncation class. It is lifted from the
representatives. Well-definedness is not supplied: it is proved from
`actualTruncationRepresentativeINNorm_eq` and the invariance of the approved
PLUS class value. -/
def actualTruncationClassINNorm {d : ℕ} (hd : 2 ≤ d)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention) :
    ActualPositiveTruncationWholeClass caps s → ℝ≥0∞ :=
  Quotient.lift (actualTruncationRepresentativeINNorm epsilon tau fA convention) (by
    intro first second equivalent
    rw [actualTruncationRepresentativeINNorm_eq hd positive tau fA convention first,
      actualTruncationRepresentativeINNorm_eq hd positive tau fA convention second,
      Quotient.sound equivalent])

/-- Every representative computes the class value by its own (7.9) norm. -/
theorem actualTruncationClassINNorm_mk {d : ℕ} (hd : 2 ≤ d)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (representative : ActualPositiveTruncationWholeRepresentative caps s) :
    actualTruncationClassINNorm hd positive tau fA convention (Quotient.mk _ representative) =
      actualTruncationRepresentativeINNorm epsilon tau fA convention representative :=
  rfl

/-- On every actual class, the (7.9) norm is the root factor times the
approved full PLUS class value. -/
theorem actualTruncationClassINNorm_eq {d : ℕ} (hd : 2 ≤ d)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (target : ActualPositiveTruncationWholeClass caps s) :
    actualTruncationClassINNorm hd positive tau fA convention target =
      ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
        actualPositiveTruncationWholeClassPLUS epsilon positive tau fA convention target := by
  refine Quotient.inductionOn target ?_
  intro representative
  exact actualTruncationRepresentativeINNorm_eq hd positive tau fA convention representative

/-- The literal Definition 3.22-3.23 integral on the geometric prescribed
dynamics of Definition 3.17 uses the same corrected `Q`. Its root L¹ norm
is at most the (7.9) norm used in (3.20) below. This is the proved
direction of Proposition 7.5; the converse is not asserted. -/
theorem geometricINNorm_le_actualTruncationRepresentativeINNorm {d : ℕ} (hd : 2 ≤ d)
    {caps : MoleculeData.Definition320Parameters} {s : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (convention : InitialLinkBoundaryConvention)
    (representative : ActualPositiveTruncationWholeRepresentative caps s)
    (deleted : AllODeletedCMolecule representative.1.molecule.data) :
    (∫⁻ root : MoleculeRootConfiguration d representative.1.molecule.data,
      Section5InitialGainGeometricMajorant.initialGainGeometricUnsignedIntegral
        representative.1.gain deleted Identity.equivFin representative.2.1.1.symm.le hd positive
        tau fA (fun _ => convention) root) ≤
      actualTruncationRepresentativeINNorm epsilon tau fA convention representative := by
  have geometric :=
    Proposition75InitialGainGeometricPlusIntegral.proposition75_initialGainGeometricUnsignedIntegral_lintegral_le_fullPLUS
      representative.1.molecule.wellFormed representative.2.2.1 representative.2.1.1
      representative.1.gain deleted Identity.equivFin hd positive tau fA (fun _ => convention)
  rw [actualTruncationRepresentativeINNorm_eq hd positive tau fA convention representative]
  refine geometric.trans (le_of_eq ?_)
  have rootCount : Fintype.card (RootLine representative.1.molecule.data.layers) = s := by
    rw [fintypeCard_rootLine]
    exact rootLineNumber_eq_of_rootLabelSet_eq_Icc representative.1.molecule s
      representative.2.2.2
  rw [rootCount, show ((d - 1 : ℕ) : ℤ) * (s : ℤ) = ((s * (d - 1) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, mul_assoc]
  rfl

/-- The approved whole-class PLUS layer mass of the corrected source is
exactly the (3.20) class sum of (7.9) norms at the layer `prior + 1`. -/
theorem actualFullTruncationWholeClassPLUSLayerMass_eq_classINNormSum
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L) :
    actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior =
      ∑' target : ActualPositiveTruncationWholeClass
          (parameters.fParameters (nextLayer parameters prior)) s,
        actualTruncationClassINNorm hd parameters.epsilon_positive parameters.tau
          (actualMeasurableLayerApproximation parameters hd two f0 finite) .near target := by
  unfold actualFullTruncationWholeClassPLUSLayerMass
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro target
  exact (actualTruncationClassINNorm_eq hd parameters.epsilon_positive parameters.tau
    (actualMeasurableLayerApproximation parameters hd two f0 finite) .near target).symm

/-- The previous index `ell - 1 ∈ Fin L` and the paper's layer
`ell ∈ [1 : L]`. -/
def priorLayerEquiv (parameters : Proposition325Parameters) :
    Fin parameters.L ≃ PositiveCumulantLayerIndex parameters.L where
  toFun := nextLayer parameters
  invFun ell := ⟨ell.1 - 1, by
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp ell.2
    omega⟩
  left_inv prior := by
    apply Fin.ext
    show prior.1 + 1 - 1 = prior.1
    omega
  right_inv ell := by
    apply Subtype.ext
    show ell.1 - 1 + 1 = ell.1
    obtain ⟨lower, _⟩ := Finset.mem_Icc.mp ell.2
    omega

/-- Equation (3.20) with the factor `2` of (5.98)/(5.100), on the actual
objects. There is one threshold, fixed before the parameter block, the
initial data and the root count. For every `s ≤ A_L`:
`‖f^err_s(t_fin)‖_{L¹}` is at most the sum over `ell = 1, ..., L` of
`2 * Σ_{[M] ∈ F^{trc.err}_{Lambda_ell}, r(M) = [s]} ‖|IN_M|‖_{L¹}` plus
`epsilon^(-8(d-1)Lambda_ell) * ‖Err((ell-1)tau)‖_{L¹}`.
* `‖|IN_M|‖_{L¹}` is the (7.9) norm of the actual class.
* `‖Err((ell-1)tau)‖_{L¹}` is the maximum of the actual residual family over
  the arities `q ≤ 3 Lambda_ell` used by (5.100).
No rate, class-count, coverage, Err or target bound is a premise. -/
theorem exists_pos_actualErrorCorrelation_le_equation320_proofForm
    (d L Gamma : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ s : ℕ, s ≤ parameters.A parameters.L →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
                (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
              ∑ ell : PositiveCumulantLayerIndex parameters.L,
                (2 * ∑' M : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s,
                    actualTruncationClassINNorm hd parameters.epsilon_positive parameters.tau
                      (actualMeasurableLayerApproximation parameters hd two f0 finite) .near M +
                  parameters.equation320Factor d ell *
                    ENNReal.ofReal (actualResidualFamilyL1Max (3 * parameters.Lambda ell.1)
                      (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)))) := by
  obtain ⟨source0, sourcePositive, source⟩ :=
    exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales
      d L rho hd rhoFinite
  obtain ⟨paid0, paidPositive, paid⟩ :=
    Section6ActualTruncationPreviousResidualOrbitBound.exists_pos_two_mul_actualPreviousResidualLayerMass_le_familyMax
      d L Gamma hd
  refine ⟨min source0 paid0, lt_min sourcePositive paidPositive, ?_⟩
  intro parameters compatible sameL sameGamma small two f0 finite spatial s sBound
  have sourceBound := source parameters compatible sameL (small.trans (min_le_left _ _))
    two f0 finite spatial s ((parameters.A_terminal_spec s).mp sBound)
  have each (prior : Fin parameters.L) :
      2 * (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
        actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) ≤
        2 * ∑' M : ActualPositiveTruncationWholeClass
            (parameters.fParameters (nextLayer parameters prior)) s,
          actualTruncationClassINNorm hd parameters.epsilon_positive parameters.tau
            (actualMeasurableLayerApproximation parameters hd two f0 finite) .near M +
        parameters.equation320Factor d (nextLayer parameters prior) *
          ENNReal.ofReal (actualResidualFamilyL1Max
            (3 * parameters.Lambda (nextLayer parameters prior).1)
            (actualLayerResidualFamily parameters hd two f0
              ((nextLayer parameters prior).1 - 1))) := by
    rw [mul_add, actualFullTruncationWholeClassPLUSLayerMass_eq_classINNormSum]
    apply add_le_add le_rfl
    have index : (nextLayer parameters prior).1 - 1 = prior.1 := by
      show prior.1 + 1 - 1 = prior.1
      omega
    rw [index]
    exact paid parameters compatible sameL sameGamma (small.trans (min_le_right _ _))
      two f0 s prior
  calc
    _ ≤ 2 * ∑ prior : Fin parameters.L,
          (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
            actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) :=
      sourceBound
    _ = ∑ prior : Fin parameters.L,
          2 * (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
            actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) :=
      Finset.mul_sum _ _ _
    _ ≤ _ := (Finset.sum_le_sum (fun prior _ => each prior)).trans_eq
      (Fintype.sum_equiv (priorLayerEquiv parameters) _ _ (fun _ => rfl))

/-- The finite family maximum grows with its particle range. -/
private theorem actualResidualFamilyL1Max_mono {d P Q : ℕ} (le : P ≤ Q)
    (residual : ∀ N, Configuration d N → ℝ) :
    actualResidualFamilyL1Max P residual ≤ actualResidualFamilyL1Max Q residual := by
  unfold actualResidualFamilyL1Max
  apply Finset.sup'_le
  intro p _
  exact Finset.le_sup'
    (fun q : Fin (Q + 1) => ∫ initial : Configuration d q.1, |residual q.1 initial|)
    (Finset.mem_univ ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.succ_le_succ le)⟩)

/-- Every arity `q ≤ 3 Lambda_ell` read by (5.100) lies in the range
`q ≤ A_(ell-1)` of the (3.15) family at time `(ell-1)tau`. -/
private theorem threeLambda_le_previousA {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    3 * parameters.Lambda ell.1 ≤ parameters.A (ell.1 - 1) := by
  obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp ell.2
  have lambdaTwo : 2 ≤ parameters.Lambda ell.1 := two ell.1 lower upper
  have square : 2 * parameters.Lambda ell.1 ≤ parameters.Lambda ell.1 ^ 2 := by nlinarith
  have cube : 4 * parameters.Lambda ell.1 ≤ parameters.Lambda ell.1 ^ 3 := by
    calc
      4 * parameters.Lambda ell.1 = 2 * (2 * parameters.Lambda ell.1) := by ring
      _ ≤ 2 * parameters.Lambda ell.1 ^ 2 := Nat.mul_le_mul_left 2 square
      _ ≤ parameters.Lambda ell.1 * parameters.Lambda ell.1 ^ 2 :=
        Nat.mul_le_mul_right _ lambdaTwo
      _ = parameters.Lambda ell.1 ^ 3 := by ring
  have dimension : 2 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  calc
    3 * parameters.Lambda ell.1 ≤ parameters.Lambda ell.1 ^ 3 := by omega
    _ ≤ parameters.Lambda ell.1 ^ (10 * parameters.scaleDimension) :=
      pow_le_pow_right' (by omega) (by omega)
    _ = parameters.A (ell.1 - 1) := (parameters.A_previous_eq ell.1 lower upper).symm

/-- The same (3.20) with factor `2`, now with `‖Err((ell-1)tau)‖_{L¹}` read
as the maximum over the complete range `q ≤ A_(ell-1)` of the (3.15) family
at time `(ell-1)tau`. This follows from the stronger form above because
`3 Lambda_ell ≤ A_(ell-1)`. -/
theorem exists_pos_actualErrorCorrelation_le_equation320_proofForm_familyRange
    (d L Gamma : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ s : ℕ, s ≤ parameters.A parameters.L →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
                (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
              ∑ ell : PositiveCumulantLayerIndex parameters.L,
                (2 * ∑' M : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s,
                    actualTruncationClassINNorm hd parameters.epsilon_positive parameters.tau
                      (actualMeasurableLayerApproximation parameters hd two f0 finite) .near M +
                  parameters.equation320Factor d ell *
                    ENNReal.ofReal (actualResidualFamilyL1Max (parameters.A (ell.1 - 1))
                      (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)))) := by
  obtain ⟨epsilon0, positive0, bound⟩ :=
    exists_pos_actualErrorCorrelation_le_equation320_proofForm d L Gamma rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL sameGamma small two f0 finite spatial s sBound
  refine (bound parameters compatible sameL sameGamma small two f0 finite spatial s sBound).trans ?_
  apply Finset.sum_le_sum
  intro ell _
  apply add_le_add le_rfl
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (actualResidualFamilyL1Max_mono
    (threeLambda_le_previousA parameters compatible hd two ell) _)) _

end
end Boltzmann.Estimates.Section6ActualEquation320ProofForm
