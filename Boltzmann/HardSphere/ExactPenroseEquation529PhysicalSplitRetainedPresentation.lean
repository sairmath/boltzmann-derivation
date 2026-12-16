module

public import Boltzmann.HardSphere.ExactPenroseEquation529BoundedRetainedAllowedPrimeFactors
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RegularSplitCanonicalBoundary

/-!
# Pointwise equation-(5.29) presentations on the physical split image

An explicit regular physical equation-(5.26) split identifies the retained
molecule actually used by equation (5.29), but it does not construct the full
equation-(5.29) boundary.  The link below therefore keeps that boundary and
the locality of its `AL'(F)` factors as explicit data.  Its base and selected
forest are definitionally the base and forest of the supplied split.

The retained equality is sufficient to place the boundary on the bounded
split carrier.  It also identifies the boundary's ambient realization with
the canonical split ambient realization: exact ambient realizations are
determined by the physical line labels.  This is only ambient/chart
coherence.  It does not identify the two full equation-(5.10) carrier
boundaries, whose cluster reconstructions and joined-pair presentations can
depend on deletion choices.

For any retained boundary with factorwise `AL'(F)` locality, the normalized
pointwise presentation below is exactly the ambient equation-(5.29) operator
on the zero-complement section.  No static exact-`F` coverage, split-image
stability under arbitrary retained relabelings, or equation-(5.15) covariance
is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## A regular split output in the bounded retained domain -/

/-- The bounded one-layer molecule carried by the regular retained coordinate
of one explicit physical equation-(5.26) split. -/
def definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots) :
    Definition57BoundedOneLayerMolecule N ell :=
  ⟨definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular,
    (definition57ExactAmbientRealization_nonempty_iff_labelsInAmbientRange
      (definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
        split regular)).mp
      ⟨(definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
        split regular).ambient⟩⟩

/-- An explicitly supplied retained equation-(5.29) boundary linked to the
regular retained coordinate of a physical equation-(5.26) split.

The split does not construct `realization`.  This structure only requires
that its source base, selected forest, and retained molecule are the literal
ones belonging to the split. -/
structure Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
    {N ell s d : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots)
    (epsilon : ℝ) (tau : PositiveLayerWidth) where
  realization : Definition510Equation529RetainedBoundary (d := d)
    (definition510Equation525PhysicalUnderlyingBase split.source.1)
    s_le_N parameters.Lambda split.two_le_Lambda parameters.Gamma
    split.source.2.1 epsilon tau
  retained_eq : realization.retained =
    definition510Equation526PhysicalRegularSplitRetainedOneLayerMolecule
      split regular
  locality :
    Definition510Equation529RetainedBoundary.Definition510Equation529AllowedPrimeFactorLocality
      realization

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {split : Definition510Equation525526PhysicalSplitBoundary
    N ell s parameters s_le_N}
  {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots}

/-- Forget the split witness after placing its explicitly linked retained
boundary on the actual bounded retained carrier. -/
def toDatum
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau) :
    Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell parameters.Lambda parameters.Gamma split.two_le_Lambda
        epsilon tau
        (definition510Equation529PhysicalRegularSplitRetainedBoundedMolecule
          split regular) where
  s := s
  s_le_N := s_le_N
  base := definition510Equation525PhysicalUnderlyingBase split.source.1
  F := split.source.2.1
  realization := link.realization
  bounded_eq := by
    apply Subtype.ext
    exact link.retained_eq
  locality := link.locality

private theorem exactAmbientRealization_eq
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (first second : Definition57ExactAmbientRealization N M) :
    first = second := by
  have particleSet_eq : first.particleSet = second.particleSet := by
    ext label
    constructor
    · intro hfirst
      obtain ⟨line, hline⟩ := first.lineLabelEquiv.surjective ⟨label, hfirst⟩
      have label_eq : (second.lineLabelEquiv line).1 = label := by
        apply Subtype.ext
        calc
          (second.lineLabelEquiv line).1.1 = M.molecule.labels line :=
            second.label_eq line
          _ = (first.lineLabelEquiv line).1.1 := (first.label_eq line).symm
          _ = label.1 := congrArg (fun value => value.1.1) hline
      rw [← label_eq]
      exact (second.lineLabelEquiv line).2
    · intro hsecond
      obtain ⟨line, hline⟩ := second.lineLabelEquiv.surjective ⟨label, hsecond⟩
      have label_eq : (first.lineLabelEquiv line).1 = label := by
        apply Subtype.ext
        calc
          (first.lineLabelEquiv line).1.1 = M.molecule.labels line :=
            first.label_eq line
          _ = (second.lineLabelEquiv line).1.1 := (second.label_eq line).symm
          _ = label.1 := congrArg (fun value => value.1.1) hline
      rw [← label_eq]
      exact (first.lineLabelEquiv line).2
  cases first with
  | mk firstParticleSet firstEquiv firstLabelEq =>
    cases second with
    | mk secondParticleSet secondEquiv secondLabelEq =>
      dsimp only at particleSet_eq
      subst secondParticleSet
      have equiv_eq : firstEquiv = secondEquiv := by
        apply Equiv.ext
        intro line
        apply Subtype.ext
        apply Subtype.ext
        exact (firstLabelEq line).trans (secondLabelEq line).symm
      subst secondEquiv
      rfl

/-- The retained datum and the canonical split boundary use the same ambient
realization.  This does not equate their full equation-(5.10) boundaries. -/
theorem canonicalAmbient_eq
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau) :
    (link.toDatum (d := d)).carrierBoundary.ambient =
      (definition510Equation526PhysicalRegularSplitRetainedCanonicalBoundary
        split regular).ambient :=
  exactAmbientRealization_eq _ _

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

/-! ## Pointwise carrier-exact equation-(5.29) presentations -/

/-- The three complete components of equation (5.29) at one fixed bounded
molecule carrier. -/
structure Definition510Equation529BoundedCarrierExactPresentationAt
    (d N ell : ℕ) (M : Definition57BoundedOneLayerMolecule N ell) where
  transport : Definition57LinearOperator
    (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount)
  truncatedIndicator : Definition57Function
    (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount)
  allowedPrimeNoninteractionMultiplier : Definition57Function
    (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount)

namespace Definition510Equation529BoundedCarrierExactPresentationAt

/-- The literal equation-(5.29) composition at one bounded molecule. -/
def artificialPenroseOperator
    {d N ell : ℕ} {M : Definition57BoundedOneLayerMolecule N ell}
    (presentation :
      Definition510Equation529BoundedCarrierExactPresentationAt d N ell M) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount) :=
  overlapAtomSign M.1.molecule.data •
    presentation.transport.comp
      ((definition57MultiplicationOperator presentation.truncatedIndicator).comp
        (definition57MultiplicationOperator
          presentation.allowedPrimeNoninteractionMultiplier))

end Definition510Equation529BoundedCarrierExactPresentationAt

namespace Definition510Equation529RetainedBoundary

variable {d N ell s Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}
  {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
  {F : Definition510SelectionForest base s_le_N Lambda}

/-- Normalize one retained boundary to a pointwise carrier-exact
equation-(5.29) presentation. -/
def toBoundedCarrierExactPresentationAt
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (locality : Definition510Equation529AllowedPrimeFactorLocality realization) :
    Definition510Equation529BoundedCarrierExactPresentationAt
      d N ell realization.toBoundedMolecule where
  transport := realization.associated.transportOperator
  truncatedIndicator := realization.retainedTruncatedFactorFamily.multiplier
  allowedPrimeNoninteractionMultiplier :=
    (realization.retainedAllowedPrimeFactorFamily locality).multiplier

/-- The normalized pointwise presentation is exactly the ambient retained
equation-(5.29) operator on the zero-complement section. -/
theorem
    toBoundedCarrierExactPresentationAt_artificialPenroseOperator_eq_ambient_zeroSection
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (locality : Definition510Equation529AllowedPrimeFactorLocality realization)
    (f : Definition57Function
      (Boltzmann.Configuration d
        realization.retained.molecule.data.incidence.lineCount))
    (z : Boltzmann.Configuration d
      realization.retained.molecule.data.incidence.lineCount) :
    Definition510Equation529BoundedCarrierExactPresentationAt.artificialPenroseOperator
        (realization.toBoundedCarrierExactPresentationAt locality) f z =
      realization.artificialPenroseOperator
        (fun z0 => f
          (realization.retainedPhaseEquiv
            (definition51RestrictConfiguration
              realization.equation510Boundary.ambient.particleSet z0)))
        (definition51MergeConfiguration
          realization.equation510Boundary.ambient.particleSet
          (realization.retainedPhaseEquiv.symm z) 0) := by
  rw [Definition510Equation529BoundedCarrierExactPresentationAt.artificialPenroseOperator]
  simp only [toBoundedCarrierExactPresentationAt]
  rw [Definition510Equation529RetainedBoundary.artificialPenroseOperator_apply]
  have truncated_eq : realization.retainedTruncatedFactorFamily.multiplier =
      realization.normalizeAmbientFactor realization.truncatedIndicator :=
    funext realization.retainedTruncatedFactorFamily_multiplier_eq
  have allowed_eq :
      (realization.retainedAllowedPrimeFactorFamily locality).multiplier =
        realization.normalizeAmbientFactor
          realization.allowedPrimeNoninteractionMultiplier :=
    funext (realization.retainedAllowedPrimeFactorFamily_multiplier_eq locality)
  rw [truncated_eq, allowed_eq]
  change overlapAtomSign realization.retained.molecule.data *
      realization.associated.transportOperator
        (fun x => realization.normalizeAmbientFactor
            realization.truncatedIndicator x *
          (realization.normalizeAmbientFactor
              realization.allowedPrimeNoninteractionMultiplier x * f x)) z = _
  unfold transportOnPhase liftPartialLinearOperator transportOnRetainedPhase
  simp only [definition57ConjugateLinearOperator_apply]
  let lambda := realization.equation510Boundary.ambient.particleSet
  have restrict_at_z : definition51RestrictConfiguration lambda
      (definition51MergeConfiguration lambda
        (realization.retainedPhaseEquiv.symm z) 0) =
      realization.retainedPhaseEquiv.symm z := by
    exact congrArg Prod.fst
      ((definition51SplitConfiguration lambda).apply_symm_apply
        (realization.retainedPhaseEquiv.symm z, 0))
  have complement_at_z : definition51RestrictComplementConfiguration lambda
      (definition51MergeConfiguration lambda
        (realization.retainedPhaseEquiv.symm z) 0) = 0 := by
    exact congrArg Prod.snd
      ((definition51SplitConfiguration lambda).apply_symm_apply
        (realization.retainedPhaseEquiv.symm z, 0))
  change overlapAtomSign realization.retained.molecule.data *
      realization.associated.transportOperator
        (fun x => realization.normalizeAmbientFactor
            realization.truncatedIndicator x *
          (realization.normalizeAmbientFactor
              realization.allowedPrimeNoninteractionMultiplier x * f x)) z =
    overlapAtomSign realization.retained.molecule.data *
      realization.associated.transportOperator _ _
  rw [restrict_at_z, complement_at_z]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  apply congrArg (fun value : ℝ =>
    overlapAtomSign realization.retained.molecule.data * value)
  apply congrArg (fun g => realization.associated.transportOperator g z)
  funext x
  unfold definition57PullbackFunction normalizeAmbientFactor
  have restrict_at_x : definition51RestrictConfiguration lambda
      (definition51MergeConfiguration lambda
        (realization.retainedPhaseEquiv.symm x) 0) =
      realization.retainedPhaseEquiv.symm x := by
    exact congrArg Prod.fst
      ((definition51SplitConfiguration lambda).apply_symm_apply
        (realization.retainedPhaseEquiv.symm x, 0))
  change realization.truncatedIndicator
        (definition51MergeConfiguration lambda
          (realization.retainedPhaseEquiv.symm x) 0) *
      (realization.allowedPrimeNoninteractionMultiplier
          (definition51MergeConfiguration lambda
            (realization.retainedPhaseEquiv.symm x) 0) * f x) =
    realization.truncatedIndicator
        (definition51MergeConfiguration lambda
          (realization.retainedPhaseEquiv.symm x) 0) *
      (realization.allowedPrimeNoninteractionMultiplier
          (definition51MergeConfiguration lambda
            (realization.retainedPhaseEquiv.symm x) 0) *
        f (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration lambda
            (definition51MergeConfiguration lambda
              (realization.retainedPhaseEquiv.symm x) 0))))
  rw [restrict_at_x]
  simp only [Equiv.apply_symm_apply]

end Definition510Equation529RetainedBoundary

namespace Definition510Equation529BoundedRetainedAllowedPrimeDatum

variable {d N ell Lambda Gamma : ℕ} {two_le_Lambda : 2 ≤ Lambda}
  {epsilon : ℝ} {tau : PositiveLayerWidth}
  {M : Definition57BoundedOneLayerMolecule N ell}

private def associatedAtCarrier
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :
    Definition57AssociatedTransportRealization d ell M.1 epsilon tau := by
  rw [← datum.bounded_eq]
  exact datum.realization.associated

private def normalizedTruncatedIndicator
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :
    Definition57Function
      (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount) := by
  rw [← datum.bounded_eq]
  exact datum.realization.retainedTruncatedFactorFamily.multiplier

private def normalizedAllowedPrimeMultiplier
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :
    Definition57Function
      (Boltzmann.Configuration d M.1.molecule.data.incidence.lineCount) := by
  rw [← datum.bounded_eq]
  exact (datum.realization.retainedAllowedPrimeFactorFamily
    datum.locality).multiplier

/-- The pointwise equation-(5.29) presentation transported to the bounded
molecule named by an existing retained datum. -/
def toCarrierExactPresentationAt
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M) :
    Definition510Equation529BoundedCarrierExactPresentationAt d N ell M where
  transport := datum.associatedAtCarrier.transportOperator
  truncatedIndicator := datum.normalizedTruncatedIndicator
  allowedPrimeNoninteractionMultiplier :=
    datum.normalizedAllowedPrimeMultiplier

/-- Through the datum's exact chart, the pointwise presentation recovers the
literal ambient equation-(5.10) multiplier. -/
theorem toCarrierExactPresentationAt_truncatedIndicator_chart_restrict
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (z0 : Definition51FullConfiguration d N) :
    datum.toCarrierExactPresentationAt.truncatedIndicator
        (definition57ExactEquation510CarrierChart datum.carrierBoundary
          (definition51RestrictConfiguration
            datum.carrierBoundary.ambient.particleSet z0)) =
      datum.realization.truncatedIndicator z0 := by
  cases datum with
  | mk s s_le_N base F realization bounded_eq locality =>
    subst M
    exact realization.retainedTruncatedFactorFamily_multiplier_chart_restrict z0

/-- Through the same chart, the pointwise presentation recovers the literal
ambient `AL'(F)` noninteraction multiplier. -/
theorem
    toCarrierExactPresentationAt_allowedPrimeNoninteractionMultiplier_chart_restrict
    (datum : Definition510Equation529BoundedRetainedAllowedPrimeDatum
      d N ell Lambda Gamma two_le_Lambda epsilon tau M)
    (z0 : Definition51FullConfiguration d N) :
    datum.toCarrierExactPresentationAt.allowedPrimeNoninteractionMultiplier
        (definition57ExactEquation510CarrierChart datum.carrierBoundary
          (definition51RestrictConfiguration
            datum.carrierBoundary.ambient.particleSet z0)) =
      datum.realization.allowedPrimeNoninteractionMultiplier z0 := by
  cases datum with
  | mk s s_le_N base F realization bounded_eq locality =>
    subst M
    exact realization.retainedAllowedPrimeFactorFamily_multiplier_chart_restrict
      locality z0

end Definition510Equation529BoundedRetainedAllowedPrimeDatum

end

end Boltzmann.HardSphere
