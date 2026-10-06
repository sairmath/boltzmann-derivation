module

public import Boltzmann.Molecule.InitialGainIsomorphismQuotient
public import Boltzmann.HardSphere.Section5InitialGainWholeSourceFaithfulness
public import Boltzmann.HardSphere.Section5InitialGainCandidateQualification
public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperSum

/-!
# Actual full corrected sources inject into the gain-preserving target

Use the original normalized representative sections, every previous subset
and the complete corrected initial forest. The actual native glued molecule
is qualified and full; its gain-preserving whole isomorphism recovers the
entire source. The resulting finite-image reindexing has coefficient one.
Only a weight already defined on the target classes is reindexed here;
no coordinate function or integral is assumed to descend to that quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceTarget
open Classical Boltzmann.Molecule
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainWholeSourceFaithfulness
open Section5InitialGainFullSourcePaperSum
open scoped BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (terminalCap : H.card ≤ parameters.A ell.1)

private instance sourceFinite : Finite (FullSource parameters ell H) := by
  letI := sourceChoice_finite (normalizedSections parameters) ell.1 H
  infer_instance

private instance sourceFintype : Fintype (FullSource parameters ell H) := Fintype.ofFinite _

/-- The actual representative, including its original isolated gains. -/
def fullSourceTargetRepresentative (source : FullSource parameters ell H) :
    InitialGainExactFRootRepresentative (parameters.fParameters ell) H :=
  ⟨decoratedCandidate (normalizedSections parameters) source.1,
    decoratedCandidate_exactIsFRepresentative (normalizedSections parameters) source.1 terminalCap,
    Section5Equation588.candidate_isFull (sequence (normalizedSections parameters) source.1) source.2,
    Section5Equation588.candidate_rootLabelSet (sequence (normalizedSections parameters) source.1)⟩

/-- The source map retains the gain set as part of the target identity. -/
def fullSourceToRootClass (source : FullSource parameters ell H) :
    InitialGainExactFRootClass (parameters.fParameters ell) H :=
  Quotient.mk _ (fullSourceTargetRepresentative terminalCap source)

/-- Complete native cut recovery and exact gain transport make this map
injective on the actual full source domain. -/
theorem fullSourceToRootClass_injective :
    Function.Injective (fullSourceToRootClass (parameters := parameters) (ell := ell) terminalCap) := by
  intro first second equal
  have equivalent : InitialGainMoleculeEquivalent
      (decoratedCandidate (normalizedSections parameters) first.1)
      (decoratedCandidate (normalizedSections parameters) second.1) := Quotient.exact equal
  obtain ⟨iso⟩ := equivalent
  exact Subtype.ext (sourceChoice_eq_of_decoratedIso (normalizedSections parameters) first.1 second.1
    first.2 second.2 iso)

/-- Exactly the finitely many classes of the actual full corrected sources. -/
def fullSourceTargetImage : Finset (InitialGainExactFRootClass (parameters.fParameters ell) H) :=
  Finset.univ.image (fullSourceToRootClass terminalCap)

/-- Each attained target occurs once, including its initial gain decoration. -/
theorem fullSource_sum_eq_image_sum
    (weight : InitialGainExactFRootClass (parameters.fParameters ell) H → ℝ≥0∞) :
    (∑ source : FullSource parameters ell H, weight (fullSourceToRootClass terminalCap source)) =
      ∑ target ∈ fullSourceTargetImage terminalCap, weight target := by
  symm
  exact Finset.sum_image (fun _ _ _ _ equal => fullSourceToRootClass_injective terminalCap equal)

/-- Nonnegative enlargement from the genuine finite image to the complete
corrected target has coefficient one. No target estimate or finiteness of
the entire target family is assumed. -/
theorem fullSource_sum_le_rootClass_tsum
    (weight : InitialGainExactFRootClass (parameters.fParameters ell) H → ℝ≥0∞) :
    (∑ source : FullSource parameters ell H, weight (fullSourceToRootClass terminalCap source)) ≤
      ∑' target : InitialGainExactFRootClass (parameters.fParameters ell) H, weight target := by
  rw [fullSource_sum_eq_image_sum terminalCap weight]
  exact ENNReal.sum_le_tsum (fullSourceTargetImage terminalCap)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceTarget
