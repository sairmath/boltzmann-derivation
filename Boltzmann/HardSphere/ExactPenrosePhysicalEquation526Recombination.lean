module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526CanonicalCoverage
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Naturality
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RetainedRerootRecovery

/-!
# Exact recombination reduction for physical equation (5.26)

The reverse implication in the equation-(5.26) split-span fiber equality has
two logically separate requirements.  First, the printed retained coordinate
must determine the pre-rerooted retained component restriction.  The exact
condition for this is retained-reroot stability.  Second, physical isomorphisms
of the two raw complete-component restrictions must recombine to a physical
isomorphism of the full created targets.

This file isolates the second condition and proves that it implies the
existing raw and quotient pair-faithfulness criteria when every split is
retained-reroot stable.  Together with the already proved created coverage and
forward naturality, canonical pair reconstruction and raw recombination then
supply the complete conditional equation-(5.26) bijection boundary.

No retained-reroot stability, inverse gluing construction, or recombination
criterion is inhabited here.  In particular, this file does not silently
assume the missing total disconnected-union and O-creation constructors.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Raw restriction recombination -/

/-- Raw complete-component recombination obligation for equation (5.26).

This criterion is deliberately stated before external rerooting: equivalent
retained restrictions and equivalent discarded restrictions must determine
equivalent full created targets.  A total disconnected-union construction and
its restriction recovery laws would discharge this criterion. -/
def Definition510Equation526PhysicalRawRestrictionRecombinationCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        first.realization.retained second.realization.retained →
      PhysicalLabeledMoleculeEquivalent
        first.realization.discarded second.realization.discarded →
      PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first.source).1
        (definition510Equation525PhysicalForget second.source).1

/-- Exact domain normalization needed to use printed retained coordinates in
raw recombination: every split boundary must preserve its retained root-marker
data when rerooted by `[1,s]`. -/
def Definition510Equation526PhysicalAllSplitsRetainedRerootStable
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ split : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N,
    split.Definition510Equation526RetainedRerootStable

/-- Retained-reroot stability converts equivalence of the printed retained
coordinates into equivalence of the raw retained restrictions. -/
theorem definition510Equation526PhysicalRawRetainedEquivalent_of_pairEquivalent
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525526PhysicalSplitBoundary
      N ell s parameters s_le_N)
    (hfirst : first.Definition510Equation526RetainedRerootStable)
    (hsecond : second.Definition510Equation526RetainedRerootStable)
    (hpair : Definition510Equation526PhysicalPairEquivalent
      first.physicalEquation526Pair second.physicalEquation526Pair) :
    PhysicalLabeledMoleculeEquivalent
      first.realization.retained second.realization.retained := by
  rcases hpair.1 with ⟨printedIso⟩
  exact ⟨
    (first.retainedPhysicalIsoPhysicalEquation526PairRetained hfirst).trans
      (printedIso.trans
        (second.retainedPhysicalIsoPhysicalEquation526PairRetained
          hsecond).symm)⟩

/-- Exact retained-root stability plus raw restriction recombination implies
the existing raw pair-recombination faithfulness criterion. -/
theorem
    definition510Equation526PhysicalRawPairRecombinationFaithfulness_of_restrictionRecombination
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (hstable : Definition510Equation526PhysicalAllSplitsRetainedRerootStable
      N ell s parameters s_le_N)
    (hrecombine : Definition510Equation526PhysicalRawRestrictionRecombinationCriterion
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalRawPairRecombinationFaithfulnessCriterion
      N ell s parameters s_le_N := by
  intro first second hpair
  apply hrecombine first second
  · exact
      definition510Equation526PhysicalRawRetainedEquivalent_of_pairEquivalent
        first second (hstable first) (hstable second) hpair
  · exact hpair.2

/-- Quotient pair faithfulness follows from the same two explicit raw
conditions. -/
theorem definition510Equation526PhysicalSplit_pair_faithful_of_recombination
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (hstable : Definition510Equation526PhysicalAllSplitsRetainedRerootStable
      N ell s parameters s_le_N)
    (hrecombine : Definition510Equation526PhysicalRawRestrictionRecombinationCriterion
      N ell s parameters s_le_N) :
    ∀ first second : Definition510Equation525526PhysicalSplitBoundary
        N ell s parameters s_le_N,
      definition510Equation526PhysicalSplitPairProjection first =
          definition510Equation526PhysicalSplitPairProjection second →
        definition510Equation526PhysicalSplitCreatedProjection first =
          definition510Equation526PhysicalSplitCreatedProjection second :=
  definition510Equation526PhysicalRawPairRecombinationFaithfulnessCriterion_iff_pair_faithful
    |>.mp
      (definition510Equation526PhysicalRawPairRecombinationFaithfulness_of_restrictionRecombination
        hstable hrecombine)

/-! ## Conditional completion of the equation-(5.26) boundary -/

/-- The remaining exact inverse data assemble with the proved forward facts
to give the complete physical equation-(5.26) bijection boundary.

The canonical reconstruction premise is exactly pair-projection coverage.
The retained-root premise exposes the information-loss boundary, and the raw
restriction recombination premise exposes the missing disconnected-union
functoriality.  No premise is manufactured by this theorem. -/
theorem definition510Equation526PhysicalBijectionBoundaryOfReconstructionAndRecombination
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (hreconstruct :
      Definition510Equation526PhysicalCanonicalPairReconstructionCriterion
        N ell s parameters s_le_N)
    (hstable : Definition510Equation526PhysicalAllSplitsRetainedRerootStable
      N ell s parameters s_le_N)
    (hrecombine : Definition510Equation526PhysicalRawRestrictionRecombinationCriterion
      N ell s parameters s_le_N) :
    Definition510Equation526PhysicalBijectionBoundary
      N ell s parameters s_le_N where
  created_surjective :=
    definition510Equation526PhysicalSplitCreatedProjection_surjective_of_canonical
      two_le_Lambda
  pair_surjective :=
    definition510Equation526PhysicalCanonicalPairReconstructionCriterion_iff_pairProjection_surjective
      |>.mp hreconstruct
  choice_independent :=
    definition510Equation526PhysicalSplit_choice_independent
  pair_faithful :=
    definition510Equation526PhysicalSplit_pair_faithful_of_recombination
      hstable hrecombine

end

end Boltzmann.HardSphere
