module

public import Boltzmann.HardSphere.Section5MarkedActualSignedOperator
public import Boltzmann.HardSphere.Section5RetainedWeightInputLocality

/-!
# Complete actual marked weights depend only on their own particle inputs

The same marked terminal map identifies the physical particle set of its
AL-prime factors. Existing BODY, ordered-contact and owned-interaction
locality give a pointwise local representative of the full signed weight.
This is the weight locality needed for the actual component raw-operator
composition in the original E_H recurrence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part
private abbrev localBoundary (part : Part split small Hprev) :=
  definition57ExactCanonicalCarrierBoundary_of_labels (localM split small Hprev part)
    (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
    (localM split small Hprev part).molecule.labels.injective
private abbrev localIndex (part : Part split small Hprev) :=
  definition57ExactPaperOAtomIndexing_of_forest (localM split small Hprev part)
    ((definition514ActualComponentRestriction (retained split small) Hprev part).deletedClusterGraph_isForest_of_source
      (retained split small).2.1.2.2.2.2.2)

include roots in
/-- The AL-prime terminal uses exactly the original marked particle labels. -/
theorem markedActualComponentLabelSet_eq_base (part : Part split small Hprev) :
    (localM split small Hprev part).molecule.labels.labelSet =
      (markedActualCBase (canonicalSourceSplit split) small Hprev part).labels.labelSet := by
  rw [(markedActualTerminalPhysicalIso split small Hprev roots part).labelSet_eq]
  let M := (localM split small Hprev part).molecule
  let deletion := (markedActualDeletion split small Hprev roots part).deletion
  ext label
  constructor
  · intro member
    obtain ⟨line, equal⟩ := (M.labels.mem_labelSet label).mp member
    exact ((deletion.physicalLabeledTarget M).labels.mem_labelSet label).mpr
      ⟨deletion.lineEquiv line, (deletion.physicalLabeledTarget_label_map M line).trans equal⟩
  · intro member
    obtain ⟨line, equal⟩ := ((deletion.physicalLabeledTarget M).labels.mem_labelSet label).mp member
    exact (M.labels.mem_labelSet label).mpr ⟨deletion.lineEquiv.symm line, equal⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- All three original signed factors with the actual local ordered-event representative. -/
def markedActualComponentLocalWeight (part : Part split small Hprev)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  overlapAtomSign (localM split small Hprev part).molecule.data *
    (clusterSupportIndicator (localM split small Hprev part) (localBoundary split small Hprev roots part)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial *
      definition57PropositionIndicator (paperOrderedContactEvent (localM split small Hprev part)
        (localBoundary split small Hprev roots part) hd positive parameters.Lambda parameters.Gamma tau.1
        (localIndex split small Hprev part) initial)) *
    markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 initial part

/-- The representative is the same complete actual signed component weight AE. -/
theorem ae_markedActualComponentSignedWeight_eq_local (part : Part split small Hprev) :
    markedActualComponentSignedWeight split small Hprev roots hd positive tau part =ᵐ[volume]
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part := by
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact (localM split small Hprev part)
    (localBoundary split small Hprev roots part) hd positive parameters.Lambda parameters.Gamma tau.1
    (localIndex split small Hprev part)] with initial paper
  exact congrArg (fun weight => overlapAtomSign (localM split small Hprev part).molecule.data * weight *
    markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 initial part) paper

include roots in
private theorem allowed_input_congr (part : Part split small Hprev)
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet → first label = second label) :
    markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 first part =
      markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 second part := by
  have baseSame : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (markedActualCBase (canonicalSourceSplit split) small Hprev part).labels.labelSet →
        first label = second label := by
    intro label member
    apply same label
    rw [markedActualComponentLabelSet_eq_base split small Hprev roots part]
    exact member
  unfold markedActualAllowedMultiplier
  apply Finset.prod_congr rfl
  intro overlap _
  unfold restrictedCBaseNoninteractionFactor
  rw [propext (owned_interaction_local _ _ hd positive parameters.Lambda parameters.Gamma tau.1 baseSame _ _)]

/-- Changing every outside coordinate leaves the entire local signed weight unchanged. -/
theorem markedActualComponentLocalWeight_input_congr (part : Part split small Hprev)
    {first second : Definition51FullConfiguration d N}
    (same : ∀ label : Definition46ParticleLabel N,
      label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet → first label = second label) :
    markedActualComponentLocalWeight split small Hprev roots hd positive tau part first =
      markedActualComponentLocalWeight split small Hprev roots hd positive tau part second := by
  unfold markedActualComponentLocalWeight
  rw [body_orderedContact_input_congr (localM split small Hprev part) (localBoundary split small Hprev roots part)
    hd positive parameters.Lambda parameters.Gamma tau.1 same (localIndex split small Hprev part),
    allowed_input_congr split small Hprev roots hd positive tau part same]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
