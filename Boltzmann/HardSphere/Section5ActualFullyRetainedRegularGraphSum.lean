module

public import Boltzmann.HardSphere.Section5ActualRegularGraphRootCovariance
public import Boltzmann.HardSphere.Section5ActualPairRegimeIdentification
public import Boltzmann.HardSphere.Section5ActualBodyOperatorComposition
public import Boltzmann.HardSphere.Section5CanonicalOperatorRelabel
public import Boltzmann.Molecule.CanonicalComponentRestrictionAllRecovery

/-!
# The original regular graph sum with every particle retained

The additional gate says that every original base cluster belongs to a root
component. On the regular Penrose fibers this condition is unchanged by
selection. It isolates the original native regular class operators from the
larger sector sum with complementary particles. The gate and its source
readback are constructed here; no symmetry of the target class sum is an
input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators

noncomputable section

private def allRetainedGate
    {Cluster Edge Root : Type*} [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root]
    (data : RootedTruncatedPenroseData Cluster Edge Root) (Lambda : ℕ) (G : Finset Edge) : Prop :=
  data.AllRootComponentsSmall Lambda G ∧ data.rootedComponentUnion G = Finset.univ

private theorem selection_gate_iff
    {Cluster Edge Root : Type*} [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root]
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (positive : 1 ≤ Lambda) (G : Finset Edge) :
    allRetainedGate data Lambda (data.selection Lambda G) ↔ allRetainedGate data Lambda G := by
  have rootsEqual (noLarge : ∀ root, ¬ data.IsOversizedLeader Lambda G root) :
      data.rootedComponentUnion (data.selection Lambda G) = data.rootedComponentUnion G := by
    ext vertex
    simp only [data.mem_rootedComponentUnion_iff,
      data.rootComponent_selection_eq_of_no_oversized Lambda G noLarge]
  constructor
  · rintro ⟨small, all⟩
    have noLarge := data.no_oversized_of_allRootComponentsSmall_selection Lambda G positive small
    refine ⟨?_, (rootsEqual noLarge).symm.trans all⟩
    intro root
    rw [← data.rootComponent_selection_eq_of_no_oversized Lambda G noLarge root]
    exact small root
  · rintro ⟨small, all⟩
    have noLarge : ∀ root, ¬ data.IsOversizedLeader Lambda G root := by
      intro root large
      exact (Nat.not_le_of_lt (small root)) large.2
    exact ⟨data.allRootComponentsSmall_selection_of_no_oversized Lambda G noLarge,
      (rootsEqual noLarge).trans all⟩

private theorem filtered_expansion
    {Cluster Edge Root : Type*} [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root]
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (certificate : data.RootedTruncatedPenroseCertificate Lambda) (event : Edge → ℝ) :
    (∑ G ∈ E.powerset, if allRetainedGate data Lambda G then
      (-1 : ℝ) ^ G.card * ∏ edge ∈ G, event edge else 0) =
      ∑ forest ∈ certificate.toPenroseMapSpecification.range E,
        if allRetainedGate data Lambda forest.1 then
          (((-1 : ℝ) ^ forest.1.card * ∏ edge ∈ forest.1, event edge) *
            ∏ edge ∈ penroseAllowedSet E forest.1
              (data.forbiddenSet E (certificate.regime forest)), (1 - event edge))
        else 0 := by
  let specification := certificate.toPenroseMapSpecification (E := E)
  rw [specification.sum_eq_sum_range_sum_fiber E]
  apply Finset.sum_congr rfl
  intro forest member
  have same (G : Finset Edge)
      (belongs : G ∈ penroseFiber E (specification.selected forest) (specification.forbidden forest)) :
      allRetainedGate data Lambda G ↔ allRetainedGate data Lambda forest.1 := by
    have conditions := Finset.mem_filter.mp belongs
    have mapped : specification.pi G = forest :=
      (specification.equation520 G conditions.1 forest member).mpr conditions.2
    have selected : data.selection Lambda G = forest.1 :=
      (data.rootedPi_val_of_mem Lambda E conditions.1).symm.trans (congrArg Subtype.val mapped)
    rw [← selected]
    exact (selection_gate_iff data Lambda
      (le_trans (by decide : 1 ≤ 2) certificate.two_le_Lambda) G).symm
  by_cases supported : allRetainedGate data Lambda forest.1
  · rw [ite_eq_left supported]
    calc
      _ = ∑ G ∈ penroseFiber E (specification.selected forest) (specification.forbidden forest),
          (-1 : ℝ) ^ G.card * ∏ edge ∈ G, event edge := by
        apply Finset.sum_congr rfl
        intro G belongs
        exact ite_eq_left ((same G belongs).mpr supported)
      _ = _ := sum_penroseFiber_factorization E (specification.selected forest)
        (specification.forbidden forest) (specification.selected_subset forest member)
        (specification.selected_disjoint_forbidden forest member) event
  · rw [ite_eq_right supported]
    apply Finset.sum_eq_zero
    intro G belongs
    exact ite_eq_right (fun regular => supported ((same G belongs).mp regular))

variable {d N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (s_le_N : s ≤ N) (two : 2 ≤ Lambda)

/-- The original regular graph gate with every original base cluster in the
union of root components. This is the retained-all-particles source branch. -/
def actualFullyRetainedRegularGraphGate (G : Finset (Definition510PossibleOverlap base)) : Prop :=
  (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda G ∧
    (definition510RootedTruncatedPenroseData base s_le_N).rootedComponentUnion G = Finset.univ

/-- Every original BODY and interaction factor, with the genuine all-retained
regular graph gate. -/
def actualFullyRetainedRegularGraphWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial *
    ∑ G ∈ (definition510PossibleOverlapSet base).powerset,
      if actualFullyRetainedRegularGraphGate base Lambda s_le_N G then
        (-1 : ℝ) ^ G.card * ∏ overlap ∈ G,
          definition57PropositionIndicator
            (PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial)
      else 0

/-- The literal forest sum in which every particle is retained has the
same graph weight. The filter is proved constant on original Penrose fibers. -/
theorem actualFullyRetainedRegularForestWeight_sum_eq_graphWeight
    (initial : Definition51FullConfiguration d N) :
    (∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range
        (definition510PossibleOverlapSet base),
      if actualFullyRetainedRegularGraphGate base Lambda s_le_N forest.1 then
        actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial else 0) =
      actualFullyRetainedRegularGraphWeight base hd positive Lambda Gamma tau s_le_N initial := by
  have expansion := filtered_expansion (definition510RootedTruncatedPenroseData base s_le_N)
    Lambda (definition510PossibleOverlapSet base)
    (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two)
    (fun overlap => definition57PropositionIndicator
      (PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial))
  unfold allRetainedGate at expansion
  unfold actualFullyRetainedRegularGraphWeight actualFullyRetainedRegularGraphGate
  rw [expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro forest _
  by_cases supported :
      (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda forest.1 ∧
        (definition510RootedTruncatedPenroseData base s_le_N).rootedComponentUnion forest.1 = Finset.univ
  · simp only [ite_eq_left supported]
    rfl
  · simp only [ite_eq_right supported, mul_zero]

/-- The same finite raw operator identity, before any choice of density. -/
theorem actualFullyRetainedRegularForestOperator_sum_eq_graphOperator
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) :
    (∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range
        (definition510PossibleOverlapSet base),
      if actualFullyRetainedRegularGraphGate base Lambda s_le_N forest.1 then
        actualPenroseForestOperator base hd positive Lambda Gamma tau s_le_N two forest density output else 0) =
      phaseFiberSumReal
        (componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1)
        (fun initial => actualFullyRetainedRegularGraphWeight base hd positive Lambda Gamma tau s_le_N initial * density initial)
        output := by
  let forests := (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range
    (definition510PossibleOverlapSet base)
  let flow := componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1
  let term : Definition510SelectionForest base s_le_N Lambda → Definition51FullConfiguration d N → ℝ := fun forest initial =>
    (if actualFullyRetainedRegularGraphGate base Lambda s_le_N forest.1 then
      actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial else 0) * density initial
  symm
  change (∑' initial : {initial // flow initial = output},
    actualFullyRetainedRegularGraphWeight base hd positive Lambda Gamma tau s_le_N initial.1 * density initial.1) = _
  calc
    _ = ∑' initial : {initial // flow initial = output}, ∑ forest ∈ forests, term forest initial.1 := by
      apply tsum_congr
      intro initial
      rw [← actualFullyRetainedRegularForestWeight_sum_eq_graphWeight base hd positive Lambda Gamma tau s_le_N two initial.1,
        Finset.sum_mul]
    _ = ∑ forest ∈ forests, ∑' initial : {initial // flow initial = output}, term forest initial.1 :=
      componentGeometricProduct_tsum_finset_sum hd positive tau (definition55CanonicalIndexedComponentFamily base)
        forests tau.1 term output
    _ = _ := by
      apply Finset.sum_congr rfl
      intro forest _
      by_cases supported : actualFullyRetainedRegularGraphGate base Lambda s_le_N forest.1
      · simp only [term, ite_eq_left supported]
        rfl
      · simp only [term, ite_eq_right supported, zero_mul, tsum_zero]

/-- Arbitrary permutations of the original roots preserve the entire
all-retained regular gate. No order condition on a selected forest is used. -/
theorem actualFullyRetainedRegularGraphGate_relabel_iff
    {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (roots : Equiv.Perm (Definition510Root s))
    (rootMap : ∀ root, sigma root.1 = (roots root).1)
    (G : Finset (Definition510PossibleOverlap base)) :
    actualFullyRetainedRegularGraphGate (definition537RelabelFullOneLayerCMolecule admissible base)
        Lambda s_le_N (actualRegularGraphRelabelEquiv base admissible G) ↔
      actualFullyRetainedRegularGraphGate base Lambda s_le_N G := by
  have unions : (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N).rootedComponentUnion
        (actualRegularGraphRelabelEquiv base admissible G) =
      (definition510RootedTruncatedPenroseData base s_le_N).rootedComponentUnion G := by
    ext vertex
    have sourceMembership := (definition510RootedTruncatedPenroseData base s_le_N
      ).mem_rootedComponentUnion_iff G vertex
    have targetMembership := (definition510RootedTruncatedPenroseData
      (definition537RelabelFullOneLayerCMolecule admissible base) s_le_N
      ).mem_rootedComponentUnion_iff (actualRegularGraphRelabelEquiv base admissible G) vertex
    constructor
    · intro member
      obtain ⟨root, member⟩ := targetMembership.mp member
      obtain ⟨original, rfl⟩ := roots.surjective root
      apply sourceMembership.mpr
      exact ⟨original, (actualRegularGraphRelabel_rootVertices base admissible s_le_N roots rootMap G original) ▸ member⟩
    · intro member
      obtain ⟨root, member⟩ := sourceMembership.mp member
      apply targetMembership.mpr
      exact ⟨roots root, (actualRegularGraphRelabel_rootVertices base admissible s_le_N roots rootMap G root).symm ▸ member⟩
  unfold actualFullyRetainedRegularGraphGate
  rw [unions]
  exact and_congr (actualRegularGraphRelabel_small_iff base admissible s_le_N roots rootMap Lambda G) Iff.rfl


/-- The actual all-retained graph weight is covariant on input volume,
using the existing BODY and owned possible-overlap event identities. -/
theorem ae_actualFullyRetainedRegularGraphWeight_relabel
    {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (roots : Equiv.Perm (Definition510Root s))
    (rootMap : ∀ root, sigma root.1 = (roots root).1) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualFullyRetainedRegularGraphWeight base hd positive Lambda Gamma tau s_le_N
          (fun label => initial (admissible.toParticleLabelPerm label)) =
        actualFullyRetainedRegularGraphWeight (definition537RelabelFullOneLayerCMolecule admissible base)
          hd positive Lambda Gamma tau s_le_N initial := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_relabel hd positive Lambda Gamma,
    ae_possibleOverlapInteraction_relabel hd positive Lambda Gamma] with initial bodies events
  have body : actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau
      (fun label => initial (admissible.toParticleLabelPerm label)) =
      actualCanonicalComponentIndicatorProduct (definition537RelabelFullOneLayerCMolecule admissible base)
        hd positive Lambda Gamma tau initial := by
    unfold actualCanonicalComponentIndicatorProduct
    apply Finset.prod_congr rfl
    intro index _
    have component : (definition55CanonicalIndexedComponentFamily
        (definition537RelabelFullOneLayerCMolecule admissible base)).component index =
        definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
          ((definition55CanonicalIndexedComponentFamily base).component index) :=
      canonicalComponentMolecule_relabel admissible base _
    rw [component]
    exact congrArg (fun event : Prop => if event then (1 : ℝ) else 0)
      (propext (bodies admissible.toParticleLabelPerm ell
        ((definition55CanonicalIndexedComponentFamily base).component index) tau.1).symm)
  unfold actualFullyRetainedRegularGraphWeight
  rw [body]
  congr 1
  apply Finset.sum_equiv (actualRegularGraphRelabelEquiv base admissible)
  · intro G
    simp only [definition510PossibleOverlapSet, Finset.mem_powerset, Finset.subset_univ]
  · intro G _
    have gate := actualFullyRetainedRegularGraphGate_relabel_iff base Lambda s_le_N admissible roots rootMap G
    by_cases supported : actualFullyRetainedRegularGraphGate base Lambda s_le_N G
    · rw [ite_eq_left supported, ite_eq_left (gate.mpr supported)]
      change (-1 : ℝ) ^ G.card * _ =
        (-1 : ℝ) ^ (G.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding).card *
          ∏ overlap ∈ G.map (definition510PossibleOverlapRelabelEquiv admissible base).toEmbedding,
            definition57PropositionIndicator (PossibleOverlapInteraction
              (definition537RelabelFullOneLayerCMolecule admissible base)
              hd positive Lambda Gamma tau.1 overlap initial)
      rw [Finset.card_map, Finset.prod_map]
      congr 1
      apply Finset.prod_congr rfl
      intro overlap _
      exact congrArg definition57PropositionIndicator
        (propext (events 0 ell sigma admissible base overlap tau.1))
    · rw [ite_eq_right supported, ite_eq_right (mt gate.mp supported)]

/-- One actual output conull set precedes every signed density for the
all-retained original graph operator. The existing null-image consumer
transports the weight identity; the raw fibers use the original dynamics. -/
theorem ae_actualFullyRetainedRegularGraphOperator_relabel
    {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N 0 sigma)
    (roots : Equiv.Perm (Definition510Root s))
    (rootMap : ∀ root, sigma root.1 = (roots root).1) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal
          (componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1)
          (fun initial => actualFullyRetainedRegularGraphWeight base hd positive Lambda Gamma tau s_le_N initial * density initial)
          (fun label => output (admissible.toParticleLabelPerm label)) =
        phaseFiberSumReal
          (componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily
            (definition537RelabelFullOneLayerCMolecule admissible base)) tau.1)
          (fun initial => actualFullyRetainedRegularGraphWeight (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau s_le_N initial *
              density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let source := componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1
  let target := componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily
    (definition537RelabelFullOneLayerCMolecule admissible base)) tau.1
  let P := particleRelabelEquiv (d := d) admissible.toParticleLabelPerm
  let first := actualFullyRetainedRegularGraphWeight base hd positive Lambda Gamma tau s_le_N
  let second := actualFullyRetainedRegularGraphWeight (definition537RelabelFullOneLayerCMolecule admissible base)
    hd positive Lambda Gamma tau s_le_N
  have weights : ∀ᵐ initial ∂volume, ∀ density : Definition51FullConfiguration d N → ℝ,
      first (P initial) * density initial = second initial * density initial := by
    filter_upwards [ae_actualFullyRetainedRegularGraphWeight_relabel base hd positive Lambda Gamma tau
      s_le_N admissible roots rootMap] with initial equal
    intro density
    exact congrArg (fun value => value * density initial) equal
  have transferred := ae_phaseFiberSumReal_comp_congr_of_null_images target
    (volume_componentGeometricProduct_image_eq_zero hd positive tau
      (definition55CanonicalIndexedComponentFamily (definition537RelabelFullOneLayerCMolecule admissible base)) tau.1)
    (fun density initial => first (P initial) * density initial)
    (fun density initial => second initial * density initial) weights
  filter_upwards [transferred] with output read
  intro density
  have flows (initial : Definition51FullConfiguration d N) : source (P initial) = P (target initial) :=
    actualRegularComponentProduct_relabel base admissible hd positive tau tau.1 initial
  let fiber : {initial // target initial = output} ≃ {initial // source initial = P output} :=
    P.subtypeEquiv (p := fun initial => target initial = output)
      (q := fun initial => source initial = P output) (fun initial => by
        rw [flows initial]
        exact P.injective.eq_iff.symm)
  have reindex := fiber.tsum_eq (fun initial => first initial.1 * density initial.1)
  have congruent := read (fun _ => 1) (fun initial => density (P initial))
  simp only [one_mul] at congruent
  exact reindex.symm.trans congruent

section SourceReadback

variable {parameters : Definition57Parameters}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

private theorem retained_line_iff_rooted
    (line : split.source.2.2.1.data.incidence.Line) :
    line ∈ split.trace.targetRetainedLines s_le_N ↔
      (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfLine
          (retainedBaseOriginal split).1.wellFormed.lineEndWellFormed
          (split.trace.chain.lineToStartEquiv line) ∈
        (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
          ).rootedComponentUnion split.source.2.1.1 := by
  calc
    _ ↔ definition57ExactClusterOfLine split.source.2.2.1 line ∈
        split.trace.targetRetainedDeletedClusters s_le_N := by
      rw [split.trace.mem_targetRetainedLines_iff, split.trace.mem_targetRetainedDeletedClusters_iff,
        definition57ExactComponentOfCluster_clusterOfLine]
    _ ↔ _ := by
      rw [split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion,
        split.trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine]

private theorem retained_labels_subset :
    split.realization.retained.labels.labelSet ⊆ Finset.Icc 1 N := by
  intro label member
  obtain ⟨line, _retained, equal⟩ := (split.realization.mem_retainedLabelSet_iff label).mp member
  have target : label ∈ split.source.2.2.1.labels.labelSet :=
    (split.source.2.2.1.labels.mem_labelSet label).mpr ⟨line, equal⟩
  rwa [split.trace.target_labelSet_eq_full] at target

private theorem rooted_union_eq_univ_iff_labels :
    (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
      ).rootedComponentUnion split.source.2.1.1 = Finset.univ ↔
      split.realization.retained.labels.labelSet = Finset.Icc 1 N := by
  constructor
  · intro all
    apply Finset.Subset.antisymm (retained_labels_subset s_le_N split)
    intro label member
    have targetMember : label ∈ split.source.2.2.1.labels.labelSet := by
      rwa [split.trace.target_labelSet_eq_full]
    obtain ⟨line, rfl⟩ := (split.source.2.2.1.labels.mem_labelSet label).mp targetMember
    apply (split.realization.mem_retainedLabelSet_iff _).mpr
    refine ⟨line, (retained_line_iff_rooted s_le_N split line).mpr ?_, rfl⟩
    rw [all]
    exact Finset.mem_univ _
  · intro labels
    apply Finset.eq_univ_iff_forall.mpr
    intro cluster
    obtain ⟨line, owner⟩ := (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfLine_surjective
      (retainedBaseOriginal split).1.wellFormed.linePathWellFormed cluster
    let targetLine := split.trace.chain.lineToStartEquiv.symm line
    have targetMember : split.source.2.2.1.labels targetLine ∈ Finset.Icc 1 N := by
      rw [← split.trace.target_labelSet_eq_full]
      exact (split.source.2.2.1.labels.mem_labelSet _).mpr ⟨targetLine, rfl⟩
    have retainedMember : split.source.2.2.1.labels targetLine ∈
        split.realization.retained.labels.labelSet := labels.symm ▸ targetMember
    obtain ⟨other, retained, equal⟩ := (split.realization.mem_retainedLabelSet_iff _).mp retainedMember
    have same : other = targetLine := split.source.2.2.1.labels.injective equal
    have rooted := (retained_line_iff_rooted s_le_N split targetLine).mp (same ▸ retained)
    simpa only [targetLine, Equiv.apply_symm_apply, owner] using rooted

private theorem retained_count_iff_labels :
    split.realization.retainedWithExternalRoots.data.incidence.particleLineNumber = N ↔
      split.realization.retained.labels.labelSet = Finset.Icc 1 N := by
  rw [split.realization.retainedWithExternalRoots_data_incidence]
  constructor
  · intro count
    apply Finset.eq_of_subset_of_card_le (retained_labels_subset s_le_N split)
    simpa only [LineLabeling.card_labelSet, Nat.card_Icc, Nat.add_sub_cancel]
      using Nat.le_of_eq count.symm
  · intro labels
    have sizes := congrArg Finset.card labels
    simpa only [LineLabeling.card_labelSet, Nat.card_Icc, Nat.add_sub_cancel] using sizes

/-- On the actual source trace, the extra graph condition says exactly that
the original physical retained molecule has all N particles. The regular
condition remains the original physical Definition-5.7 predicate. -/
theorem actualFullyRetainedRegularGraphGate_iff_originalRetained :
    actualFullyRetainedRegularGraphGate (retainedBaseOriginal split) parameters.Lambda
        s_le_N split.source.2.1.1 ↔
      Definition57PhysicalExactIsFRepresentative parameters ell s
          split.realization.retainedWithExternalRoots ∧
        split.realization.retainedWithExternalRoots.data.incidence.particleLineNumber = N := by
  exact and_congr (sourceRootComponentsSmall_iff_retainedRegular split)
    ((rooted_union_eq_univ_iff_labels s_le_N split).trans
      (retained_count_iff_labels s_le_N split).symm)

end SourceReadback

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
