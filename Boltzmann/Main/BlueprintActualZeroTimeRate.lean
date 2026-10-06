module

public import Boltzmann.Main.ZeroTimeInitialSeriesBoundary
public import Boltzmann.Main.BlueprintActualZeroTimeForestSource
public import Boltzmann.Main.Proposition518Equation579ClassicalInitialDensityCumulantConsumer
public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate
public import Boltzmann.HardSphere.Section5ActualInitialGainCumulantBound
public import Boltzmann.HardSphere.Equation571InitialGainLinkForest
public import Boltzmann.Estimates.Proposition518Equation579SelectedForestLocalMass
public import Boltzmann.Estimates.Proposition518Equation579WeightedOuterLogSqAbsorption
public import Boltzmann.Estimates.Proposition518InitialCapRange
public import Boltzmann.Molecule.Proposition325ParameterConstruction

/-!
# The actual initial-series rate needed by I4

The source is the normalized initial factorial correlation and its already
constructed coherent cumulant. Every isolated initial vertex contributes
one original gain, and every original edge retains its near/far factor.
The finite expansion below integrates close factors with the existing
ranked-forest theorem. No pointwise flow matching or Chapter 5 estimate is
introduced as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Estimates Boltzmann.Combinatorics Boltzmann.Kinetic
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.HardSphere.Section5InitialGainForestWeight
open scoped ENNReal NNReal BigOperators

noncomputable section

private instance zeroForestFintype (H : Finset ℕ) : Fintype (Equation571InitialGainForest H) :=
  Fintype.ofFinite _

private def zeroClose {d : ℕ} (epsilon : ℝ) (left right : PhasePoint d) : ℝ≥0∞ :=
  if dist left.1 right.1 ≤ epsilon then 1 else 0

private def zeroTensor {d : ℕ} {Vertex : Type*} [Fintype Vertex]
    (f : PhasePoint d → ℝ≥0∞) (z : Vertex → PhasePoint d) : ℝ≥0∞ :=
  ∏ vertex, f (z vertex)

private def zeroSelectedClose {d : ℕ} {Vertex Edge : Type*} [Fintype Vertex]
    (f : PhasePoint d → ℝ≥0∞) (parent child : Edge → Vertex)
    (epsilon : ℝ) (selected : Finset Edge) (z : Vertex → PhasePoint d) : ℝ≥0∞ :=
  zeroTensor f z * ∏ edge ∈ selected, zeroClose epsilon (z (parent edge)) (z (child edge))

private theorem zeroSelectedClose_measurable
    {d : ℕ} {Vertex Edge : Type*} [Fintype Vertex]
    {f : PhasePoint d → ℝ≥0∞} (measurable : Measurable f)
    (parent child : Edge → Vertex) (epsilon : ℝ) (selected : Finset Edge) :
    Measurable (zeroSelectedClose f parent child epsilon selected) := by
  unfold zeroSelectedClose zeroTensor zeroClose
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun vertex _ => measurable.comp (measurable_pi_apply vertex)
  · apply Finset.measurable_prod
    intro edge _
    apply Measurable.ite
    · exact measurableSet_le
        ((measurable_fst.comp (measurable_pi_apply (parent edge))).dist
          (measurable_fst.comp (measurable_pi_apply (child edge)))) measurable_const
    · exact measurable_const
    · exact measurable_const

private theorem zeroSelectedClose_lintegral_le
    {d : ℕ} {Vertex Edge : Type*} [Fintype Vertex]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : PhasePoint d → ℝ≥0∞} (measurable : Measurable f)
    (mass : (∫⁻ phase, f phase) = 1) {rho : ℝ≥0∞}
    (spatial : AESpatialDensityBound f rho) (dimension : 0 < d)
    (rank : Vertex → ℕ) (parent child : Edge → Vertex)
    (increasing : ∀ edge, rank (parent edge) < rank (child edge))
    (childInjective : Function.Injective child) (epsilon : ℝ) (selected : Finset Edge) :
    (∫⁻ z, zeroSelectedClose f parent child epsilon selected z) ≤
      (rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d)) ^ selected.card := by
  let selectedParent : selected → Vertex := fun edge => parent edge.1
  let selectedChild : selected → Vertex := fun edge => child edge.1
  have result := lintegral_rankedForestCloseIntegrand_le measurable mass spatial dimension
    rank selectedParent selectedChild (fun edge => increasing edge.1)
    (fun first second equal => Subtype.ext (childInjective equal)) epsilon
  have read : zeroSelectedClose f parent child epsilon selected =
      equation579RankedForestCloseIntegrand f selectedParent selectedChild epsilon Finset.univ := by
    funext z
    change (∏ vertex, f (z vertex)) *
        (∏ edge ∈ selected, zeroClose epsilon (z (parent edge)) (z (child edge))) =
      (∏ vertex, f (z vertex)) *
        (∏ edge : selected, zeroClose epsilon (z (parent edge.1)) (z (child edge.1)))
    exact congrArg (fun value : ℝ≥0∞ => (∏ vertex, f (z vertex)) * value)
      (Finset.prod_subtype selected (fun _ => Iff.rfl)
        (fun edge : Edge => zeroClose epsilon (z (parent edge)) (z (child edge))))
  simpa only [← read, Fintype.card_coe] using result

private theorem zeroRankedNearFar_lintegral_le
    {d : ℕ} {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    [DecidableEq Vertex] [DecidableEq Edge]
    {f : PhasePoint d → ℝ≥0∞} (measurable : Measurable f)
    (mass : (∫⁻ phase, f phase) = 1) {rho : ℝ≥0∞}
    (spatial : AESpatialDensityBound f rho) (dimension : 0 < d)
    (rank : Vertex → ℕ) (parent child : Edge → Vertex)
    (increasing : ∀ edge, rank (parent edge) < rank (child edge))
    (childInjective : Function.Injective child) (epsilon : ℝ) (far : ℝ≥0∞) :
    (∫⁻ z, zeroTensor f z *
      ∏ edge, (zeroClose epsilon (z (parent edge)) (z (child edge)) + far)) ≤
      (rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) + far) ^
        Fintype.card Edge := by
  let edges : Finset Edge := Finset.univ
  let localMass := rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d)
  have expansion (z : Vertex → PhasePoint d) :
      zeroTensor f z * ∏ edge, (zeroClose epsilon (z (parent edge)) (z (child edge)) + far) =
        ∑ selected ∈ edges.powerset,
          far ^ (edges \ selected).card * zeroSelectedClose f parent child epsilon selected z := by
    rw [Finset.prod_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro selected _
    rw [Finset.prod_const]
    unfold zeroSelectedClose
    ac_rfl
  calc
    _ = ∑ selected ∈ edges.powerset,
        far ^ (edges \ selected).card * ∫⁻ z, zeroSelectedClose f parent child epsilon selected z := by
      simp_rw [expansion]
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro selected _
        exact lintegral_const_mul _ (zeroSelectedClose_measurable measurable parent child epsilon selected)
      · intro selected _
        exact measurable_const.mul (zeroSelectedClose_measurable measurable parent child epsilon selected)
    _ ≤ ∑ selected ∈ edges.powerset,
        far ^ (edges \ selected).card * localMass ^ selected.card := by
      apply Finset.sum_le_sum
      intro selected _
      exact mul_le_mul' le_rfl
        (zeroSelectedClose_lintegral_le measurable mass spatial dimension rank parent child
          increasing childInjective epsilon selected)
    _ = (localMass + far) ^ Fintype.card Edge := by
      have polynomial := Finset.prod_add (fun _ : Edge => localMass) (fun _ => far) edges
      have expanded : (localMass + far) ^ Fintype.card Edge =
          ∑ selected ∈ edges.powerset, localMass ^ selected.card * far ^ (edges \ selected).card := by
        simpa only [Finset.prod_const, edges, Finset.card_univ] using polynomial
      rw [expanded]
      apply Finset.sum_congr rfl
      intro selected _
      exact mul_comm _ _

private theorem zeroInitialLink_le_near_add_far
    {d : ℕ} {epsilon : ℝ} (_positive : 0 < epsilon)
    (boundary : InitialLinkBoundaryConvention) (left right : PhasePoint d) :
    ENNReal.ofReal (initialLinkDistanceFactor boundary d epsilon (dist left.1 right.1)) ≤
      zeroClose epsilon left right + ENNReal.ofReal (initialLinkFarFactor d epsilon) := by
  rcases initialLinkDistanceFactor_satisfies_printed_relation boundary d epsilon
    (dist left.1 right.1) with ⟨near, equal⟩ | ⟨_, equal⟩
  · rw [equal, ENNReal.ofReal_one, zeroClose, ite_eq_left near]
    exact le_add_right le_rfl
  · rw [equal]
    exact le_add_left le_rfl

private theorem zeroInitialGainForest_lintegral_le
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 0 < d)
    {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (f0 : OneParticleProbabilityDensity d) {rho : ℝ≥0∞}
    (spatial : AESpatialDensityBound (fun phase => f0 phase) rho)
    {H : Finset ℕ} (forest : Equation571InitialGainForest H)
    (vertices : Equation571InitialVertex H ↪ Vertex)
    (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    (∫⁻ z : Vertex → PhasePoint d,
      zeroTensor (fun phase => f0 phase) z *
        ENNReal.ofReal (initialGainForestWeight forest epsilon boundary (fun vertex => z (vertices vertex)))) ≤
      ENNReal.ofReal (initialLinkFarFactor d epsilon) ^ forest.gainSet.card *
        (rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) +
          ENNReal.ofReal (initialLinkFarFactor d epsilon)) ^ forest.pairs.card := by
  let certificate := FiniteUndirectedMultigraph.rankedForestCertificateOfForest
    (equation571InitialPairGraph forest.pairs) forest.forest
  let rank : Vertex → ℕ := Function.extend vertices certificate.rank (fun _ => 0)
  let parent : forest.Edge → Vertex := fun edge => vertices (certificate.edgeParent edge)
  let child : forest.Edge → Vertex := fun edge => vertices (certificate.edgeChild edge)
  have increasing (edge : forest.Edge) : rank (parent edge) < rank (child edge) := by
    simpa only [rank, parent, child, vertices.injective.extend_apply] using certificate.rank_decreases edge
  have childInjective : Function.Injective child := vertices.injective.comp certificate.edgeChild_injective
  have separation (z : Vertex → PhasePoint d) (edge : forest.Edge) :
      Section5Equation588.literalInitialForestDistance (fun vertex => z (vertices vertex)) edge.1 =
        dist (z (parent edge)).1 (z (child edge)).1 := by
    have endpoints := certificate.connects edge
    change edge.1 = Sym2.mk (certificate.edgeParent edge) (certificate.edgeChild edge) at endpoints
    rw [endpoints]
    rfl
  have pointwise (z : Vertex → PhasePoint d) :
      ENNReal.ofReal (initialGainForestWeight forest epsilon boundary (fun vertex => z (vertices vertex))) ≤
        ENNReal.ofReal (initialLinkFarFactor d epsilon) ^ forest.gainSet.card *
          ∏ edge : forest.Edge,
            (zeroClose epsilon (z (parent edge)) (z (child edge)) +
              ENNReal.ofReal (initialLinkFarFactor d epsilon)) := by
    rw [initialGainForestWeight, ENNReal.ofReal_mul (pow_nonneg (initialLinkFarFactor_pos positive).le _),
      ENNReal.ofReal_pow (initialLinkFarFactor_pos positive).le,
      ENNReal.ofReal_prod_of_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le)]
    apply mul_le_mul' le_rfl
    apply Finset.prod_le_prod
    intro edge _
    rw [separation]
    exact zeroInitialLink_le_near_add_far positive (boundary edge) _ _
  calc
    _ ≤ ∫⁻ z : Vertex → PhasePoint d,
        ENNReal.ofReal (initialLinkFarFactor d epsilon) ^ forest.gainSet.card *
          (zeroTensor (fun phase => f0 phase) z * ∏ edge : forest.Edge,
            (zeroClose epsilon (z (parent edge)) (z (child edge)) +
              ENNReal.ofReal (initialLinkFarFactor d epsilon))) := by
      apply lintegral_mono
      intro z
      simpa only [mul_assoc, mul_left_comm] using mul_le_mul' le_rfl (pointwise z)
    _ = ENNReal.ofReal (initialLinkFarFactor d epsilon) ^ forest.gainSet.card *
        ∫⁻ z : Vertex → PhasePoint d,
          zeroTensor (fun phase => f0 phase) z * ∏ edge : forest.Edge,
            (zeroClose epsilon (z (parent edge)) (z (child edge)) +
              ENNReal.ofReal (initialLinkFarFactor d epsilon)) := by
      apply lintegral_const_mul''
      apply Measurable.aemeasurable
      have measurable := f0.measurable_toFun
      unfold zeroTensor
      apply Measurable.mul
      · exact Finset.measurable_prod _ fun vertex _ => measurable.comp (measurable_pi_apply vertex)
      · apply Finset.measurable_prod
        intro edge _
        apply Measurable.add _ measurable_const
        unfold zeroClose
        apply Measurable.ite
        · exact measurableSet_le
            ((measurable_fst.comp (measurable_pi_apply (parent edge))).dist
              (measurable_fst.comp (measurable_pi_apply (child edge)))) measurable_const
        · exact measurable_const
        · exact measurable_const
    _ ≤ _ := by
      have integrated := zeroRankedNearFar_lintegral_le f0.measurable_toFun f0.lintegral_eq_one
        spatial dimension rank parent child increasing childInjective epsilon
        (ENNReal.ofReal (initialLinkFarFactor d epsilon))
      simpa only [Fintype.card_coe] using mul_le_mul' le_rfl integrated

private theorem zeroPowersetPolynomial {Vertex : Type*} (vertices : Finset Vertex) (weight : ℝ≥0∞) :
    (∑ selected ∈ vertices.powerset, weight ^ selected.card) = (1 + weight) ^ vertices.card := by
  have expansion : (1 + weight) ^ vertices.card =
      ∑ selected ∈ vertices.powerset, weight ^ selected.card := by
    simpa only [Finset.prod_const] using
      (Finset.prod_one_add (f := fun _ : Vertex => weight) vertices)
  exact expansion.symm

private theorem zeroNonemptyPowersetPolynomial_le
    {Vertex : Type*} [DecidableEq Vertex] (vertices : Finset Vertex) (weight : ℝ≥0∞) :
    (∑ selected ∈ vertices.powerset, if selected.Nonempty then weight ^ selected.card else 0) ≤
      (vertices.card : ℝ≥0∞) * weight * (1 + weight) ^ vertices.card := by
  induction vertices using Finset.induction_on with
  | empty => simp
  | @insert vertex vertices absent induction =>
    have insertPart :
        (∑ selected ∈ vertices.powerset,
          if (insert vertex selected).Nonempty then weight ^ (insert vertex selected).card else 0) =
        weight * (1 + weight) ^ vertices.card := by
      rw [← zeroPowersetPolynomial vertices weight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro selected included
      have notSelected : vertex ∉ selected :=
        fun member => absent ((Finset.mem_powerset.mp included) member)
      rw [ite_eq_left (Finset.insert_nonempty _ _), Finset.card_insert_of_notMem notSelected, pow_succ]
      exact mul_comm _ _
    rw [Finset.sum_powerset_insert absent, insertPart, Finset.card_insert_of_notMem absent]
    calc
      _ ≤ (vertices.card : ℝ≥0∞) * weight * (1 + weight) ^ vertices.card +
          weight * (1 + weight) ^ vertices.card := add_le_add induction le_rfl
      _ = ((vertices.card + 1 : ℕ) : ℝ≥0∞) * weight * (1 + weight) ^ vertices.card := by
        push_cast
        ring
      _ ≤ _ := by
        apply mul_le_mul' le_rfl
        exact pow_le_pow_right' (by simp : (1 : ℝ≥0∞) ≤ 1 + weight) (Nat.le_succ _)

private def zeroForestLabelPairs {H : Finset ℕ} (forest : Equation571InitialGainForest H) :
    Finset (Sym2 ℕ) := forest.pairs.image (Sym2.map Subtype.val)

private theorem zeroForestGain_subset {H : Finset ℕ} (forest : Equation571InitialGainForest H) :
    forest.gainSet ⊆ H := by
  intro label member
  exact ((forest.mem_gainSet_iff label).mp member).1

private theorem zeroForestLabelPairs_card {H : Finset ℕ} (forest : Equation571InitialGainForest H) :
    (zeroForestLabelPairs forest).card = forest.pairs.card :=
  Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

private theorem zeroForestSupport_read {H : Finset ℕ} (forest : Equation571InitialGainForest H) :
    H = forest.gainSet ∪ (zeroForestLabelPairs forest).biUnion Sym2.toFinset := by
  classical
  have incident (label : ℕ) :
      label ∈ (zeroForestLabelPairs forest).biUnion Sym2.toFinset ↔
        ∃ edge : forest.Edge, label ∈ Sym2.map Subtype.val edge.1 := by
    simp only [zeroForestLabelPairs, Finset.mem_biUnion, Finset.mem_image, Sym2.mem_toFinset]
    constructor
    · rintro ⟨pair, ⟨original, belongs, naming⟩, member⟩
      exact ⟨⟨original, belongs⟩, naming.symm ▸ member⟩
    · rintro ⟨edge, member⟩
      exact ⟨Sym2.map Subtype.val edge.1, ⟨edge.1, edge.2, rfl⟩, member⟩
  ext label
  rw [Finset.mem_union, incident, forest.mem_gainSet_iff]
  constructor
  · intro member
    by_cases connected : ∃ edge : forest.Edge, label ∈ Sym2.map Subtype.val edge.1
    · exact Or.inr connected
    · exact Or.inl ⟨member, connected⟩
  · rintro (⟨member, _⟩ | ⟨edge, member⟩)
    · exact member
    · obtain ⟨vertex, _, naming⟩ := Sym2.mem_map.mp member
      exact naming ▸ vertex.2

private abbrev ZeroForestChoice (s : ℕ) :=
  Σ H : PaperLabelSubset s, Equation571InitialGainForest H.1

private def zeroForestChoiceEncoding {s : ℕ} (choice : ZeroForestChoice s) :
    (paperParticleLabelSet s).powerset × (paperParticleLabelSet s).sym2.powerset := by
  refine (⟨choice.2.gainSet, Finset.mem_powerset.mpr
    ((zeroForestGain_subset choice.2).trans (Finset.mem_powerset.mp choice.1.2))⟩,
      ⟨zeroForestLabelPairs choice.2, Finset.mem_powerset.mpr ?_⟩)
  intro pair member
  obtain ⟨original, _, naming⟩ := Finset.mem_image.mp member
  subst pair
  apply Finset.mem_sym2_iff.mpr
  intro label belongs
  obtain ⟨vertex, _, naming⟩ := Sym2.mem_map.mp belongs
  exact naming ▸ (Finset.mem_powerset.mp choice.1.2 vertex.2)

private theorem zeroForestChoiceEncoding_injective {s : ℕ} :
    Function.Injective (zeroForestChoiceEncoding (s := s)) := by
  classical
  rintro ⟨firstH, first⟩ ⟨secondH, second⟩ equal
  have gainEq : first.gainSet = second.gainSet :=
    congrArg (fun encoded => encoded.1.1) equal
  have edgeEq : zeroForestLabelPairs first = zeroForestLabelPairs second :=
    congrArg (fun encoded => encoded.2.1) equal
  have subsetEq : firstH = secondH := by
    apply Subtype.ext
    rw [zeroForestSupport_read first, zeroForestSupport_read second, gainEq, edgeEq]
  cases subsetEq
  have pairsEq : first.pairs = second.pairs :=
    Finset.image_injective (Sym2.map.injective Subtype.val_injective) edgeEq
  have forestEq : first = second := by
    cases first
    cases second
    cases pairsEq
    rfl
  cases forestEq
  rfl

private theorem zeroSym2_card_le_square (vertices : Finset ℕ) :
    vertices.sym2.card ≤ vertices.card ^ 2 := by
  let pairing : (vertices × vertices) → vertices.sym2 := fun pair =>
    ⟨s(pair.1.1, pair.2.1), Finset.mk_mem_sym2_iff.mpr ⟨pair.1.2, pair.2.2⟩⟩
  have surjective : Function.Surjective pairing := by
    intro pair
    obtain ⟨⟨left, right⟩, naming⟩ := Sym2.mk_surjective pair.1
    have typedNaming : s(left, right) = pair.1 := naming
    have mkMember : s(left, right) ∈ vertices.sym2 := by
      rw [typedNaming]
      exact pair.2
    have member : left ∈ vertices ∧ right ∈ vertices := Finset.mk_mem_sym2_iff.mp mkMember
    exact ⟨(⟨left, member.1⟩, ⟨right, member.2⟩), Subtype.ext naming⟩
  have count := Nat.card_le_card_of_surjective pairing surjective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_prod, pow_two] using count

private theorem zeroForestChoice_nonempty {s : ℕ} (choice : ZeroForestChoice s) :
    choice.1.1.Nonempty ↔ choice.2.gainSet.Nonempty ∨ (zeroForestLabelPairs choice.2).Nonempty := by
  conv_lhs => rw [zeroForestSupport_read choice.2]
  rw [Finset.union_nonempty]
  have incidentNonempty : ((zeroForestLabelPairs choice.2).biUnion Sym2.toFinset).Nonempty ↔
      (zeroForestLabelPairs choice.2).Nonempty := by
    rw [Finset.biUnion_nonempty]
    constructor
    · rintro ⟨pair, member, _⟩
      exact ⟨pair, member⟩
    · rintro ⟨pair, member⟩
      obtain ⟨⟨left, right⟩, naming⟩ := Sym2.mk_surjective pair
      refine ⟨pair, member, ⟨left, ?_⟩⟩
      rw [← naming, Sym2.mem_toFinset]
      simp
  rw [incidentNonempty]

private theorem zeroForestChoices_weighted_le (s : ℕ) (gain edge : ℝ≥0∞) :
    (∑ choice : ZeroForestChoice s,
      if choice.1.1.Nonempty then gain ^ choice.2.gainSet.card * edge ^ choice.2.pairs.card else 0) ≤
      (1 + edge) ^ (s ^ 2) *
        ((s : ℝ≥0∞) * gain * (1 + gain) ^ s + ((s ^ 2 : ℕ) : ℝ≥0∞) * edge) := by
  classical
  let labels := paperParticleLabelSet s
  let targetWeight : labels.powerset × labels.sym2.powerset → ℝ≥0∞ := fun target =>
    if target.1.1.Nonempty ∨ target.2.1.Nonempty then
      gain ^ target.1.1.card * edge ^ target.2.1.card else 0
  have read (choice : ZeroForestChoice s) :
      targetWeight (zeroForestChoiceEncoding choice) =
        if choice.1.1.Nonempty then gain ^ choice.2.gainSet.card * edge ^ choice.2.pairs.card else 0 := by
    change (if choice.2.gainSet.Nonempty ∨ (zeroForestLabelPairs choice.2).Nonempty then
      gain ^ choice.2.gainSet.card * edge ^ (zeroForestLabelPairs choice.2).card else 0) = _
    simp only [zeroForestLabelPairs_card, ← zeroForestChoice_nonempty]
  have injectiveBound :
      (∑ choice : ZeroForestChoice s, targetWeight (zeroForestChoiceEncoding choice)) ≤
        ∑ target : labels.powerset × labels.sym2.powerset, targetWeight target := by
    rw [← Finset.sum_image zeroForestChoiceEncoding_injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (bot_le : (0 : ℝ≥0∞) ≤ _))
  let gainWeight : labels.powerset → ℝ≥0∞ := fun selected =>
    if selected.1.Nonempty then gain ^ selected.1.card else 0
  let edgeWeight : labels.sym2.powerset → ℝ≥0∞ := fun selected => edge ^ selected.1.card
  let nonemptyEdgeWeight : labels.sym2.powerset → ℝ≥0∞ := fun selected =>
    if selected.1.Nonempty then edge ^ selected.1.card else 0
  let emptyGainWeight : labels.powerset → ℝ≥0∞ := fun selected =>
    if selected.1 = ∅ then 1 else 0
  have pointwise (target : labels.powerset × labels.sym2.powerset) :
      targetWeight target ≤ gainWeight target.1 * edgeWeight target.2 +
        emptyGainWeight target.1 * nonemptyEdgeWeight target.2 := by
    by_cases hasGain : target.1.1.Nonempty
    · simp only [targetWeight, hasGain, true_or, ite_true, gainWeight, edgeWeight]
      exact le_add_right le_rfl
    · have empty : target.1.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hasGain
      simp only [targetWeight, empty, Finset.not_nonempty_empty, false_or,
        Finset.card_empty, pow_zero, one_mul, gainWeight, ite_false, emptyGainWeight,
        ite_true, nonemptyEdgeWeight, zero_mul, zero_add]
      exact le_rfl
  have emptySum : (∑ selected, emptyGainWeight selected) = 1 := by
    let empty : labels.powerset := ⟨∅, by simp⟩
    have equivalent (selected : labels.powerset) : selected.1 = ∅ ↔ selected = empty :=
      ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
    simp only [emptyGainWeight, equivalent]
    simp
  have gainSum : (∑ selected, gainWeight selected) ≤
      (labels.card : ℝ≥0∞) * gain * (1 + gain) ^ labels.card := by
    change (∑ selected : labels.powerset,
      if selected.1.Nonempty then gain ^ selected.1.card else 0) ≤ _
    have readSum : (∑ selected : labels.powerset,
        if selected.1.Nonempty then gain ^ selected.1.card else 0) =
        ∑ selected ∈ labels.powerset, if selected.Nonempty then gain ^ selected.card else 0 :=
      (Finset.sum_subtype labels.powerset (fun _ => Iff.rfl)
        (fun selected : Finset ℕ => if selected.Nonempty then gain ^ selected.card else 0)).symm
    rw [readSum]
    exact zeroNonemptyPowersetPolynomial_le labels gain
  have edgeSum : (∑ selected, edgeWeight selected) = (1 + edge) ^ labels.sym2.card := by
    change (∑ selected : labels.sym2.powerset, edge ^ selected.1.card) = _
    have readSum : (∑ selected : labels.sym2.powerset, edge ^ selected.1.card) =
        ∑ selected ∈ labels.sym2.powerset, edge ^ selected.card :=
      (Finset.sum_subtype labels.sym2.powerset (fun _ => Iff.rfl)
        (fun selected : Finset (Sym2 ℕ) => edge ^ selected.card)).symm
    rw [readSum]
    exact zeroPowersetPolynomial labels.sym2 edge
  have nonemptyEdgeSum : (∑ selected, nonemptyEdgeWeight selected) ≤
      (labels.sym2.card : ℝ≥0∞) * edge * (1 + edge) ^ labels.sym2.card := by
    change (∑ selected : labels.sym2.powerset,
      if selected.1.Nonempty then edge ^ selected.1.card else 0) ≤ _
    have readSum : (∑ selected : labels.sym2.powerset,
        if selected.1.Nonempty then edge ^ selected.1.card else 0) =
        ∑ selected ∈ labels.sym2.powerset, if selected.Nonempty then edge ^ selected.card else 0 :=
      (Finset.sum_subtype labels.sym2.powerset (fun _ => Iff.rfl)
        (fun selected : Finset (Sym2 ℕ) => if selected.Nonempty then edge ^ selected.card else 0)).symm
    rw [readSum]
    exact zeroNonemptyPowersetPolynomial_le labels.sym2 edge
  have labelCard : labels.card = s := by simp [labels, paperParticleLabelSet]
  have edgeCard : labels.sym2.card ≤ s ^ 2 := by
    simpa only [labelCard] using zeroSym2_card_le_square labels
  calc
    _ = ∑ choice : ZeroForestChoice s, targetWeight (zeroForestChoiceEncoding choice) := by
      apply Finset.sum_congr rfl
      intro choice _
      exact (read choice).symm
    _ ≤ ∑ target : labels.powerset × labels.sym2.powerset, targetWeight target := injectiveBound
    _ ≤ ∑ target : labels.powerset × labels.sym2.powerset,
        (gainWeight target.1 * edgeWeight target.2 + emptyGainWeight target.1 * nonemptyEdgeWeight target.2) :=
      Finset.sum_le_sum (fun target _ => pointwise target)
    _ = (∑ selected, gainWeight selected) * (∑ selected, edgeWeight selected) +
        (∑ selected, emptyGainWeight selected) * (∑ selected, nonemptyEdgeWeight selected) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ ((labels.card : ℝ≥0∞) * gain * (1 + gain) ^ labels.card) *
          (1 + edge) ^ labels.sym2.card +
        (labels.sym2.card : ℝ≥0∞) * edge * (1 + edge) ^ labels.sym2.card := by
      rw [emptySum, one_mul, edgeSum]
      exact add_le_add (mul_le_mul' gainSum le_rfl) nonemptyEdgeSum
    _ = (1 + edge) ^ labels.sym2.card *
        ((s : ℝ≥0∞) * gain * (1 + gain) ^ s + (labels.sym2.card : ℝ≥0∞) * edge) := by
      rw [labelCard]
      ring
    _ ≤ _ := by
      apply mul_le_mul'
      · exact pow_le_pow_right' (by simp : (1 : ℝ≥0∞) ≤ 1 + edge) edgeCard
      · exact add_le_add le_rfl (mul_le_mul' (Nat.cast_le.mpr edgeCard) le_rfl)

private def zeroSubsetEmbedding {s : ℕ} (H : PaperLabelSubset s) :
    Equation571InitialVertex H.1 ↪ Equation571InitialVertex (paperParticleLabelSet s) where
  toFun vertex := ⟨vertex.1, (Finset.mem_powerset.mp H.2) vertex.2⟩
  inj' := by
    intro first second equal
    apply Subtype.ext
    exact congrArg (fun vertex : Equation571InitialVertex (paperParticleLabelSet s) => vertex.1) equal

private def zeroGlobalForestInput {d s : ℕ} (f0 : OneParticleProbabilityDensity d)
    (epsilon : ℝ) (choice : ZeroForestChoice s)
    (z : LabelConfiguration d (paperParticleLabelSet s)) : ℝ≥0∞ :=
  zeroTensor (fun phase => f0 phase) z *
    ENNReal.ofReal (initialGainForestWeight choice.2 epsilon (fun _ => .near)
      (fun vertex => z (zeroSubsetEmbedding choice.1 vertex)))

private theorem zeroGlobalForestInput_measurable {d s : ℕ} (f0 : OneParticleProbabilityDensity d)
    (epsilon : ℝ) (choice : ZeroForestChoice s) :
    Measurable (zeroGlobalForestInput f0 epsilon choice) := by
  unfold zeroGlobalForestInput zeroTensor initialGainForestWeight
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun vertex _ =>
      f0.measurable_toFun.comp (measurable_pi_apply vertex)
  · apply Measurable.ennreal_ofReal
    apply measurable_const.mul
    apply Finset.measurable_prod
    intro edge _
    apply (measurable_initialLinkDistanceFactor .near d epsilon).comp
    obtain ⟨⟨left, right⟩, endpoints⟩ := Sym2.mk_surjective edge.1
    rw [← endpoints]
    change Measurable (fun z : LabelConfiguration d (paperParticleLabelSet s) =>
      dist (z (zeroSubsetEmbedding choice.1 left)).1 (z (zeroSubsetEmbedding choice.1 right)).1)
    exact (measurable_pi_apply _).fst.dist (measurable_pi_apply _).fst

private theorem zeroForestMajorant_lintegral_le_weightedPolynomial
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 0 < d)
    (f0 : OneParticleProbabilityDensity d) {rho : ℝ≥0∞}
    (spatial : AESpatialDensityBound (fun phase => f0 phase) rho) (s : ℕ) :
    (∫⁻ z : LabelConfiguration d (paperParticleLabelSet s),
      BlueprintActualZeroTimeForestSource.actualZeroTimeForestMajorant epsilon f0 s z) ≤
      (1 + (rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) +
          ENNReal.ofReal (initialLinkFarFactor d epsilon))) ^ (s ^ 2) *
        ((s : ℝ≥0∞) * ENNReal.ofReal (initialLinkFarFactor d epsilon) *
            (1 + ENNReal.ofReal (initialLinkFarFactor d epsilon)) ^ s +
          ((s ^ 2 : ℕ) : ℝ≥0∞) *
            (rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) +
              ENNReal.ofReal (initialLinkFarFactor d epsilon))) := by
  let input (choice : ZeroForestChoice s)
      (z : LabelConfiguration d (paperParticleLabelSet s)) : ℝ≥0∞ :=
    if choice.1.1.Nonempty then zeroGlobalForestInput f0 epsilon choice z else 0
  have measurable (choice : ZeroForestChoice s) : Measurable (input choice) := by
    unfold input
    split_ifs
    · exact zeroGlobalForestInput_measurable f0 epsilon choice
    · exact measurable_const
  have expansion (z : LabelConfiguration d (paperParticleLabelSet s)) :
      BlueprintActualZeroTimeForestSource.actualZeroTimeForestMajorant epsilon f0 s z =
        ∑ choice : ZeroForestChoice s, input choice z := by
    unfold BlueprintActualZeroTimeForestSource.actualZeroTimeForestMajorant
    rw [Fintype.sum_sigma]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro H _
    by_cases nonempty : H.1.Nonempty
    · simp only [nonempty, ite_true, input, zeroGlobalForestInput, zeroTensor]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro forest _
      rfl
    · simp only [nonempty, ite_false, input, mul_zero, Finset.sum_const_zero]
  have termwise (choice : ZeroForestChoice s) :
      (∫⁻ z, input choice z) ≤
        if choice.1.1.Nonempty then
          ENNReal.ofReal (initialLinkFarFactor d epsilon) ^ choice.2.gainSet.card *
            (rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) +
              ENNReal.ofReal (initialLinkFarFactor d epsilon)) ^ choice.2.pairs.card
        else 0 := by
    by_cases nonempty : choice.1.1.Nonempty
    · simp only [input, nonempty, ite_true]
      exact zeroInitialGainForest_lintegral_le positive dimension f0 spatial choice.2
        (zeroSubsetEmbedding choice.1) (fun _ => .near)
    · simp only [input, nonempty, ite_false, lintegral_zero]
      exact le_rfl
  calc
    _ = ∫⁻ z, ∑ choice : ZeroForestChoice s, input choice z := by
      apply lintegral_congr
      exact expansion
    _ = ∑ choice : ZeroForestChoice s, ∫⁻ z, input choice z := by
      exact lintegral_finsetSum _ (fun choice _ => measurable choice)
    _ ≤ _ := (Finset.sum_le_sum (fun choice _ => termwise choice)).trans
      (zeroForestChoices_weighted_le s _ _)

private theorem zeroUpsilon_le_dimension {d : ℕ} (dimension : 0 < d) :
    initialLinkUpsilon d ≤ (d : ℝ) := by
  have small : initialLinkUpsilon d ≤ 1 := by
    unfold initialLinkUpsilon
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      push_cast
      linarith)
  exact small.trans (by exact_mod_cast dimension)

private theorem zeroNearFarBudget_le
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (dimension : 0 < d) (rho : ℝ≥0∞) :
    rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) +
        ENNReal.ofReal (initialLinkFarFactor d epsilon) ≤
      (1 + rho * euclideanBallVolumeConstant d) *
        ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) := by
  have power : ENNReal.ofReal epsilon ^ d ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) := by
    have read : ENNReal.ofReal (epsilon ^ (d : ℝ)) = ENNReal.ofReal epsilon ^ d := by
      rw [← ENNReal.ofReal_rpow_of_pos positive]
      exact ENNReal.rpow_natCast _ d
    rw [← read]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge positive small (zeroUpsilon_le_dimension dimension))
  change rho * (ENNReal.ofReal epsilon ^ d * euclideanBallVolumeConstant d) +
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) ≤ _
  calc
    _ ≤ rho * (ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) *
        euclideanBallVolumeConstant d) + ENNReal.ofReal (epsilon ^ initialLinkUpsilon d) :=
      add_le_add (mul_le_mul' le_rfl (mul_le_mul' power le_rfl)) le_rfl
    _ = _ := by ring

private theorem zeroTheta_lt_upsilon (d : ℕ) : paperTheta d < initialLinkUpsilon d := by
  have exponents : -((d : ℝ) + 8) < (((-(d : ℤ) - 1 : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  calc
    paperTheta d = Real.rpow 3 (-((d : ℝ) + 8)) / 2 := rfl
    _ < Real.rpow 3 (-((d : ℝ) + 8)) :=
      div_lt_self (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    _ < Real.rpow 3 (((-(d : ℤ) - 1 : ℤ) : ℤ) : ℝ) :=
      Real.strictMono_rpow_of_base_gt_one (by norm_num) exponents
    _ = initialLinkUpsilon d := by
      unfold initialLinkUpsilon
      exact Real.rpow_intCast (3 : ℝ) (-(d : ℤ) - 1)

private theorem zeroForestMajorant_rate
    (d : ℕ) (rho : ℝ≥0∞) (targetRate : ℝ)
    (dimension : 0 < d) (rhoFinite : rho ≠ ⊤)
    (targetSmall : targetRate < initialLinkUpsilon d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 → ∀ s : ℕ,
        (s : ℝ) ≤ |Real.log epsilon| → ∀ f0 : OneParticleProbabilityDensity d,
          AESpatialDensityBound (fun phase => f0 phase) rho →
            (∫⁻ z : LabelConfiguration d (paperParticleLabelSet s),
              BlueprintActualZeroTimeForestSource.actualZeroTimeForestMajorant epsilon f0 s z) ≤
                ENNReal.ofReal (epsilon ^ targetRate) := by
  let constant := 1 + rho * euclideanBallVolumeConstant d
  have finite : constant ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top rhoFinite ENNReal.ofReal_ne_top⟩
  obtain ⟨threshold, thresholdPositive, scalar⟩ :=
    exists_pos_logCap_mixedWeightedOuter_le_epsilonPower constant finite
      (initialLinkUpsilon_pos d) (initialLinkUpsilon_pos d) targetSmall targetSmall
  refine ⟨min threshold 1, lt_min thresholdPositive zero_lt_one, ?_⟩
  intro epsilon positive small s cap f0 spatial
  have epsilonSmall : epsilon ≤ 1 := small.trans (min_le_right _ _)
  have bound := zeroForestMajorant_lintegral_le_weightedPolynomial positive dimension f0 spatial s
  have edge := zeroNearFarBudget_le positive epsilonSmall dimension rho
  refine bound.trans (le_trans ?_ (scalar epsilon positive
    (small.trans (min_le_left _ _)) s cap))
  change (1 + _) ^ (s ^ 2) * (_ + ((s ^ 2 : ℕ) : ℝ≥0∞) * _) ≤
    (1 + constant * ENNReal.ofReal (epsilon ^ initialLinkUpsilon d)) ^ (s ^ 2) *
      (_ + ((s ^ 2 : ℕ) : ℝ≥0∞) * (constant * ENNReal.ofReal (epsilon ^ initialLinkUpsilon d)))
  apply mul_le_mul'
  · exact pow_le_pow_left' (add_le_add le_rfl edge) _
  · exact add_le_add le_rfl (mul_le_mul' le_rfl edge)

private theorem zeroForestAndOverlap_rate
    (d : ℕ) (rho : ℝ≥0∞) (dimension : 0 < d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 → ∀ s : ℕ,
        (s : ℝ) ≤ |Real.log epsilon| → ∀ f0 : OneParticleProbabilityDensity d,
          AESpatialDensityBound (fun phase => f0 phase) rho →
            (∫⁻ z : LabelConfiguration d (paperParticleLabelSet s),
              BlueprintActualZeroTimeForestSource.actualZeroTimeForestMajorant epsilon f0 s z) +
              (∫⁻ head in (Boltzmann.nonoverlapSet d s epsilon)ᶜ,
                productDensity (fun phase => f0 phase) head) ≤
                  ENNReal.ofReal (epsilon ^ paperTheta d) := by
  let rate : ℝ := (paperTheta d + initialLinkUpsilon d) / 2
  have targetSmall : paperTheta d < rate := by
    dsimp [rate]
    linarith [zeroTheta_lt_upsilon d]
  have rateSmall : rate < initialLinkUpsilon d := by
    dsimp [rate]
    linarith [zeroTheta_lt_upsilon d]
  have rateDimensional : rate < (d : ℝ) :=
    rateSmall.trans_le (zeroUpsilon_le_dimension dimension)
  obtain ⟨epsilonForest, positiveForest, forestBound⟩ :=
    zeroForestMajorant_rate d rho rate dimension rhoFinite rateSmall
  obtain ⟨epsilonOverlap, positiveOverlap, overlapBound⟩ :=
    exists_pos_lintegral_productDensity_compl_nonoverlapSet_le_rpow_of_aeSpatialDensityBound_of_cast_le_log
      d rho rate dimension rhoFinite rateDimensional
  obtain ⟨epsilonSum, positiveSum, sumBound⟩ :=
    exists_pos_finset_sum_ofReal_rpow_le_ofReal_rpow
      (Finset.univ : Finset (Fin 2)) (fun _ => rate) (paperTheta d) (fun _ _ => targetSmall)
  refine ⟨min epsilonForest (min epsilonOverlap epsilonSum),
    lt_min positiveForest (lt_min positiveOverlap positiveSum), ?_⟩
  intro epsilon positive small s cap f0 spatial
  have forest := forestBound epsilon positive (small.trans (min_le_left _ _)) s cap f0 spatial
  have overlap := overlapBound epsilon positive
    (small.trans ((min_le_right _ _).trans (min_le_left _ _))) s cap f0 spatial
  have sum := sumBound epsilon positive
    (small.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have twoPowers : ENNReal.ofReal (epsilon ^ rate) + ENNReal.ofReal (epsilon ^ rate) ≤
      ENNReal.ofReal (epsilon ^ paperTheta d) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul] using sum
  exact (add_le_add forest overlap).trans twoPowers

private theorem zeroActualInitialSeries_rate
    (d : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : OneParticleProbabilityDensity d) (_finite : ∀ phase, f0 phase ≠ ⊤),
        AESpatialDensityBound (fun phase => f0 phase) rho →
          ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
            InitialSeriesZeroTimeCorrelationBound epsilon f0 := by
  obtain ⟨epsilonSource, positiveSource, sourceBound⟩ :=
    BlueprintActualZeroTimeForestSource.exists_pos_initialSeriesError_le_initialForest_plus_overlap_fixedScales
      d 1 rho hd rhoFinite
  obtain ⟨epsilonRate, positiveRate, rateBound⟩ :=
    zeroForestAndOverlap_rate d rho (by omega) rhoFinite
  let epsilon0 := min epsilonSource (min epsilonRate (Real.exp (-1)))
  refine ⟨epsilon0, lt_min positiveSource
    (lt_min positiveRate (Real.exp_pos _)), ?_⟩
  intro f0 finite spatial epsilon positive small
  have logSmall : epsilon ≤ Real.exp (-1) :=
    small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have lessOne : epsilon < 1 := logSmall.trans_lt
    (Real.exp_lt_one_iff.mpr (by norm_num))
  have logarithm : Real.log epsilon ≤ -1 := (Real.log_le_iff_le_exp positive).mpr logSmall
  have logCap : 1 ≤ |Real.log epsilon| := by
    rw [abs_of_nonpos (logarithm.trans (by norm_num))]
    linarith
  let parameters := Proposition325Parameters.ofFixedScales d 1
    (⟨1, by norm_num⟩ : PositiveLayerWidth) epsilon le_rfl positive lessOne logCap 1 le_rfl 1 zero_lt_one
  have compatible : parameters.DimensionCompatible d := rfl
  have layers : parameters.L = 1 := rfl
  intro s _positiveS cap
  have source := sourceBound parameters compatible layers
    (small.trans (min_le_left _ _)) s cap f0 finite spatial
  have rate := rateBound epsilon positive
    (small.trans ((min_le_right _ _).trans (min_le_left _ _))) s cap f0 spatial
  exact source.trans rate

/-- The SAME finite-classical solution supplies the initial spatial bound;
the literal complete initial-sector series then has the paper zero-time rate.
The threshold precedes the time horizon, initial density, solution, and epsilon.
-/
theorem exists_pos_initialSeriesZeroTimeCorrelationBound_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
    (d : ℕ) (beta A : ℝ) (hd : 2 ≤ d) (positiveBeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ T : ℝ, 0 ≤ T →
        ∀ (f0 : OneParticleProbabilityDensity d) (_finite : ∀ phase, f0 phase ≠ ⊤)
          (q : TimeDependentDensity d),
          FiniteIntervalClassicalBoltzmannSolution T (fun phase => f0 phase) q →
          maxwellianEssSupBound beta A q T →
          ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
            InitialSeriesZeroTimeCorrelationBound epsilon f0 := by
  let rho := ENNReal.ofReal A * gaussianMass (2 * beta) d
  have rhoFinite : rho ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gaussianMass_ne_top (by linarith : 0 < 2 * beta) d)
  obtain ⟨epsilon0, positive0, actualRate⟩ := zeroActualInitialSeries_rate d rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro T nonnegativeT f0 finite q solution maxwellian epsilon positive small
  exact actualRate f0 finite
    (aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      nonnegativeT f0 solution maxwellian) epsilon positive small

end
end Boltzmann.Main
