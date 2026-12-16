module

public import Boltzmann.HardSphere.Section5ActualInitialCumulantLocalSeries
public import Boltzmann.HardSphere.Section5InitialGainLocalPenroseBound
public import Boltzmann.Molecule.Cutting.ToyConfigurationSeparation
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The actual local initial polynomial on its finite physical graph

The graph uses strict head overlaps and the hit set uses strict head/tail
overlaps. These are literal complements of the original closed nonoverlap
condition. The subset polynomial is then regrouped by the support of its
finite edge set, before any absolute value or tail integral is taken.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Main Boltzmann.Molecule
  Boltzmann.Statistical Section5InitialGainLocalPenroseBound
open scoped BigOperators ENNReal
noncomputable section

private abbrev Vertex (Q : Finset ℕ) := {label : ℕ // label ∈ Q}

private def pairDistance {d : ℕ} {Q : Finset ℕ} (root : LabelConfiguration d Q) :
    Sym2 (Vertex Q) → ℝ :=
  Sym2.lift ⟨fun first second => dist (position (root first)) (position (root second)),
    fun _ _ => dist_comm _ _⟩

/-- The actual strict close graph on the same initial root carrier. -/
def actualInitialHeadCloseEdges {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) : Finset (Sym2 (Vertex Q)) :=
  Finset.univ.filter fun pair => ¬ pair.IsDiag ∧ pairDistance root pair < epsilon

/-- The exact set of original head labels hit by this one tail. No sum over
possible hit sets is introduced. -/
def actualInitialTailHitLabels {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) {n : ℕ} (tail : Configuration d n) : Finset ℕ :=
  Q.filter fun label => ∃ (member : label ∈ Q) (index : Fin n),
    dist (position (root ⟨label, member⟩)) (position (tail index)) < epsilon

private theorem close_pair {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) (first second : Vertex Q) :
    s(first, second) ∈ actualInitialHeadCloseEdges epsilon Q root ↔
      first ≠ second ∧ dist (position (root first)) (position (root second)) < epsilon := by
  simp only [actualInitialHeadCloseEdges, Finset.mem_filter, Finset.mem_univ,
    true_and, Sym2.mk_isDiag_iff, pairDistance, Sym2.lift_mk]

private theorem hit_label {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) {n : ℕ} (tail : Configuration d n)
    (label : Vertex Q) :
    label.1 ∈ actualInitialTailHitLabels epsilon Q root tail ↔
      ∃ index : Fin n, dist (position (root label)) (position (tail index)) < epsilon := by
  simp only [actualInitialTailHitLabels, Finset.mem_filter, label.2, true_and]
  constructor
  · rintro ⟨_, index, close⟩
    exact ⟨index, close⟩
  · rintro ⟨index, close⟩
    exact ⟨True.intro, index, close⟩

/-- Both finite physical objects have their original supports: the graph
has no loops and the exact hit labels are contained in the initial carrier. -/
theorem actualInitialPhysicalGraph_support {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (root : LabelConfiguration d Q) {n : ℕ} (tail : Configuration d n) :
    (∀ pair ∈ actualInitialHeadCloseEdges epsilon Q root, ¬ pair.IsDiag) ∧
      actualInitialTailHitLabels epsilon Q root tail ⊆ Q := by
  refine ⟨?_, Finset.filter_subset _ _⟩
  intro pair member
  exact (Finset.mem_filter.mp member).2.1

private theorem alternating_powerset (Q : Finset ℕ) :
    (∑ H ∈ Q.powerset, (-1 : ℝ) ^ H.card) = if Q = ∅ then 1 else 0 := by
  have integer := Finset.sum_powerset_neg_one_pow_card (x := Q)
  exact_mod_cast integer

private theorem constrained_alternating_sum (Q S B : Finset ℕ)
    (support : S ⊆ Q) (hits : B ⊆ Q) :
    (∑ J ∈ Q.powerset, (-1 : ℝ) ^ (Q \ J).card *
      if S ⊆ J ∧ Disjoint J B then 1 else 0) =
      (-1 : ℝ) ^ B.card * if Q \ S = B then 1 else 0 := by
  let U := Q \ B
  by_cases compatible : Disjoint S B
  · have inU : S ⊆ U := Finset.subset_sdiff.mpr ⟨support, compatible⟩
    have interval :
        (∑ J ∈ Q.powerset.filter (fun J => S ⊆ J ∧ Disjoint J B),
          (-1 : ℝ) ^ (Q \ J).card) =
        ∑ K ∈ (U \ S).powerset, (-1 : ℝ) ^ (B.card + K.card) := by
      apply Finset.sum_bij (fun J _ => U \ J)
      · intro J member
        obtain ⟨_, includes, separate⟩ := Finset.mem_filter.mp member
        apply Finset.mem_powerset.mpr
        intro label present
        obtain ⟨inU, outsideJ⟩ := Finset.mem_sdiff.mp present
        exact Finset.mem_sdiff.mpr ⟨inU, fun inS => outsideJ (includes inS)⟩
      · intro first firstMember second secondMember same
        have firstIncluded : first ⊆ U := Finset.subset_sdiff.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp firstMember).1,
            (Finset.mem_filter.mp firstMember).2.2⟩
        have secondIncluded : second ⊆ U := Finset.subset_sdiff.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp secondMember).1,
            (Finset.mem_filter.mp secondMember).2.2⟩
        have read := congrArg (fun K => U \ K) same
        simpa only [Finset.sdiff_sdiff_self_left,
          Finset.inter_eq_right.mpr firstIncluded,
          Finset.inter_eq_right.mpr secondIncluded] using read
      · intro K member
        have inUS : K ⊆ U \ S := Finset.mem_powerset.mp member
        have inU' : K ⊆ U := fun _ inside => (Finset.mem_sdiff.mp (inUS inside)).1
        refine ⟨U \ K, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
          · exact (Finset.sdiff_subset : U \ K ⊆ U).trans Finset.sdiff_subset
          · intro label present
            refine Finset.mem_sdiff.mpr ⟨inU present, ?_⟩
            intro inK
            exact (Finset.mem_sdiff.mp (inUS inK)).2 present
          · exact Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.sdiff_disjoint
        · rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr inU']
      · intro J member
        obtain ⟨bounded, _, separate⟩ := Finset.mem_filter.mp member
        have inQ := Finset.mem_powerset.mp bounded
        have inU' : J ⊆ U := Finset.subset_sdiff.mpr ⟨inQ, separate⟩
        have total := Finset.card_sdiff_add_card_eq_card hits
        have selected := Finset.card_sdiff_add_card_eq_card inQ
        have remaining := Finset.card_sdiff_add_card_eq_card inU'
        have sizes : (Q \ J).card = B.card + (U \ J).card := by
          dsimp only [U] at remaining ⊢
          omega
        rw [sizes]
    have rewriteSum :
        (∑ J ∈ Q.powerset, (-1 : ℝ) ^ (Q \ J).card *
          if S ⊆ J ∧ Disjoint J B then 1 else 0) =
        ∑ J ∈ Q.powerset.filter (fun J => S ⊆ J ∧ Disjoint J B),
          (-1 : ℝ) ^ (Q \ J).card := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro J _
      split_ifs <;> simp
    rw [rewriteSum, interval]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, alternating_powerset]
    congr 1
    have equal : U \ S = ∅ ↔ Q \ S = B := by
      constructor
      · intro empty
        have same : U = S := Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp empty) inU
        calc
          Q \ S = Q \ (Q \ B) := by rw [← same]
          _ = B := by rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr hits]
      · intro same
        apply Finset.sdiff_eq_empty_iff_subset.mpr
        intro label member
        by_contra absent
        have inB : label ∈ B := same ▸ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp member).1, absent⟩
        exact (Finset.mem_sdiff.mp member).2 inB
    simp only [equal]
  · have leftZero :
        (∑ J ∈ Q.powerset, (-1 : ℝ) ^ (Q \ J).card *
          if S ⊆ J ∧ Disjoint J B then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro J _
      have impossible : ¬ (S ⊆ J ∧ Disjoint J B) := by
        rintro ⟨included, separate⟩
        exact compatible (Finset.disjoint_of_subset_left included separate)
      simp only [ite_eq_right impossible, mul_zero]
    have different : Q \ S ≠ B := by
      intro same
      apply compatible
      rw [← same]
      exact disjoint_sdiff_self_right
    rw [leftZero, ite_eq_right different, mul_zero]

private theorem graph_support_subset {Q : Finset ℕ} (G : Finset (Sym2 (Vertex Q))) :
    initialGraphSupport G ⊆ Q := by
  intro label member
  obtain ⟨pair, _, incident⟩ := Finset.mem_biUnion.mp member
  obtain ⟨vertex, _, equal⟩ := Finset.mem_image.mp incident
  exact equal ▸ vertex.2

private theorem graph_support_contained {Q : Finset ℕ}
    (G : Finset (Sym2 (Vertex Q))) (J : Finset ℕ) :
    initialGraphSupport G ⊆ J ↔ ∀ pair ∈ G, ∀ vertex ∈ pair, vertex.1 ∈ J := by
  constructor
  · intro included pair selected vertex incident
    apply included
    exact Finset.mem_biUnion.mpr ⟨pair, selected,
      Finset.mem_image.mpr ⟨vertex, Sym2.mem_toFinset.mpr incident, rfl⟩⟩
  · intro included label member
    obtain ⟨pair, selected, incident⟩ := Finset.mem_biUnion.mp member
    obtain ⟨vertex, belongs, equal⟩ := Finset.mem_image.mp incident
    exact equal ▸ included pair selected vertex (Sym2.mem_toFinset.mp belongs)

private theorem graph_indicator_product {Q : Finset ℕ}
    (G : Finset (Sym2 (Vertex Q))) (J : Finset ℕ) :
    (∏ pair ∈ G, if ∀ vertex ∈ pair, vertex.1 ∈ J then (1 : ℝ) else 0) =
      if initialGraphSupport G ⊆ J then 1 else 0 := by
  by_cases included : initialGraphSupport G ⊆ J
  · rw [ite_eq_left included]
    apply Finset.prod_eq_one
    intro pair selected
    exact ite_eq_left ((graph_support_contained G J).mp included pair selected)
  · rw [ite_eq_right included]
    have missing : ∃ pair ∈ G, ¬ ∀ vertex ∈ pair, vertex.1 ∈ J := by
      by_contra absent
      apply included
      apply (graph_support_contained G J).mpr
      simpa only [not_exists, not_and, not_not] using absent
    obtain ⟨pair, selected, fails⟩ := missing
    exact Finset.prod_eq_zero selected (ite_eq_right fails)

private theorem independent_indicator_expansion {Q : Finset ℕ}
    (A : Finset (Sym2 (Vertex Q))) (J : Finset ℕ) :
    (if ∀ pair ∈ A, ¬ ∀ vertex ∈ pair, vertex.1 ∈ J then (1 : ℝ) else 0) =
      ∑ G ∈ A.powerset, (-1 : ℝ) ^ G.card *
        if initialGraphSupport G ⊆ J then 1 else 0 := by
  let selected (pair : Sym2 (Vertex Q)) : ℝ :=
    if ∀ vertex ∈ pair, vertex.1 ∈ J then 1 else 0
  have product :
      (if ∀ pair ∈ A, ¬ ∀ vertex ∈ pair, vertex.1 ∈ J then (1 : ℝ) else 0) =
        ∏ pair ∈ A, (1 - selected pair) := by
    by_cases separate : ∀ pair ∈ A, ¬ ∀ vertex ∈ pair, vertex.1 ∈ J
    · rw [ite_eq_left separate]
      symm
      apply Finset.prod_eq_one
      intro pair member
      simp only [selected, ite_eq_right (separate pair member), sub_zero]
    · rw [ite_eq_right separate]
      push Not at separate
      obtain ⟨pair, member, contained⟩ := separate
      symm
      exact Finset.prod_eq_zero member (by simp only [selected, ite_eq_left contained, sub_self])
  rw [product, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one]
  apply Finset.sum_congr rfl
  intro G _
  rw [show (∏ pair ∈ G, selected pair) =
    if initialGraphSupport G ⊆ J then 1 else 0 from graph_indicator_product G J]

/-- Exact finite cancellation on the one actual hit set. This identity is
used before the signed Penrose bound and introduces no absolute values. -/
theorem localSubsetPolynomial_eq_signedFullSupport {Q : Finset ℕ}
    (A : Finset (Sym2 (Vertex Q))) (B : Finset ℕ) (hits : B ⊆ Q) :
    localSubsetPolynomial A B = (-1 : ℝ) ^ B.card * localFullSupportSignedSum A B := by
  have point (J : Finset ℕ) :
      (-1 : ℝ) ^ (Q \ J).card *
        (if Disjoint J B ∧ (∀ pair ∈ A, ¬ ∀ vertex ∈ pair, vertex.1 ∈ J) then 1 else 0) =
      ∑ G ∈ A.powerset, (-1 : ℝ) ^ G.card *
        ((-1 : ℝ) ^ (Q \ J).card *
          if initialGraphSupport G ⊆ J ∧ Disjoint J B then 1 else 0) := by
    by_cases separate : Disjoint J B
    · simp only [separate, true_and, and_true]
      rw [independent_indicator_expansion, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro G _
      ring
    · simp only [separate, false_and, and_false, ite_false, mul_zero,
        Finset.sum_const_zero]
  unfold localSubsetPolynomial
  simp_rw [point]
  rw [Finset.sum_comm]
  unfold localFullSupportSignedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  rw [← Finset.mul_sum, constrained_alternating_sum Q (initialGraphSupport G) B
    (graph_support_subset G) hits]
  change (-1 : ℝ) ^ G.card * ((-1 : ℝ) ^ B.card *
      if initialGraphGainSet G = B then 1 else 0) = _
  split_ifs <;> ring

private def selectedHead {d : ℕ} {Q : Finset ℕ} (H : Equation570Subset Q)
    (root : LabelConfiguration d Q) : Configuration d H.1.card :=
  fun index => equation570Restrict H root (H.1.equivFin.symm index)

private theorem head_nonoverlap_iff {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (H : Equation570Subset Q) (root : LabelConfiguration d Q) :
    Nonoverlap epsilon (selectedHead H root) ↔
      ∀ pair ∈ actualInitialHeadCloseEdges epsilon Q root,
        ¬ ∀ vertex ∈ pair, vertex.1 ∈ H.1 := by
  constructor
  · intro allowed pair close contained
    obtain ⟨⟨first, second⟩, rfl⟩ := Sym2.mk_surjective pair
    obtain ⟨different, near⟩ := (close_pair epsilon Q root first second).mp close
    let a : {label // label ∈ H.1} := ⟨first.1, contained first (Sym2.mem_mk_left _ _)⟩
    let b : {label // label ∈ H.1} := ⟨second.1, contained second (Sym2.mem_mk_right _ _)⟩
    have distinct : H.1.equivFin a ≠ H.1.equivFin b := by
      intro same
      have sameLabels : first.1 = second.1 :=
        congrArg (fun label : {label // label ∈ H.1} => label.1)
          (H.1.equivFin.injective same)
      exact different (Subtype.ext sameLabels)
    have far := allowed (H.1.equivFin a) (H.1.equivFin b) distinct
    have read : epsilon ≤ dist (position (root first)) (position (root second)) := by
      simpa only [selectedHead, Equiv.symm_apply_apply, equation570Restrict, a, b] using far
    exact (not_lt_of_ge read) near
  · intro independent first second different
    apply le_of_not_gt
    intro near
    let a : Vertex Q := ⟨(H.1.equivFin.symm first).1,
      Finset.mem_powerset.mp H.2 (H.1.equivFin.symm first).2⟩
    let b : Vertex Q := ⟨(H.1.equivFin.symm second).1,
      Finset.mem_powerset.mp H.2 (H.1.equivFin.symm second).2⟩
    have distinct : a ≠ b := by
      intro same
      have sameLabels : H.1.equivFin.symm first = H.1.equivFin.symm second :=
        Subtype.ext (congrArg (fun label : Vertex Q => label.1) same)
      exact different (H.1.equivFin.symm.injective sameLabels)
    have close : s(a, b) ∈ actualInitialHeadCloseEdges epsilon Q root :=
      (close_pair epsilon Q root a b).mpr ⟨distinct, near⟩
    apply independent s(a, b) close
    intro vertex incident
    rcases Sym2.mem_iff.mp incident with equal | equal
    · rw [equal]
      exact (H.1.equivFin.symm first).2
    · rw [equal]
      exact (H.1.equivFin.symm second).2

private theorem cross_nonoverlap_iff {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (H : Equation570Subset Q) (root : LabelConfiguration d Q)
    {n : ℕ} (tail : Configuration d n) :
    (∀ first : Fin H.1.card, ∀ second : Fin n,
      epsilon ≤ dist (position (selectedHead H root first)) (position (tail second))) ↔
      Disjoint H.1 (actualInitialTailHitLabels epsilon Q root tail) := by
  constructor
  · intro separated
    apply Finset.disjoint_left.mpr
    intro label inH hit
    let vertex : Vertex Q := ⟨label, Finset.mem_powerset.mp H.2 inH⟩
    obtain ⟨index, near⟩ := (hit_label epsilon Q root tail vertex).mp hit
    have far := separated (H.1.equivFin ⟨label, inH⟩) index
    have read : epsilon ≤ dist (position (root vertex)) (position (tail index)) := by
      simpa only [selectedHead, Equiv.symm_apply_apply, equation570Restrict, vertex] using far
    exact (not_lt_of_ge read) near
  · intro separate first second
    apply le_of_not_gt
    intro near
    let vertex : Vertex Q := ⟨(H.1.equivFin.symm first).1,
      Finset.mem_powerset.mp H.2 (H.1.equivFin.symm first).2⟩
    have hit : vertex.1 ∈ actualInitialTailHitLabels epsilon Q root tail :=
      (hit_label epsilon Q root tail vertex).mpr ⟨second, near⟩
    exact (Finset.disjoint_left.mp separate) (H.1.equivFin.symm first).2 hit

private theorem subset_indicator_read {d : ℕ} (epsilon : ℝ) (Q : Finset ℕ)
    (H : Equation570Subset Q) (root : LabelConfiguration d Q)
    (n : ℕ) (tail : Configuration d n) :
    (nonoverlapIndicator d (H.1.card + n) epsilon
      (appendConfiguration (selectedHead H root) tail)).toReal =
      (nonoverlapIndicator d n epsilon tail).toReal *
        (if Disjoint H.1 (actualInitialTailHitLabels epsilon Q root tail) ∧
          (∀ pair ∈ actualInitialHeadCloseEdges epsilon Q root,
            ¬ ∀ vertex ∈ pair, vertex.1 ∈ H.1) then 1 else 0) := by
  have allowed := toy_appendConfiguration_nonoverlap_iff epsilon (selectedHead H root) tail
  rw [head_nonoverlap_iff, cross_nonoverlap_iff] at allowed
  have reordered : Nonoverlap epsilon (appendConfiguration (selectedHead H root) tail) ↔
      Nonoverlap epsilon tail ∧
        (Disjoint H.1 (actualInitialTailHitLabels epsilon Q root tail) ∧
          (∀ pair ∈ actualInitialHeadCloseEdges epsilon Q root,
            ¬ ∀ vertex ∈ pair, vertex.1 ∈ H.1)) := by
    exact allowed.trans (by tauto)
  by_cases tailAllowed : Nonoverlap epsilon tail
  · by_cases headsAllowed : Disjoint H.1 (actualInitialTailHitLabels epsilon Q root tail) ∧
        (∀ pair ∈ actualInitialHeadCloseEdges epsilon Q root,
          ¬ ∀ vertex ∈ pair, vertex.1 ∈ H.1)
    · simp only [nonoverlapIndicator_of_nonoverlap (reordered.mpr ⟨tailAllowed, headsAllowed⟩),
        nonoverlapIndicator_of_nonoverlap tailAllowed, ENNReal.toReal_one, ite_eq_left headsAllowed, mul_one]
    · have blocked : ¬ Nonoverlap epsilon (appendConfiguration (selectedHead H root) tail) :=
        fun yes => headsAllowed (reordered.mp yes).2
      simp only [nonoverlapIndicator_of_not_nonoverlap blocked,
        nonoverlapIndicator_of_nonoverlap tailAllowed, ENNReal.toReal_zero,
        ENNReal.toReal_one, ite_eq_right headsAllowed, mul_zero]
  · have blocked : ¬ Nonoverlap epsilon (appendConfiguration (selectedHead H root) tail) :=
      fun yes => tailAllowed (reordered.mp yes).1
    simp only [nonoverlapIndicator_of_not_nonoverlap blocked,
      nonoverlapIndicator_of_not_nonoverlap tailAllowed, ENNReal.toReal_zero, zero_mul]

/-- The true local initial polynomial reads exactly on its strict close
graph and its one actual tail-hit set. The original tail indicator remains. -/
theorem actualInitialCumulantLocalPolynomial_eq_physicalSubsetPolynomial {d : ℕ}
    (epsilon : ℝ) (Q : Finset ℕ) (root : LabelConfiguration d Q)
    (n : ℕ) (tail : Configuration d n) :
    actualInitialCumulantLocalPolynomial epsilon Q root n tail =
      (nonoverlapIndicator d n epsilon tail).toReal *
        localSubsetPolynomial (actualInitialHeadCloseEdges epsilon Q root)
          (actualInitialTailHitLabels epsilon Q root tail) := by
  change (∑ H : Equation570Subset Q, (-1 : ℝ) ^ (Q \ H.1).card *
      (nonoverlapIndicator d (H.1.card + n) epsilon
        (appendConfiguration (selectedHead H root) tail)).toReal) = _
  unfold localSubsetPolynomial
  rw [Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro H _
  rw [subset_indicator_read]
  ring

/-- The finite full-support signed graph row underlying the actual initial
cumulant, on the original coordinates and before taking absolute values. -/
theorem actualInitialCumulantLocalPolynomial_eq_signedGraph {d : ℕ}
    (epsilon : ℝ) (Q : Finset ℕ) (root : LabelConfiguration d Q)
    (n : ℕ) (tail : Configuration d n) :
    actualInitialCumulantLocalPolynomial epsilon Q root n tail =
      (nonoverlapIndicator d n epsilon tail).toReal *
        ((-1 : ℝ) ^ (actualInitialTailHitLabels epsilon Q root tail).card *
          localFullSupportSignedSum (actualInitialHeadCloseEdges epsilon Q root)
            (actualInitialTailHitLabels epsilon Q root tail)) := by
  rw [actualInitialCumulantLocalPolynomial_eq_physicalSubsetPolynomial,
    localSubsetPolynomial_eq_signedFullSupport _ _
      (actualInitialPhysicalGraph_support epsilon Q root tail).2]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
