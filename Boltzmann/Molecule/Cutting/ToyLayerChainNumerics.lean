module

public import Boltzmann.Molecule.Cutting.ToyLayerChainRoots
public import Boltzmann.Molecule.Cutting.ToyLayerChainGraph
public import Boltzmann.Molecule.Cutting.ToyLayerBonds
public import Boltzmann.Molecule.Equation588AdjacentInterface
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# Literal Definition 7.1 and 11.23 counts for the chain diagnostic

The source `rho` is reused from Definition 7.1 on a labeled molecule. All
layer recollision numbers and the initial-link contribution are proved zero.
The two Definition 11.23 maxima are then computed in order from their actual
candidate sets. This is a pure incidence diagnostic, without a phase-space
Good33 certificate or a full physical F-membership assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

def labeled (n : ℕ) (hn : 0 < n) : LabeledMolecule where
  data := moleculeData n
  wellFormed := wellFormed n hn
  labels := ⟨⟨fun line => line.val.val,
    fun _ _ heq => Identity.equivFin.injective (Fin.ext heq)⟩⟩

theorem no_initial_link (n : ℕ) (hn : 0 < n) (line : (raw n).Line) :
    ¬ (moleculeData n).LineHasInitialLink (wellFormed n hn) line := by
  rintro ⟨link, _⟩
  exact Fin.elim0 link.val

/-- The canonical source H0 support, as existing actual particle labels,
is empty. This is stronger than merely assigning a numerical zero to s0. -/
theorem initial_link_label_set (n : ℕ) (hn : 0 < n) :
    initialLinkLabelSet (labeled n hn) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro label hlabel
  obtain ⟨line, hlink, _⟩ := (mem_initialLinkLabelSet (labeled n hn) label).mp hlabel
  exact no_initial_link n hn line hlink

theorem initial_link_count (n : ℕ) (hn : 0 < n) :
    (labeled n hn).initialLinkParticleNumber = 0 := by
  unfold LabeledMolecule.initialLinkParticleNumber
  have hz : (moleculeData n).incidence.lineFinset.filter
      (fun line => (moleculeData n).LineHasInitialLink (wellFormed n hn) line) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro line _
    exact no_initial_link n hn line
  change ((moleculeData n).incidence.lineFinset.filter
    (fun line => (moleculeData n).LineHasInitialLink (wellFormed n hn) line)).card = 0
  rw [hz, Finset.card_empty]

theorem layer_recollision_zero (n : ℕ) (hn : 0 < n) (layer : AtomLayer bounds) :
    (labeled n hn).layerRecollisionNumber layer = 0 := by
  have hforest := layer_forest n layer
  have hzero := ((raw n).inducedBondMultigraph (orientation n)
    ((layers n).atomsAt layer)).circuitRank_eq_zero_iff_isForest.mpr hforest
  rw [RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at hzero
  exact hzero

theorem layers_univ : (Finset.univ : Finset (AtomLayer bounds)) = {bounds.bottom, bounds.top} := by
  ext layer
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact layer_cases layer

theorem rho_eq (n : ℕ) (hn : 0 < n) : (labeled n hn).definition71Rho = n + 6 := by
  unfold LabeledMolecule.definition71Rho
  rw [initial_link_count]
  simp_rw [layer_recollision_zero]
  simp only [Int.toNat_zero, Finset.sum_const_zero, Nat.add_zero, Nat.zero_add]
  change ∑ layer : AtomLayer bounds, (layers n).toyCrossingCount layer = n + 6
  rw [layers_univ, Finset.sum_pair (by
    intro heq
    have hv := congrArg (fun l : AtomLayer bounds => l.val) heq
    change 1 = 2 at hv
    omega), crossing_count_bottom, crossing_count_top]

theorem upper_candidates (n : ℕ) (hn : 0 < n) {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < (n : ℝ) + 6) :
    ToyLayerSelection.candidates Finset.univ (layers n).toyCrossingCount C
      ((labeled n hn).definition71Rho : ℝ) = {bounds.bottom} := by
  ext layer
  constructor
  · intro hc
    have ht := (ToyLayerSelection.mem_candidates _ _ _ _ _).mp hc |>.2
    rcases layer_cases layer with hb | hu
    · exact Finset.mem_singleton.mpr hb
    · subst layer
      change ((labeled n hn).definition71Rho : ℝ) ≤ C ^ 2 * (layers n).toyCrossingCount bounds.top at ht
      rw [rho_eq, crossing_count_top] at ht
      push_cast at ht
      linarith
  · intro hb
    have heq := Finset.mem_singleton.mp hb
    subst layer
    apply (ToyLayerSelection.mem_candidates _ _ _ _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((labeled n hn).definition71Rho : ℝ) ≤ C ^ 1 * (layers n).toyCrossingCount bounds.bottom
    rw [rho_eq, crossing_count_bottom, pow_one]
    push_cast
    have hp := mul_le_mul_of_nonneg_right hC (show (0 : ℝ) ≤ n + 3 by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem upper_candidates_nonempty (n : ℕ) (hn : 0 < n) {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < (n : ℝ) + 6) :
    (ToyLayerSelection.candidates Finset.univ (layers n).toyCrossingCount C
      ((labeled n hn).definition71Rho : ℝ)).Nonempty := by
  rw [upper_candidates n hn hC hlarge]
  exact Finset.singleton_nonempty _

theorem choose_previous (n : ℕ) (hn : 0 < n) {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < (n : ℝ) + 6) :
    ToyLayerSelection.choose Finset.univ (layers n).toyCrossingCount C
      ((labeled n hn).definition71Rho : ℝ)
      (upper_candidates_nonempty n hn hC hlarge) = bounds.bottom := by
  have hm := (ToyLayerSelection.mem_candidates _ _ _ _ _).mpr
    ⟨ToyLayerSelection.choose_mem_allowed _ _ _ _ (upper_candidates_nonempty n hn hC hlarge),
      ToyLayerSelection.choose_threshold _ _ _ _ (upper_candidates_nonempty n hn hC hlarge)⟩
  have hs := upper_candidates n hn hC hlarge
  exact Finset.mem_singleton.mp (hs ▸ hm)

theorem top_threshold (n : ℕ) (hn : 0 < n) {C : ℝ}
    (hlarge : C ^ 2 * 3 < (n : ℝ) + 6) :
    C ^ (layers n).bounds.ellHi * (layers n).toyCrossingCount (layers n).bounds.top <
      ((labeled n hn).definition71Rho : ℝ) := by
  change C ^ 2 * (layers n).toyCrossingCount bounds.top < _
  rw [crossing_count_top, rho_eq]
  push_cast
  exact hlarge

theorem choose_upper (n : ℕ) (hn : 0 < n) {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < (n : ℝ) + 6) :
    ToyLayerSelection.upperSuccessor (layers n) C ((labeled n hn).definition71Rho : ℝ)
      (upper_candidates_nonempty n hn hC hlarge) (top_threshold n hn hlarge) = bounds.top := by
  apply Subtype.ext
  rw [ToyLayerSelection.upperSuccessor_index, choose_previous n hn hC hlarge]
  rfl

theorem lower_candidates (n : ℕ) (hn : 0 < n) {C' : ℝ} (hC' : 1 ≤ C') :
    ToyLayerSelection.candidates (ToyLayerSelection.belowUpper bounds.top)
      ((layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top)
      C' ((layers n).toyCrossingCount bounds.bottom) = {bounds.bottom} := by
  ext layer
  rcases layer_cases layer with rfl | rfl
  · rw [ToyLayerSelection.mem_candidates, Finset.mem_singleton]
    simp only [ToyLayerSelection.mem_belowUpper, crossing_count_bottom, connection_count n hn]
    change 1 < 2 ∧ ((n + 3 : ℕ) : ℝ) ≤ C' ^ 1 * ((n + 3 : ℕ) : ℝ) ↔ True
    simp only [pow_one, iff_true]
    exact ⟨by omega, by nlinarith [Nat.cast_nonneg (α := ℝ) (n + 3)]⟩
  · rw [ToyLayerSelection.mem_candidates, Finset.mem_singleton]
    simp only [ToyLayerSelection.mem_belowUpper, lt_self_iff_false, false_and]
    have hne : bounds.top ≠ bounds.bottom := by
      intro heq
      have hv := congrArg (fun l : AtomLayer bounds => l.val) heq
      change 2 = 1 at hv
      omega
    exact iff_false_intro hne |>.symm

theorem paired_count_lt_v (n : ℕ) (hn : 0 < n) :
    ((layers n).toyPairedCrossBonds (orientation n) bounds.bottom bounds.top).card <
      (layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top bounds.bottom := by
  have hsubset : (layers n).toyPairedCrossBonds (orientation n) bounds.bottom bounds.top ⊆
      (raw n).toyCrossBonds (orientation n) ((layers n).toyUpperAtoms bounds.bottom bounds.top)
        ((layers n).atomsAt bounds.bottom) := Finset.filter_subset _ _
  have hcard := Finset.card_le_card hsubset
  rw [cross_card n hn] at hcard
  rw [connection_count n hn]
  omega

theorem lower_candidates_nonempty (n : ℕ) (hn : 0 < n) {C' : ℝ} (hC' : 1 ≤ C') :
    (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper bounds.top)
      ((layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top)
      C' ((layers n).toyCrossingCount bounds.bottom)).Nonempty := by
  rw [lower_candidates n hn hC']
  exact Finset.singleton_nonempty _

theorem choose_lower (n : ℕ) (hn : 0 < n) {C' : ℝ} (hC' : 1 ≤ C') :
    ToyLayerSelection.choose (ToyLayerSelection.belowUpper bounds.top)
      ((layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top)
      C' ((layers n).toyCrossingCount bounds.bottom)
      (lower_candidates_nonempty n hn hC') = bounds.bottom := by
  apply Finset.mem_singleton.mp
  rw [← lower_candidates n hn hC']
  exact Finset.max'_mem _ _

/-- The local combination of exact incidence, original root clauses,
Definition 7.1 rho, and both Definition 11.23 thresholds still permits fewer
literal paired bonds than the literal v-star count. This is NOT asserted to
be a counterexample to the complete physical paper statement. -/
theorem numerical_route_interface_obstruction (n : ℕ) (hn : 2 ≤ n)
    {C C' : ℝ} (hC : 2 ≤ C) (hC' : 1 ≤ C')
    (hlarge : C ^ 2 * 3 < (n : ℝ) + 6) :
    (moleculeData n).WellFormed ∧ (raw n).IsFull ∧ (raw n).IsCMolecule ∧
      (raw n).NoTwoOvSegments ∧
      initialLinkLabelSet (labeled n (by omega)) = ∅ ∧
      (∀ line, ¬ (moleculeData n).LineHasInitialLink (wellFormed n (by omega)) line) ∧
      (∀ layer, (moleculeData n).Definition320ClauseBAt (wellFormed n (by omega)) layer) ∧
      (∀ layer, (moleculeData n).Definition320ClauseDAt (wellFormed n (by omega)) layer) ∧
      (∀ layer, ((raw n).inducedBondMultigraph (orientation n) ((layers n).atomsAt layer)).IsForest) ∧
      (labeled n (by omega)).definition71Rho = n + 6 ∧
      (layers n).toyCrossingCount bounds.bottom = n + 3 ∧
      (layers n).toyCrossingCount bounds.top = 3 ∧
      (layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top bounds.bottom = n + 3 ∧
      ToyLayerSelection.candidates Finset.univ (layers n).toyCrossingCount C
        ((labeled n (by omega)).definition71Rho : ℝ) = {bounds.bottom} ∧
      ToyLayerSelection.candidates (ToyLayerSelection.belowUpper bounds.top)
        ((layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top)
        C' ((layers n).toyCrossingCount bounds.bottom) = {bounds.bottom} ∧
      (layers n).toyExceptionalComponents (orientation n)
        ((layers n).toyMiddleAtoms bounds.bottom bounds.top)
        ((layers n).linesCrossingAt bounds.bottom) = ∅ ∧
      ((layers n).toyPairedCrossBonds (orientation n) bounds.bottom bounds.top).card <
        (layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top bounds.bottom := by
  exact ⟨wellFormed n (by omega), full n, cmolecule n, noTwo n hn,
    initial_link_label_set n (by omega),
    no_initial_link n (by omega), clauseB n (by omega), clauseD n (by omega),
    layer_forest n, rho_eq n (by omega), crossing_count_bottom n, crossing_count_top n,
    connection_count n (by omega), upper_candidates n (by omega) hC hlarge,
    lower_candidates n (by omega) hC', no_exceptional n, paired_count_lt_v n (by omega)⟩

/-- For any natural separation multiplier K and lower constant C', take
C = K*(C')²+2 and n = 3*C². Thus the diagnostic has no fixed upper bound on
C/(C')², or on its number of regular atoms. -/
theorem arbitrary_separation_parameters (K C' : ℕ) :
    let C : ℕ := K * C' ^ 2 + 2
    let n : ℕ := 3 * C ^ 2
    2 ≤ C ∧ K * C' ^ 2 ≤ C ∧ 2 ≤ n ∧
      (C : ℝ) ^ 2 * 3 < (n : ℝ) + 6 := by
  dsimp
  constructor
  · omega
  constructor
  · omega
  constructor
  · have hC : 2 ≤ K * C' ^ 2 + 2 := by omega
    have hpow := Nat.pow_le_pow_left hC 2
    norm_num at hpow
    omega
  · push_cast
    nlinarith

end
end Boltzmann.Molecule.ToyLayerChainFixture
