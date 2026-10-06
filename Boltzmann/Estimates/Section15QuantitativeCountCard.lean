module

public import Boltzmann.Estimates.Section15QuantitativeCountCode

/-!
# Section 15 count, step S4: cardinality of the reduced carrier

Locked source: arXiv:2408.07818v3, printed page 178 (proof of Proposition
6.3): "the number of choices for layers `M_{ℓ'}` (`ℓ' ≤ ℓ − 1`), initial
links and merging top and bottom ends, is bounded by `C^{|M|} |log ε|^{C* ρ}`"
and "the number of choices of `M_ℓ` is bounded by
`C^{|M|} · |log ε|^{C*(1+κ)}` (the factor `|log ε|^{C* κ}` comes from
identifying the `κ` root particles in the graph)"; Proposition 7.2, Part 2
of its proof (printed page 63).

This module counts the reduced carrier of step S3 coordinate by coordinate.
The lower layers, their root subsets and matchings, and the initial slot
are charged to `ρ'`. The top layer code is charged to `|M|` and its rank
`R_ℓ ≤ cap`. The top root subset must contain the `s − κ` empty slots, so
it costs `P^κ`. The partial label graph has at most `κ + ρ'` pairs.

Proved here: finiteness of the carrier and the explicit bound
`Nat.card (KappaCountCarrier …) ≤ (3125·2^33)^m · q^{K(ρ' + 1 + κ)}` under
explicit numerical hypotheses on `q`.

Nonclaims: no statement about Proposition 6.3, equation (3.20) or FRONT's
carrier; the class-level count is assembled in the next module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeCount

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-! ## Elementary finite counts -/

private theorem card_sigma_le {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    (B : ℕ) (bound : ∀ a, Nat.card (β a) ≤ B) : Nat.card (Σ a, β a) ≤ Nat.card α * B := by
  letI := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := α)]
  calc
    ∑ a, Nat.card (β a) ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => bound a
    _ = Fintype.card α * B := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Bounded partial label graphs form a finite type. -/
instance labelGraphChoices_finite {α : Type*} [Fintype α] [DecidableEq α] (H : Finset ℕ)
    (cap : ℕ) : Finite {graph : Finset (α × ℕ) // graph ⊆ Finset.univ ×ˢ H ∧ graph.card ≤ cap} :=
  Finite.of_injective
    (fun graph => (⟨graph.1, Finset.mem_powerset.mpr graph.2.1⟩ :
      {graph : Finset (α × ℕ) // graph ∈ (Finset.univ ×ˢ H).powerset}))
    (fun first second same => by
      have values := congrArg Subtype.val same
      exact Subtype.ext values)

/-- At most `cap` pairs from a carrier of size `N`: `(cap + 1)(N + 1)^cap`. -/
theorem labelGraphChoices_card_le {α : Type*} [Fintype α] [DecidableEq α] (H : Finset ℕ)
    (cap : ℕ) :
    Nat.card {graph : Finset (α × ℕ) // graph ⊆ Finset.univ ×ˢ H ∧ graph.card ≤ cap} ≤
      (cap + 1) * (Fintype.card α * H.card + 1) ^ cap := by
  set U := (Finset.univ : Finset α) ×ˢ H with UDef
  have injective : Function.Injective
      (fun graph : {graph : Finset (α × ℕ) // graph ⊆ U ∧ graph.card ≤ cap} =>
        (⟨graph.1, Finset.mem_biUnion.mpr ⟨graph.1.card,
          Finset.mem_range.mpr (Nat.lt_succ_of_le graph.2.2),
          Finset.mem_powersetCard.mpr ⟨graph.2.1, rfl⟩⟩⟩ :
          {graph // graph ∈ (Finset.range (cap + 1)).biUnion fun j => U.powersetCard j})) :=
    fun first second same => by
      have values := congrArg Subtype.val same
      exact Subtype.ext values
  have count := Nat.card_le_card_of_injective _ injective
  rw [Nat.card_eq_finsetCard] at count
  have unionCard := Finset.card_biUnion_le (s := Finset.range (cap + 1))
    (t := fun j => U.powersetCard j)
  have each : ∀ j ∈ Finset.range (cap + 1), (U.powersetCard j).card ≤ (U.card + 1) ^ cap := by
    intro j member
    rw [Finset.card_powersetCard]
    have small : j ≤ cap := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
    calc
      U.card.choose j ≤ U.card ^ j := Nat.choose_le_pow _ _
      _ ≤ (U.card + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (U.card + 1) ^ cap := Nat.pow_le_pow_right (Nat.succ_pos _) small
  have total : (∑ j ∈ Finset.range (cap + 1), (U.powersetCard j).card) ≤
      (cap + 1) * (U.card + 1) ^ cap := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (cap + 1), (U.card + 1) ^ cap := Finset.sum_le_sum each
      _ = (cap + 1) * (U.card + 1) ^ cap := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have carrier : U.card = Fintype.card α * H.card := by
    rw [UDef, Finset.card_product, Finset.card_univ]
  rw [← carrier]
  exact count.trans (unionCard.trans total)

/-- The empty slots of a realized code number exactly its stored empty count. -/
theorem emptySlots_card (code : Proposition72RealizedIncidenceCode) :
    (emptySlots code).card = code.1.2 := by
  have injective : Set.InjOn code.presentation.molecule.data.incidence.lineOfEdge
      ((Finset.univ.filter fun edge : code.presentation.molecule.data.incidence.Edge =>
        code.presentation.molecule.data.incidence.edgeForm edge = .emptyEnd : Finset _) :
          Set code.presentation.molecule.data.incidence.Edge) := by
    intro first firstMember second secondMember same
    have firstEmpty := (Finset.mem_filter.mp (Finset.mem_coe.mp firstMember)).2
    have secondEmpty := (Finset.mem_filter.mp (Finset.mem_coe.mp secondMember)).2
    have firstEnd := code.presentation.molecule.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
      ⟨first, code.presentation.molecule.data.incidence.isBottomEnd_of_emptyEnd firstEmpty⟩
    have secondEnd := code.presentation.molecule.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
      ⟨second, code.presentation.molecule.data.incidence.isBottomEnd_of_emptyEnd secondEmpty⟩
    have ends := firstEnd.symm.trans
      ((congrArg code.presentation.molecule.wellFormed.lineEndWellFormed.bottomEndOf same).trans
        secondEnd)
    exact congrArg Subtype.val ends
  unfold emptySlots
  rw [Finset.card_image_of_injOn injective, ← Fintype.card_subtype]
  calc
    _ = Fintype.card (Proposition72EmptyEdge code.presentation.molecule) :=
      Fintype.card_congr (Equiv.refl _)
    _ = code.1.2 := congrArg Prod.snd code.presentation_code

/-! ## The reduced code data over one profile -/

section CodeData

variable {L : ℕ} (ell : PositiveCumulantLayerIndex L)
variable (m R s : PositiveCumulantLayerIndex ell.1 → ℕ) (P s0 : ℕ) (H : Finset ℕ)
variable (topEmpty labelCap : ℕ)

/-- Root subsets containing all empty top slots cost `P^{s_ℓ − e}` at the top. -/
theorem kappaRoots_card_le
    (codes : {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1) m R s P //
      (codes (proposition72LastLayer ell)).1.2.1 = topEmpty}) :
    Nat.card {roots : ∀ k, Proposition72RootSubsetChoices (codes.1 k).realized (s k) //
        emptySlots (codes.1 (proposition72LastLayer ell)).realized ⊆
          (roots (proposition72LastLayer ell)).1} ≤
      (∏ k ∈ Finset.univ.erase (proposition72LastLayer ell), P ^ s k) *
        P ^ (s (proposition72LastLayer ell) - topEmpty) := by
  have ECard : (emptySlots (codes.1 (proposition72LastLayer ell)).realized).card = topEmpty :=
    (emptySlots_card _).trans codes.2
  let encode : {roots : ∀ k, Proposition72RootSubsetChoices (codes.1 k).realized (s k) //
      emptySlots (codes.1 (proposition72LastLayer ell)).realized ⊆
        (roots (proposition72LastLayer ell)).1} →
      (∀ k : {k // k ≠ proposition72LastLayer ell},
        Proposition72RootSubsetChoices (codes.1 k.1).realized (s k.1)) ×
      Proposition72RootSubsetChoices (codes.1 (proposition72LastLayer ell)).realized
        (s (proposition72LastLayer ell) - topEmpty) := fun roots =>
    (fun k => roots.1 k.1, ⟨(roots.1 (proposition72LastLayer ell)).1 \
        emptySlots (codes.1 (proposition72LastLayer ell)).realized,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff_of_subset roots.2, ECard,
          (Finset.mem_powersetCard.mp (roots.1 (proposition72LastLayer ell)).2).2]⟩⟩)
  have injective : Function.Injective encode := by
    intro first second same
    obtain ⟨lowerSame, topSame⟩ := Prod.mk.inj same
    apply Subtype.ext
    funext k
    by_cases atTop : k = proposition72LastLayer ell
    · subst atTop
      apply Subtype.ext
      have sdiffSame := congrArg Subtype.val topSame
      rw [← Finset.sdiff_union_of_subset first.2, ← Finset.sdiff_union_of_subset second.2]
      exact congrArg (· ∪ emptySlots (codes.1 (proposition72LastLayer ell)).realized) sdiffSame
    · exact congrFun lowerSame ⟨k, atTop⟩
  have count := Nat.card_le_card_of_injective encode injective
  have lowerCount : Nat.card (∀ k : {k // k ≠ proposition72LastLayer ell},
      Proposition72RootSubsetChoices (codes.1 k.1).realized (s k.1)) ≤
      ∏ k ∈ Finset.univ.erase (proposition72LastLayer ell), P ^ s k := by
    rw [Nat.card_pi, Finset.prod_subtype (p := fun k => k ≠ proposition72LastLayer ell)
      (Finset.univ.erase (proposition72LastLayer ell)) (fun k => by simp) (fun k => P ^ s k)]
    exact Finset.prod_le_prod' fun k _ =>
      proposition72RootSubsetChoices_card_le _ _ _ (codes.1 k.1).lines_card_le
  have topCount := proposition72RootSubsetChoices_card_le
    (codes.1 (proposition72LastLayer ell)).realized
    (s (proposition72LastLayer ell) - topEmpty) P (codes.1 (proposition72LastLayer ell)).lines_card_le
  rw [Nat.card_prod] at count
  exact count.trans (Nat.mul_le_mul lowerCount topCount)

instance kappaCodeData_finite :
    Finite (KappaCodeData ell m R s P s0 H topEmpty labelCap) := by
  unfold KappaCodeData
  infer_instance

/-- The complete reduced code data over one profile. -/
theorem kappaCodeData_card_le :
    Nat.card (KappaCodeData ell m R s P s0 H topEmpty labelCap) ≤
      (∏ k, ((3125 * 2 ^ 33) ^ m k * (4 * m k) ^ (2 * R k)) * (s k + 1)) *
        (((∏ k ∈ Finset.univ.erase (proposition72LastLayer ell), P ^ s k) *
            P ^ (s (proposition72LastLayer ell) - topEmpty)) *
          ((∏ boundary, (P * P) ^ s (proposition72InterfaceLower ell boundary)) *
            ((P * P + 1) ^ s0 * ((labelCap + 1) * (P * H.card + 1) ^ labelCap)))) := by
  unfold KappaCodeData
  apply (card_sigma_le _ fun codes => ?_).trans
  · apply Nat.mul_le_mul_right
    exact (Finite.card_subtype_le _).trans
      (proposition72LayerCodeFamily_card_le (PositiveCumulantLayerIndex ell.1) m R s P)
  · rw [Nat.card_prod, Nat.card_prod, Nat.card_prod]
    apply Nat.mul_le_mul (kappaRoots_card_le ell m R s P topEmpty codes)
    apply Nat.mul_le_mul
    · rw [Nat.card_pi]
      apply Finset.prod_le_prod'
      intro boundary _
      exact (proposition72MatchingGraphChoices_card_le _ _ _).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul
          (codes.1 (proposition72InterfaceLower ell boundary)).lines_card_le
          (codes.1 (proposition72InterfaceUpper ell boundary)).lines_card_le) _)
    · apply Nat.mul_le_mul
      · exact proposition72CanonicalInitialLinkChoices_card_le _ _ _
          (codes.1 (proposition72FirstLayer ell)).lines_card_le
      · exact (labelGraphChoices_card_le H labelCap).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (codes.1 (proposition72LastLayer ell)).lines_card_le) _) _))

end CodeData

/-! ## Numerical profiles -/

section Profile

variable {L : ℕ} (ell : PositiveCumulantLayerIndex L) (m rhoPrime s cap : ℕ)

private theorem positiveLayerIndex_card (n : ℕ) :
    Fintype.card (PositiveCumulantLayerIndex n) = n := by
  change Fintype.card (Finset.Icc 1 n) = n
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

private theorem lower_le_rhoPrime (p : KappaProfile ell m rhoPrime s cap) :
    (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), p.1.2.1 k) ≤ rhoPrime ∧
      (∑ k ∈ Finset.univ.erase (proposition72LastLayer ell), p.1.2.2.1 k) ≤ rhoPrime ∧
        p.1.2.2.2 ≤ rhoPrime := by
  have accounting := p.2.2.1
  refine ⟨?_, ?_, ?_⟩ <;> omega

private def profileCoordinates (p : KappaProfile ell m rhoPrime s cap) :
    (PositiveCumulantLayerIndex ell.1 → Fin (m + 1)) ×
      (PositiveCumulantLayerIndex ell.1 → Fin (rhoPrime + cap + 1)) ×
        (PositiveCumulantLayerIndex ell.1 → Fin (rhoPrime + s + 1)) × Fin (rhoPrime + 1) :=
  (fun k => ⟨p.1.1 k, Nat.lt_succ_of_le ((Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (PositiveCumulantLayerIndex ell.1))) =>
        Nat.zero_le (p.1.1 j)) (Finset.mem_univ k)).trans_eq p.2.1)⟩,
    fun k => ⟨p.1.2.1 k, Nat.lt_succ_of_le (by
      by_cases atTop : k = proposition72LastLayer ell
      · subst atTop
        have := p.2.2.2.2
        omega
      · have single := Finset.single_le_sum
          (fun j (_ : j ∈ Finset.univ.erase (proposition72LastLayer ell)) =>
            Nat.zero_le (p.1.2.1 j)) (Finset.mem_erase.mpr ⟨atTop, Finset.mem_univ k⟩)
        have := (lower_le_rhoPrime ell m rhoPrime s cap p).1
        omega)⟩,
    fun k => ⟨p.1.2.2.1 k, Nat.lt_succ_of_le (by
      by_cases atTop : k = proposition72LastLayer ell
      · subst atTop
        have := p.2.2.2.1
        omega
      · have single := Finset.single_le_sum
          (fun j (_ : j ∈ Finset.univ.erase (proposition72LastLayer ell)) =>
            Nat.zero_le (p.1.2.2.1 j)) (Finset.mem_erase.mpr ⟨atTop, Finset.mem_univ k⟩)
        have := (lower_le_rhoPrime ell m rhoPrime s cap p).2.1
        omega)⟩,
    ⟨p.1.2.2.2, Nat.lt_succ_of_le (lower_le_rhoPrime ell m rhoPrime s cap p).2.2⟩)

private theorem profileCoordinates_injective :
    Function.Injective (profileCoordinates ell m rhoPrime s cap) := by
  intro first second same
  apply Subtype.ext
  apply Prod.ext
  · funext k
    exact congrArg (fun coordinates => (coordinates.1 k).val) same
  · apply Prod.ext
    · funext k
      exact congrArg (fun coordinates => (coordinates.2.1 k).val) same
    · apply Prod.ext
      · funext k
        exact congrArg (fun coordinates => (coordinates.2.2.1 k).val) same
      · exact congrArg (fun coordinates => coordinates.2.2.2.val) same

instance kappaProfile_finite : Finite (KappaProfile ell m rhoPrime s cap) :=
  Finite.of_injective _ (profileCoordinates_injective ell m rhoPrime s cap)

/-- All profiles are counted with their full coordinates. -/
theorem kappaProfile_card_le :
    Nat.card (KappaProfile ell m rhoPrime s cap) ≤
      (m + 1) ^ ell.1 * ((rhoPrime + cap + 1) ^ ell.1 * ((rhoPrime + s + 1) ^ ell.1 *
        (rhoPrime + 1))) := by
  have count := Nat.card_le_card_of_injective _ (profileCoordinates_injective ell m rhoPrime s cap)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    positiveLayerIndex_card] at count
  simpa only [Nat.card_eq_fintype_card] using count

end Profile

/-! ## The explicit power bound -/

/-- The logarithmic exponent of the code data: `2(e+2)(cap+1)` for the ranks
(including the top rank), `h+1` for the empty-count coordinates, `e` for root
subsets, `2e` for matchings, `2e+1` for the initial slot and `e+h+2` for the
partial label graph. -/
def kappaCodeExponent (e h cap : ℕ) : ℕ :=
  2 * (e + 2) * (cap + 1) + (h + 1) + e + 2 * e + (2 * e + 1) + (e + h + 2)

private theorem product_power_budget {ι : Type*} (S : Finset ι)
    (q : ℝ) (large : 1 ≤ q) (exponent budget : ℕ) (weight : ι → ℕ) (factor : ι → ℝ)
    (nonnegative : ∀ k ∈ S, 0 ≤ factor k)
    (individual : ∀ k ∈ S, factor k ≤ q ^ (exponent * weight k))
    (total : (∑ k ∈ S, weight k) ≤ budget) :
    (∏ k ∈ S, factor k) ≤ q ^ (exponent * budget) := by
  calc
    (∏ k ∈ S, factor k) ≤ ∏ k ∈ S, q ^ (exponent * weight k) :=
      Finset.prod_le_prod nonnegative individual
    _ = q ^ (exponent * ∑ k ∈ S, weight k) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ _ := pow_le_pow_right₀ large (Nat.mul_le_mul_left _ total)

section Power

variable {L : ℕ} (ell : PositiveCumulantLayerIndex L)
variable {m rhoPrime kappa cap P : ℕ} {H : Finset ℕ}

private theorem budget_le_mul (c x T : ℕ) (small : x ≤ T) : c * x ≤ c * T :=
  Nat.mul_le_mul_left _ small

/-- The layer codes of one profile: the atom constant, the ranks (lower ranks
in `ρ'`, the top rank at most `cap`) and the empty-count coordinates. -/
private theorem kappaCodes_card_le_power (p : KappaProfile ell m rhoPrime H.card cap)
    (q : ℝ) (large : 2 ≤ q) (e h : ℕ) (atoms : (m : ℝ) ≤ q ^ e)
    (labels : (H.card : ℝ) ≤ q ^ h) :
    (Nat.card {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
        p.1.1 p.1.2.1 p.1.2.2.1 P //
      (codes (proposition72LastLayer ell)).1.2.1 = H.card - kappa} : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ m * (q ^ (2 * (e + 2) * (rhoPrime + cap)) *
        q ^ (h + 1 + rhoPrime)) := by
  have one : 1 ≤ q := by linarith
  have qPowOne : ∀ n : ℕ, 1 ≤ q ^ n := fun n => one_le_pow₀ one
  obtain ⟨_, rootLower, _⟩ := lower_le_rhoPrime ell m rhoPrime H.card cap p
  have atomSum := p.2.1
  have topRoot := p.2.2.2.1
  have topRank := p.2.2.2.2
  have rankSum : (∑ k, p.1.2.1 k) ≤ rhoPrime + cap := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (proposition72LastLayer ell))]
    have extraLower := (lower_le_rhoPrime ell m rhoPrime H.card cap p).1
    omega
  have atomBound : ∀ k, (p.1.1 k : ℝ) ≤ q ^ e := fun k => by
    have single := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (PositiveCumulantLayerIndex ell.1))) =>
        Nat.zero_le (p.1.1 j)) (Finset.mem_univ k)
    rw [atomSum] at single
    exact (Nat.cast_le.mpr single).trans atoms
  have count := (Finite.card_subtype_le (fun codes : Proposition72LayerCodeFamily
      (PositiveCumulantLayerIndex ell.1) p.1.1 p.1.2.1 p.1.2.2.1 P =>
        (codes (proposition72LastLayer ell)).1.2.1 = H.card - kappa)).trans
    (proposition72LayerCodeFamily_card_le (PositiveCumulantLayerIndex ell.1)
      p.1.1 p.1.2.1 p.1.2.2.1 P)
  refine (Nat.cast_le (α := ℝ).mpr count).trans ?_
  have four : (4 : ℝ) ≤ q ^ 2 := by nlinarith
  have rankFactor : (∏ k, ((4 : ℝ) * p.1.1 k) ^ (2 * p.1.2.1 k)) ≤
      q ^ (2 * (e + 2) * (rhoPrime + cap)) := by
    apply product_power_budget Finset.univ q one (2 * (e + 2)) (rhoPrime + cap)
      (fun k => p.1.2.1 k) _ (fun _ _ => by positivity) _ rankSum
    intro k _
    have base : (4 : ℝ) * p.1.1 k ≤ q ^ (e + 2) := by
      calc
        _ ≤ q ^ 2 * q ^ e := mul_le_mul four (atomBound k) (by positivity) (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_comm]
    calc
      _ ≤ (q ^ (e + 2)) ^ (2 * p.1.2.1 k) := pow_le_pow_left₀ (by positivity) base _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have emptyFactor : (∏ k, ((p.1.2.2.1 k : ℝ) + 1)) ≤ q ^ (h + 1 + rhoPrime) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (proposition72LastLayer ell)), pow_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [topRoot]
      calc
        (H.card : ℝ) + 1 ≤ q ^ h + q ^ h := add_le_add labels (qPowOne h)
        _ = q ^ h * 2 := by ring
        _ ≤ q ^ h * q := mul_le_mul_of_nonneg_left large (by positivity)
        _ = q ^ (h + 1) := (pow_succ _ _).symm
    · have bound := product_power_budget (Finset.univ.erase (proposition72LastLayer ell)) q one 1
        rhoPrime (fun k => p.1.2.2.1 k) (fun k => (p.1.2.2.1 k : ℝ) + 1)
        (fun _ _ => by positivity)
        (fun k _ => by
          have count : (p.1.2.2.1 k : ℝ) + 1 ≤ (2 : ℝ) ^ p.1.2.2.1 k := by
            exact_mod_cast (p.1.2.2.1 k).lt_two_pow_self
          simpa only [one_mul] using count.trans (pow_le_pow_left₀ (by positivity) large _))
        rootLower
      simpa only [one_mul] using bound
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, atomSum,
    mul_assoc, show (26843545600000 : ℝ) = 3125 * 2 ^ 33 by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_mul rankFactor emptyFactor (by positivity)
    (by positivity)) (by positivity)

/-- The remaining coordinates over one fixed family of layer codes. -/
private theorem kappaFiber_card_le_power (p : KappaProfile ell m rhoPrime H.card cap)
    (q : ℝ) (large : 2 ≤ q) (e h : ℕ) (lines : (P : ℝ) ≤ q ^ e)
    (labels : (H.card : ℝ) ≤ q ^ h)
    (codes : {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
        p.1.1 p.1.2.1 p.1.2.2.1 P //
      (codes (proposition72LastLayer ell)).1.2.1 = H.card - kappa}) :
    (Nat.card ({roots : ∀ k, Proposition72RootSubsetChoices (codes.1 k).realized (p.1.2.2.1 k) //
        emptySlots (codes.1 (proposition72LastLayer ell)).realized ⊆
          (roots (proposition72LastLayer ell)).1} ×
      (∀ boundary : Proposition72CodeInterface ell, Proposition72MatchingGraphChoices
        (codes.1 (proposition72InterfaceLower ell boundary)).realized.Line
        (codes.1 (proposition72InterfaceUpper ell boundary)).realized.Line
        (p.1.2.2.1 (proposition72InterfaceLower ell boundary))) ×
      Proposition72CanonicalInitialLinkChoices (codes.1 (proposition72FirstLayer ell)).realized
        p.1.2.2.2 ×
      {graph : Finset ((codes.1 (proposition72LastLayer ell)).realized.Line × ℕ) //
        graph ⊆ Finset.univ ×ˢ H ∧ graph.card ≤ kappa + rhoPrime}) : ℝ) ≤
      (q ^ (e * rhoPrime) * q ^ (e * kappa)) * (q ^ (2 * e * rhoPrime) *
        (q ^ ((2 * e + 1) * rhoPrime) * q ^ ((e + h + 2) * (kappa + rhoPrime)))) := by
  have one : 1 ≤ q := by linarith
  have nonnegative : 0 ≤ q := by linarith
  have qPowOne : ∀ n : ℕ, 1 ≤ q ^ n := fun n => one_le_pow₀ one
  obtain ⟨_, rootLower, initialLe⟩ := lower_le_rhoPrime ell m rhoPrime H.card cap p
  have topRoot := p.2.2.2.1
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod]
  push_cast
  -- Root subsets.
  have rootCount := Nat.cast_le (α := ℝ).mpr
    (kappaRoots_card_le ell p.1.1 p.1.2.1 p.1.2.2.1 P (H.card - kappa) codes)
  push_cast at rootCount
  have rootFactor : ((∏ k ∈ Finset.univ.erase (proposition72LastLayer ell),
      (P : ℝ) ^ p.1.2.2.1 k) * (P : ℝ) ^ (p.1.2.2.1 (proposition72LastLayer ell) -
        (H.card - kappa))) ≤ q ^ (e * rhoPrime) * q ^ (e * kappa) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact product_power_budget (Finset.univ.erase (proposition72LastLayer ell)) q one e rhoPrime
        (fun k => p.1.2.2.1 k) _ (fun _ _ => by positivity)
        (fun k _ => (pow_le_pow_left₀ (by positivity) lines _).trans_eq (pow_mul _ _ _).symm)
        rootLower
    · have small : p.1.2.2.1 (proposition72LastLayer ell) - (H.card - kappa) ≤ kappa := by
        omega
      calc
        _ ≤ (q ^ e) ^ (p.1.2.2.1 (proposition72LastLayer ell) - (H.card - kappa)) :=
          pow_le_pow_left₀ (by positivity) lines _
        _ ≤ (q ^ e) ^ kappa := pow_le_pow_right₀ (qPowOne e) small
        _ = _ := (pow_mul _ _ _).symm
  -- Matchings.
  have matchingSum : (∑ boundary, p.1.2.2.1 (proposition72InterfaceLower ell boundary)) ≤
      rhoPrime := by
    have image : (∑ boundary, p.1.2.2.1 (proposition72InterfaceLower ell boundary)) =
        ∑ k ∈ Finset.univ.image (proposition72InterfaceLower ell), p.1.2.2.1 k :=
      (Finset.sum_image (fun first _ second _ same =>
        proposition72InterfaceLower_injective ell same)).symm
    have subset : Finset.univ.image (proposition72InterfaceLower ell) ⊆
        Finset.univ.erase (proposition72LastLayer ell) := by
      intro k member
      obtain ⟨boundary, _, rfl⟩ := Finset.mem_image.mp member
      refine Finset.mem_erase.mpr ⟨fun same => ?_, Finset.mem_univ _⟩
      have values := congrArg Subtype.val same
      have upper := (Finset.mem_Icc.mp boundary.2).2
      have lower := (Finset.mem_Icc.mp boundary.2).1
      change boundary.1 = ell.1 at values
      omega
    rw [image]
    exact (Finset.sum_le_sum_of_subset subset).trans rootLower
  have matchingCount : (Nat.card (∀ boundary : Proposition72CodeInterface ell,
      Proposition72MatchingGraphChoices
        (codes.1 (proposition72InterfaceLower ell boundary)).realized.Line
        (codes.1 (proposition72InterfaceUpper ell boundary)).realized.Line
        (p.1.2.2.1 (proposition72InterfaceLower ell boundary))) : ℝ) ≤
      q ^ (2 * e * rhoPrime) := by
    rw [Nat.card_pi, Nat.cast_prod]
    apply product_power_budget Finset.univ q one (2 * e) rhoPrime
      (fun boundary => p.1.2.2.1 (proposition72InterfaceLower ell boundary)) _
      (fun _ _ => by positivity) _ matchingSum
    intro boundary _
    have card := Nat.cast_le (α := ℝ).mpr ((proposition72MatchingGraphChoices_card_le
      (codes.1 (proposition72InterfaceLower ell boundary)).realized.Line
      (codes.1 (proposition72InterfaceUpper ell boundary)).realized.Line
      (p.1.2.2.1 (proposition72InterfaceLower ell boundary))).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul
        (codes.1 (proposition72InterfaceLower ell boundary)).lines_card_le
        (codes.1 (proposition72InterfaceUpper ell boundary)).lines_card_le) _))
    push_cast at card
    have base := mul_le_mul lines lines (by positivity) (pow_nonneg nonnegative e)
    calc
      _ ≤ _ := card
      _ ≤ (q ^ e * q ^ e) ^ p.1.2.2.1 (proposition72InterfaceLower ell boundary) :=
        pow_le_pow_left₀ (by positivity) base _
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring
  -- The initial slot.
  have initialCount := Nat.cast_le (α := ℝ).mpr
    (proposition72CanonicalInitialLinkChoices_card_le _ p.1.2.2.2 P
      (codes.1 (proposition72FirstLayer ell)).lines_card_le)
  push_cast at initialCount
  have initialFactor : ((P : ℝ) * P + 1) ^ p.1.2.2.2 ≤ q ^ ((2 * e + 1) * rhoPrime) := by
    have square : (P : ℝ) * P ≤ q ^ (2 * e) := by
      simpa only [two_mul, pow_add] using
        mul_le_mul lines lines (by positivity) (pow_nonneg nonnegative e)
    have base : (P : ℝ) * P + 1 ≤ q ^ (2 * e + 1) := by
      calc
        _ ≤ q ^ (2 * e) * 2 := by nlinarith [qPowOne (2 * e)]
        _ ≤ q ^ (2 * e) * q := mul_le_mul_of_nonneg_left large (pow_nonneg nonnegative _)
        _ = _ := (pow_succ _ _).symm
    calc
      _ ≤ (q ^ (2 * e + 1)) ^ p.1.2.2.2 := pow_le_pow_left₀ (by positivity) base _
      _ = q ^ ((2 * e + 1) * p.1.2.2.2) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one (Nat.mul_le_mul_left _ initialLe)
  -- The partial label graph.
  have labelCount := Nat.cast_le (α := ℝ).mpr ((labelGraphChoices_card_le H (kappa + rhoPrime)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (codes.1 (proposition72LastLayer ell)).lines_card_le) _) _)))
  push_cast at labelCount
  have labelFactor : ((kappa : ℝ) + rhoPrime + 1) * ((P : ℝ) * H.card + 1) ^ (kappa + rhoPrime) ≤
      q ^ ((e + h + 2) * (kappa + rhoPrime)) := by
    have countPart : (kappa : ℝ) + rhoPrime + 1 ≤ q ^ (kappa + rhoPrime) := by
      have count : (((kappa + rhoPrime : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (kappa + rhoPrime) := by
        exact_mod_cast (kappa + rhoPrime).lt_two_pow_self
      push_cast at count
      exact count.trans (pow_le_pow_left₀ (by positivity) large _)
    have base : (P : ℝ) * H.card + 1 ≤ q ^ (e + h + 1) := by
      have product : (P : ℝ) * H.card ≤ q ^ (e + h) := by
        rw [pow_add]
        exact mul_le_mul lines labels (by positivity) (pow_nonneg nonnegative e)
      calc
        _ ≤ q ^ (e + h) * 2 := by nlinarith [qPowOne (e + h)]
        _ ≤ q ^ (e + h) * q := mul_le_mul_of_nonneg_left large (pow_nonneg nonnegative _)
        _ = _ := (pow_succ _ _).symm
    calc
      _ ≤ q ^ (kappa + rhoPrime) * (q ^ (e + h + 1)) ^ (kappa + rhoPrime) :=
        mul_le_mul countPart (pow_le_pow_left₀ (by positivity) base _) (by positivity)
          (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  apply mul_le_mul (rootCount.trans rootFactor) _ (by positivity) (by positivity)
  apply mul_le_mul matchingCount _ (by positivity) (by positivity)
  exact mul_le_mul (initialCount.trans initialFactor) (labelCount.trans labelFactor)
    (by positivity) (by positivity)

/-- One profile of the reduced code data. -/
theorem kappaCodeData_card_le_power (p : KappaProfile ell m rhoPrime H.card cap)
    (q : ℝ) (large : 2 ≤ q) (e h : ℕ)
    (lines : (P : ℝ) ≤ q ^ e) (atoms : (m : ℝ) ≤ q ^ e) (labels : (H.card : ℝ) ≤ q ^ h) :
    (Nat.card (KappaCodeData ell p.1.1 p.1.2.1 p.1.2.2.1 P p.1.2.2.2 H (H.card - kappa)
        (kappa + rhoPrime)) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ m * q ^ (kappaCodeExponent e h cap * (rhoPrime + 1 + kappa)) := by
  have one : 1 ≤ q := by linarith
  have codesBound := kappaCodes_card_le_power ell (kappa := kappa) (P := P) p q large e h atoms
    labels
  have fiberBound := kappaFiber_card_le_power ell (kappa := kappa) p q large e h lines labels
  letI : Fintype {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
      p.1.1 p.1.2.1 p.1.2.2.1 P //
      (codes (proposition72LastLayer ell)).1.2.1 = H.card - kappa} := Fintype.ofFinite _
  have sigmaBound : (Nat.card (KappaCodeData ell p.1.1 p.1.2.1 p.1.2.2.1 P p.1.2.2.2 H
      (H.card - kappa) (kappa + rhoPrime)) : ℝ) ≤
      (Nat.card {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
        p.1.1 p.1.2.1 p.1.2.2.1 P //
        (codes (proposition72LastLayer ell)).1.2.1 = H.card - kappa} : ℝ) *
      ((q ^ (e * rhoPrime) * q ^ (e * kappa)) * (q ^ (2 * e * rhoPrime) *
        (q ^ ((2 * e + 1) * rhoPrime) * q ^ ((e + h + 2) * (kappa + rhoPrime))))) := by
    unfold KappaCodeData
    rw [Nat.card_sigma, Nat.cast_sum, Nat.card_eq_fintype_card]
    calc
      _ ≤ ∑ _codes : {codes : Proposition72LayerCodeFamily (PositiveCumulantLayerIndex ell.1)
          p.1.1 p.1.2.1 p.1.2.2.1 P //
          (codes (proposition72LastLayer ell)).1.2.1 = H.card - kappa},
          ((q ^ (e * rhoPrime) * q ^ (e * kappa)) * (q ^ (2 * e * rhoPrime) *
            (q ^ ((2 * e + 1) * rhoPrime) * q ^ ((e + h + 2) * (kappa + rhoPrime))))) :=
        Finset.sum_le_sum fun codes _ => fiberBound codes
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have exponent : 2 * (e + 2) * (rhoPrime + cap) + (h + 1 + rhoPrime) +
      (e * rhoPrime + e * kappa) + 2 * e * rhoPrime + (2 * e + 1) * rhoPrime +
        (e + h + 2) * (kappa + rhoPrime) ≤
      kappaCodeExponent e h cap * (rhoPrime + 1 + kappa) := by
    have rankT : 2 * (e + 2) * (rhoPrime + cap) ≤
        2 * (e + 2) * (cap + 1) * (rhoPrime + 1 + kappa) := by
      rw [mul_assoc (2 * (e + 2))]
      apply budget_le_mul
      nlinarith [Nat.zero_le (cap * rhoPrime), Nat.zero_le (cap * kappa)]
    have emptyT : h + 1 + rhoPrime ≤ (h + 1) * (rhoPrime + 1 + kappa) := by
      nlinarith [Nat.zero_le (h * rhoPrime), Nat.zero_le (h * kappa)]
    have rootT : e * rhoPrime + e * kappa ≤ e * (rhoPrime + 1 + kappa) := by
      rw [← Nat.mul_add]
      exact budget_le_mul _ _ _ (by omega)
    have matchingT : 2 * e * rhoPrime ≤ 2 * e * (rhoPrime + 1 + kappa) :=
      budget_le_mul _ _ _ (by omega)
    have initialT : (2 * e + 1) * rhoPrime ≤ (2 * e + 1) * (rhoPrime + 1 + kappa) :=
      budget_le_mul _ _ _ (by omega)
    have labelT : (e + h + 2) * (kappa + rhoPrime) ≤ (e + h + 2) * (rhoPrime + 1 + kappa) :=
      budget_le_mul _ _ _ (by omega)
    unfold kappaCodeExponent
    calc
      _ ≤ 2 * (e + 2) * (cap + 1) * (rhoPrime + 1 + kappa) +
          (h + 1) * (rhoPrime + 1 + kappa) + e * (rhoPrime + 1 + kappa) +
          2 * e * (rhoPrime + 1 + kappa) + (2 * e + 1) * (rhoPrime + 1 + kappa) +
          (e + h + 2) * (rhoPrime + 1 + kappa) := by omega
      _ = _ := by ring
  calc
    _ ≤ _ := sigmaBound
    _ ≤ ((3125 * 2 ^ 33 : ℝ) ^ m * (q ^ (2 * (e + 2) * (rhoPrime + cap)) *
          q ^ (h + 1 + rhoPrime))) *
        ((q ^ (e * rhoPrime) * q ^ (e * kappa)) * (q ^ (2 * e * rhoPrime) *
          (q ^ ((2 * e + 1) * rhoPrime) * q ^ ((e + h + 2) * (kappa + rhoPrime))))) :=
      mul_le_mul_of_nonneg_right codesBound (by positivity)
    _ = (3125 * 2 ^ 33 : ℝ) ^ m * q ^ (2 * (e + 2) * (rhoPrime + cap) + (h + 1 + rhoPrime) +
          (e * rhoPrime + e * kappa) + 2 * e * rhoPrime + (2 * e + 1) * rhoPrime +
            (e + h + 2) * (kappa + rhoPrime)) := by
      simp only [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one exponent) (by positivity)

/-- The complete reduced carrier for fixed `|M| = m`, `ρ'`, `κ` and roots `H`. -/
theorem kappaCountCarrier_card_le
    (q : ℝ) (large : 2 ≤ q) (e h profileExponent : ℕ)
    (lines : (P : ℝ) ≤ q ^ e) (atoms : (m : ℝ) ≤ q ^ e) (labels : (H.card : ℝ) ≤ q ^ h)
    (profiles : (Nat.card (KappaProfile ell m rhoPrime H.card cap) : ℝ) ≤ q ^ profileExponent) :
    Finite (KappaCountCarrier ell m rhoPrime kappa cap P H) ∧
      (Nat.card (KappaCountCarrier ell m rhoPrime kappa cap P H) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ m *
          q ^ ((kappaCodeExponent e h cap + profileExponent) * (rhoPrime + 1 + kappa)) := by
  have one : 1 ≤ q := by linarith
  refine ⟨by unfold KappaCountCarrier; infer_instance, ?_⟩
  letI : Fintype (KappaProfile ell m rhoPrime H.card cap) := Fintype.ofFinite _
  have perProfile := fun p : KappaProfile ell m rhoPrime H.card cap =>
    kappaCodeData_card_le_power ell (kappa := kappa) (P := P) p q large e h lines atoms labels
  unfold KappaCountCarrier
  rw [Nat.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _p : KappaProfile ell m rhoPrime H.card cap,
        (3125 * 2 ^ 33 : ℝ) ^ m * q ^ (kappaCodeExponent e h cap * (rhoPrime + 1 + kappa)) :=
      Finset.sum_le_sum fun p _ => perProfile p
    _ = (Nat.card (KappaProfile ell m rhoPrime H.card cap) : ℝ) *
        ((3125 * 2 ^ 33 : ℝ) ^ m * q ^ (kappaCodeExponent e h cap * (rhoPrime + 1 + kappa))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ q ^ (profileExponent * (rhoPrime + 1 + kappa)) *
        ((3125 * 2 ^ 33 : ℝ) ^ m * q ^ (kappaCodeExponent e h cap * (rhoPrime + 1 + kappa))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact profiles.trans (pow_le_pow_right₀ one (Nat.le_mul_of_pos_right _ (by omega)))
    _ = _ := by rw [mul_left_comm, ← pow_add, ← add_mul, Nat.add_comm profileExponent]

end Power

end
end Boltzmann.Estimates.Section15QuantitativeCount
