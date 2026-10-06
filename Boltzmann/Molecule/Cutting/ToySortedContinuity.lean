module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Continuity of sorted coordinates on their original finite labels

Each permutation in this file is supplied on the original labels, and its
monotonicity is checked pointwise. Coordinatewise bounds survive sorting.
The proof counts actual sublevel sets and transports them by the supplied
permutations; it never constructs a correspondence from equal cardinalities.
This gives continuous ordered coordinates even when the sorting permutation
changes at a crossing. It makes no assertion about velocity continuity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

private theorem toy_count_below_permutation {N : ℕ} (f : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (a : ℝ) :
    ((Finset.univ : Finset (Fin N)).filter fun i => f (σ i) ≤ a).card =
      ((Finset.univ : Finset (Fin N)).filter fun i => f i ≤ a).card := by
  classical
  have h := Finset.filter_map (s := (Finset.univ : Finset (Fin N)))
    (f := σ.toEmbedding) (p := fun i => f i ≤ a)
  have hc := congrArg Finset.card h
  simpa only [Finset.map_univ_equiv, Finset.card_map, Function.comp_def,
    Equiv.toEmbedding_apply] using hc.symm

/-- Pointwise bounds between original coordinates give bounds between the
same ranks after either supplied, genuinely sorting permutation. -/
theorem toy_sorted_coordinates_le {N : ℕ} (f g : Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) (hf : Monotone (f ∘ σ))
    (hg : Monotone (g ∘ τ)) (hfg : ∀ i, f i ≤ g i) (r : Fin N) :
    f (σ r) ≤ g (τ r) := by
  classical
  apply (Tuple.lt_card_le_iff_apply_le_of_monotone hf).mp
  have hr := (Tuple.lt_card_le_iff_apply_le_of_monotone hg
    (j := r) (a := g (τ r))).mpr le_rfl
  simp only [Function.comp_def] at hr ⊢
  rw [toy_count_below_permutation] at hr ⊢
  apply lt_of_lt_of_le hr
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hfg i).trans hi

/-- A uniform bound on changes of the original coordinates gives the same
bound at every sorted rank, including ties and changes of permutation. -/
theorem toy_sorted_coordinates_abs_sub_le {N : ℕ} (f g : Fin N → ℝ)
    (σ τ : Equiv.Perm (Fin N)) (hf : Monotone (f ∘ σ))
    (hg : Monotone (g ∘ τ)) (δ : ℝ) (hfg : ∀ i, |f i - g i| ≤ δ)
    (r : Fin N) : |f (σ r) - g (τ r)| ≤ δ := by
  have hupper := toy_sorted_coordinates_le f (fun i => g i + δ) σ τ hf
    (fun _ _ h => add_le_add (hg h) le_rfl)
    (fun i => by have := (abs_le.mp (hfg i)).2; linarith) r
  have hlower := toy_sorted_coordinates_le g (fun i => f i + δ) τ σ hg
    (fun _ _ h => add_le_add (hf h) le_rfl)
    (fun i => by have := (abs_le.mp (hfg i)).1; linarith) r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sorting a finite family of continuous real coordinates produces a
continuous coordinate at each rank. The permutations need not be continuous. -/
theorem toy_sorted_coordinates_continuous {T : Type*} [TopologicalSpace T]
    {N : ℕ} (f : T → Fin N → ℝ) (σ : T → Equiv.Perm (Fin N))
    (hf : ∀ i, Continuous (fun t => f t i))
    (hs : ∀ t, Monotone (f t ∘ σ t)) (r : Fin N) :
    Continuous (fun t => f t (σ t r)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hall : ∀ i : Fin N, ∀ᶠ t in nhds t₀, dist (f t i) (f t₀ i) < ε / 2 :=
    fun i => Metric.tendsto_nhds.mp (hf i).continuousAt (ε / 2) hhalf
  filter_upwards [Filter.eventually_all.mpr hall] with t ht
  rw [Real.dist_eq]
  apply lt_of_le_of_lt
    (toy_sorted_coordinates_abs_sub_le (f t) (f t₀) (σ t) (σ t₀)
      (hs t) (hs t₀) (ε / 2) (fun i => ?_) r)
  · linarith
  · simpa only [Real.dist_eq] using (ht i).le

end Boltzmann.Molecule
