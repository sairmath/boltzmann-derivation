module

public import Boltzmann.Estimates.Prop1217ActualClassifiedPairFamily
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Select an actual original physical layer of the classified final family.
The density follows from finite fibers; it is not an additional estimate. -/
theorem q1217_classified_family_original_dense_layer
    (source : MoleculeData) {d : ℕ} (D : source.incidence.SplittingData d)
    (pairs : Finset (Finset source.incidence.Atom))
    (classified : ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
      source.incidence.definition124IsStronglyDegenerate source.layers D n n' ∧
      (source.incidence.PrimitivePair source.layers n n' ∨
        source.incidence.PrimitivePair source.layers n' n))
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    ∃ layer : AtomLayer source.layers.bounds,
      ∃ selected : Finset (Finset source.incidence.Atom),
        selected ⊆ pairs ∧ pairs.card ≤ L * selected.card ∧
        (∀ pair ∈ selected, ∀ atom ∈ pair, source.layers.atomLayer atom = layer) ∧
        (∀ pair ∈ selected, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
          source.incidence.definition124IsStronglyDegenerate source.layers D n n' ∧
          (source.incidence.PrimitivePair source.layers n n' ∨
            source.incidence.PrimitivePair source.layers n' n)) := by
  let tag : Finset source.incidence.Atom → AtomLayer source.layers.bounds := fun pair =>
    if h : pair.Nonempty then source.layers.atomLayer (Classical.choose h)
    else source.layers.bounds.bottom
  have uniform (pair : Finset source.incidence.Atom) (member : pair ∈ pairs)
      (atom : source.incidence.Atom) (belongs : atom ∈ pair) :
      source.layers.atomLayer atom = tag pair := by
    obtain ⟨n, n', _different, carrier, strong, _primitive⟩ := classified pair member
    have nonempty : pair.Nonempty := ⟨atom, belongs⟩
    have chosen : Classical.choose nonempty ∈ pair := Classical.choose_spec nonempty
    have same : source.layers.atomLayer n = source.layers.atomLayer n' := strong.1.2
    have onLayer : ∀ a ∈ pair, source.layers.atomLayer a = source.layers.atomLayer n := by
      intro a ha
      simp only [carrier, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rfl
      · exact same.symm
    simpa only [tag, dite_eq_left nonempty] using (onLayer atom belongs).trans (onLayer _ chosen).symm
  have layers : Fintype.card (AtomLayer source.layers.bounds) ≤ L := by
    let encode (layer : AtomLayer source.layers.bounds) : Fin L := ⟨layer.val - 1, by
      have low := AtomLayer.lower_le layer
      have high := AtomLayer.le_upper layer
      omega⟩
    have inj : Function.Injective encode := by
      intro a b h
      have hval := congrArg Fin.val h
      have lowA := AtomLayer.lower_le a
      have lowB := AtomLayer.lower_le b
      apply Subtype.ext
      change a.val - 1 = b.val - 1 at hval
      omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode inj
  obtain ⟨layer, _layerMem, maximal⟩ := Finset.exists_max_image
    (Finset.univ : Finset (AtomLayer source.layers.bounds))
    (fun ell => (pairs.filter fun pair => tag pair = ell).card)
    ⟨source.layers.bounds.bottom, Finset.mem_univ _⟩
  let selected := pairs.filter fun pair => tag pair = layer
  have sum : pairs.card = ∑ ell : AtomLayer source.layers.bounds,
      (pairs.filter fun pair => tag pair = ell).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have density : pairs.card ≤ L * selected.card := by
    calc
      pairs.card = ∑ ell : AtomLayer source.layers.bounds,
          (pairs.filter fun pair => tag pair = ell).card := sum
      _ ≤ ∑ _ell : AtomLayer source.layers.bounds, selected.card :=
        Finset.sum_le_sum (fun ell member => maximal ell member)
      _ = Fintype.card (AtomLayer source.layers.bounds) * selected.card := by simp
      _ ≤ L * selected.card := Nat.mul_le_mul_right _ layers
  refine ⟨layer, selected, Finset.filter_subset _ _, density, ?_, ?_⟩
  · intro pair member atom belongs
    have flags := Finset.mem_filter.mp member
    exact (uniform pair flags.1 atom belongs).trans flags.2
  · intro pair member
    exact classified pair (Finset.mem_filter.mp member).1

end Boltzmann.HardSphere
