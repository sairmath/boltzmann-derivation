module

public import Boltzmann.Estimates.Prop1217ActualFreeWeakAtoms
public import Boltzmann.Estimates.Prop1217ActualFreeWeakPairs

/-!
# Exact original weak-degeneracy count in a retained free region

The literal atom and unordered-pair images are bijections between the
original Definition 12.16 sets and their actual convex free-output sets.
The physical data, region, all pairs and numerical count remain the same.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual convex free carrier keeps exactly the original weak atoms
and all unordered weak pairs of any region contained in the selection. -/
theorem q1217_actual_free_convex_weak_count_eq
    (data : MoleculeData) (wf : data.WellFormed) (A S : Finset data.incidence.Atom)
    (inside : S ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let nativeD := p1218_actual_output_splittingData data wf A true D
    let retained := Finset.univ.filter (fun n => (atoms n).val ∈ S)
    free.incidence.definition1216WeakDegeneracyCount nativeD retained =
      data.incidence.definition1216WeakDegeneracyCount D S := by
  classical
  intro free atoms nativeD retained
  let M := data.incidence
  let decode := fun n : free.incidence.Atom => (atoms n).val
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  have lift (n : M.Atom) (member : n ∈ S) :
      ∃ native : free.incidence.Atom, native ∈ retained ∧ decode native = n := by
    let native := atoms.symm ⟨n, decide_eq_true (inside member)⟩
    have same : decode native = n := congrArg Subtype.val (atoms.apply_symm_apply _)
    refine ⟨native, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, same⟩
    change decode native ∈ S
    rwa [same]
  have atomCount : (free.incidence.definition1216WeaklyDegenerateAtoms nativeD retained).card =
      (M.definition1216WeaklyDegenerateAtoms D S).card := by
    apply Finset.card_bij (fun n _ => decode n)
    · intro n member
      obtain ⟨region, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
      exact definition1216_mem_weaklyDegenerateAtoms.mpr ⟨(Finset.mem_filter.mp region).2,
        (q1217_actual_free_convex_weak_atom_iff data wf A convex D n).mp weak⟩
    · intro a _ b _ same
      exact injective same
    · intro n member
      obtain ⟨region, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
      obtain ⟨native, nativeMember, same⟩ := lift n region
      refine ⟨native, definition1216_mem_weaklyDegenerateAtoms.mpr ⟨nativeMember, ?_⟩, same⟩
      apply (q1217_actual_free_convex_weak_atom_iff data wf A convex D native).mpr
      rwa [show (atoms native).val = n from same]
  have pairCount : (free.incidence.definition1216WeaklyDegeneratePairs nativeD retained).card =
      (M.definition1216WeaklyDegeneratePairs D S).card := by
    apply Finset.card_bij (fun pair _ => pair.image decode)
    · intro pair member
      obtain ⟨⟨subset, size⟩, a, ha, b, hb, weak⟩ := definition1216_mem_weaklyDegeneratePairs.mp member
      apply definition1216_mem_weaklyDegeneratePairs.mpr
      refine ⟨⟨?_, (Finset.card_image_of_injective pair injective).trans size⟩,
        decode a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        decode b, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        (q1217_actual_free_weak_pair_iff data wf A D a b).mp weak⟩
      intro c member
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp (subset hn)).2
    · intro a _ b _ same
      exact Finset.image_injective injective same
    · intro pair member
      obtain ⟨⟨subset, size⟩, a, ha, b, hb, weak⟩ := definition1216_mem_weaklyDegeneratePairs.mp member
      obtain ⟨x, hx, first⟩ := lift a (subset ha)
      obtain ⟨y, hy, second⟩ := lift b (subset hb)
      have different : x ≠ y := by
        intro equal
        exact weak.1 (first.symm.trans ((congrArg decode equal).trans second))
      have originalPair : ({a, b} : Finset M.Atom) = pair := by
        apply Finset.eq_of_subset_of_card_le
        · intro n member
          simp only [Finset.mem_insert, Finset.mem_singleton] at member
          rcases member with rfl | rfl
          · exact ha
          · exact hb
        · simp [size, weak.1]
      refine ⟨{x, y}, definition1216_mem_weaklyDegeneratePairs.mpr ⟨⟨?_, ?_⟩,
        x, by simp, y, by simp, ?_⟩, ?_⟩
      · intro n member
        simp only [Finset.mem_insert, Finset.mem_singleton] at member
        exact member.elim (fun equal => equal ▸ hx) (fun equal => equal ▸ hy)
      · simp [different]
      · apply (q1217_actual_free_weak_pair_iff data wf A D x y).mpr
        change M.definition1216WeaklyDegeneratePair D (decode x) (decode y)
        rwa [first, second]
      · simpa only [Finset.image_insert, Finset.image_singleton, first, second] using originalPair
  exact congrArg₂ Nat.add atomCount pairCount

end Boltzmann.HardSphere
