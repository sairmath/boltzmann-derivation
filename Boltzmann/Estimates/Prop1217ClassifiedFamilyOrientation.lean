module

public import Boltzmann.Estimates.Prop1217ClassifiedFamilyDenseLayer

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem raw_strong_symm {M : RawIncidence} {layers : LayerData M}
    {d : ℕ} {D : M.SplittingData d} {n n' : M.Atom}
    (strong : M.definition124IsStronglyDegenerate layers D n n') :
    M.definition124IsStronglyDegenerate layers D n' n := by
  obtain ⟨⟨adjacent, same⟩, e, e', free, free', fixing, position, velocity⟩ := strong
  refine ⟨⟨M.ovAdjacent_symm adjacent, same.symm⟩, e', e, ?_, ?_, fixing.symm, ?_, ?_⟩
  · simpa only [Finset.pair_comm n' n] using free'
  · simpa only [Finset.pair_comm n' n] using free
  · simpa only [dist_comm] using position
  · simpa only [dist_comm] using velocity

/-- Orient the real disjoint original family in its primitive direction.
Every original pair appears once; the original physical strong predicate
is preserved rather than replaced by a stronger goodness record. -/
theorem q1217_classified_original_family_orientation
    (source : MoleculeData) {d : ℕ} (D : source.incidence.SplittingData d)
    (pairs : Finset (Finset source.incidence.Atom))
    (classified : ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
      source.incidence.definition124IsStronglyDegenerate source.layers D n n' ∧
      (source.incidence.PrimitivePair source.layers n n' ∨
        source.incidence.PrimitivePair source.layers n' n))
    (apart : ∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) :
    ∃ oriented : Finset (source.incidence.Atom × source.incidence.Atom),
      oriented.card = pairs.card ∧ oriented.image pairAtoms = pairs ∧
      (∀ pr ∈ oriented,
        source.incidence.definition124IsStronglyDegenerate source.layers D pr.1 pr.2 ∧
        source.incidence.PrimitivePair source.layers pr.1 pr.2) ∧
      (∀ pr ∈ oriented, ∀ pr' ∈ oriented, pr ≠ pr' →
        Disjoint (pairAtoms pr) (pairAtoms pr')) := by
  classical
  let Index := {pair // pair ∈ pairs}
  have existsOrient (i : Index) : ∃ pr : source.incidence.Atom × source.incidence.Atom,
      pairAtoms pr = i.val ∧
      source.incidence.definition124IsStronglyDegenerate source.layers D pr.1 pr.2 ∧
      source.incidence.PrimitivePair source.layers pr.1 pr.2 := by
    obtain ⟨n, n', _different, carrier, strong, primitive⟩ := classified i.val i.property
    rcases primitive with forward | backward
    · exact ⟨(n, n'), carrier.symm, strong, forward⟩
    · refine ⟨(n', n), ?_, raw_strong_symm strong, backward⟩
      simpa only [pairAtoms, Finset.pair_comm n' n] using carrier.symm
  let orient (i : Index) := Classical.choose (existsOrient i)
  have spec (i : Index) := Classical.choose_spec (existsOrient i)
  have injective : Function.Injective orient := by
    intro i j h
    apply Subtype.ext
    exact (spec i).1.symm.trans ((congrArg pairAtoms h).trans (spec j).1)
  let oriented := (Finset.univ : Finset Index).image orient
  have sameCard : oriented.card = pairs.card := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ]
    exact Fintype.card_coe pairs
  have image : oriented.image pairAtoms = pairs := by
    ext pair
    constructor
    · intro member
      obtain ⟨pr, inOriented, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp inOriented
      rw [(spec i).1]
      exact i.property
    · intro member
      let i : Index := ⟨pair, member⟩
      exact Finset.mem_image.mpr ⟨orient i,
        Finset.mem_image_of_mem orient (Finset.mem_univ i), (spec i).1⟩
  refine ⟨oriented, sameCard, image, ?_, ?_⟩
  · intro pr member
    obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp member
    exact (spec i).2
  · intro pr member pr' member' different
    obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨j, _inUniv', rfl⟩ := Finset.mem_image.mp member'
    rw [(spec i).1, (spec j).1]
    exact apart i.val i.property j.val j.property (fun h => different
      (congrArg orient (Subtype.ext h)))

end Boltzmann.HardSphere
