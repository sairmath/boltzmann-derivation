module

public import Boltzmann.Molecule.Section15Transversal

/-!
# Section 15: exact rank of a one-bond atom extension

Locked source: arXiv:2408.07818v3, printed page 181, proof of
Proposition 15.4 (4). This file proves the actual graph-counting step: adding
an outside atom with exactly one original bond to a connected region changes
both the original bond count and the atom count by one, leaving the literal
Definition 3.13 recollision number unchanged. Selection of a transversal
extension is a separate issue; it is not assumed in these counting theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A nonempty connected actual atom set has exactly one induced bond
component, using the existing component quotient rather than an edge count. -/
theorem section15_bondComponentNumber_eq_one {A : Finset M.Atom}
    (hne : A.Nonempty) (hc : (M.bondSimpleGraph A).Preconnected) :
    M.bondComponentNumber A = 1 := by
  classical
  obtain ⟨a, ha⟩ := hne
  unfold bondComponentNumber
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨M.atomBondComponent A ⟨a, ha⟩, ?_⟩
  intro c
  refine Quotient.inductionOn c ?_
  intro b
  apply Quotient.sound
  exact (M.bondSimpleGraph_reachable_iff A _ _).mp (hc b ⟨a, ha⟩)

/-- An atom joined by an actual bond to a connected set has connected
singleton extension, with all paths restricted to that extension. -/
theorem section15_insert_preconnected {A : Finset M.Atom} {n a : M.Atom}
    (ha : a ∈ A) (hna : M.BondAdjacent n a)
    (hc : (M.bondSimpleGraph A).Preconnected) :
    (M.bondSimpleGraph (insert n A)).Preconnected := by
  have hsub : A ⊆ insert n A := Finset.subset_insert _ _
  have hr (b : M.AtomIn (insert n A)) :
      M.SameBondComponentWithin (insert n A) ⟨a, hsub ha⟩ b := by
    rcases Finset.mem_insert.mp b.2 with hbn | hbA
    · have hab : M.BondAdjacent a b.1 := by rw [hbn]; exact M.bondAdjacent_symm hna
      exact Relation.EqvGen.rel _ _ hab
    · exact section15SameBondComponent_mono hsub
        ((M.bondSimpleGraph_reachable_iff A _ _).mp (hc ⟨a, ha⟩ ⟨b.1, hbA⟩))
  intro b c
  exact (M.bondSimpleGraph_reachable_iff _ b c).mpr
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hr b)) (hr c))

/-- The actual induced bonds after a one-bond extension consist precisely
of the old bond identities and the one new bond identity. Directed
acyclicity excludes a self-loop at the added atom. -/
theorem section15_bondsWithin_insert (h : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) {A : Finset M.Atom} {n : M.Atom}
    {e : M.BondEdge} (he : M.Section15BondTo h A n e)
    (hunique : ∀ f, M.Section15BondTo h A n f → f = e) :
    M.bondsWithin h (insert n A) = insert e (M.bondsWithin h A) := by
  ext f
  constructor
  · intro hf
    obtain ⟨hp, hc⟩ := (M.mem_bondsWithin h (insert n A) f).mp hf
    rcases Finset.mem_insert.mp hp with hp | hp <;>
      rcases Finset.mem_insert.mp hc with hc | hc
    · have hself : M.Parent n n := by
        have hh := h.parentVia_endpoints f
        rw [hp, hc] at hh
        exact ⟨f.1, hh⟩
      exact False.elim ((hacyclic.parent_ne hself) rfl)
    · exact Finset.mem_insert.mpr (Or.inl (hunique f (Or.inl ⟨hp, hc⟩)))
    · exact Finset.mem_insert.mpr (Or.inl (hunique f (Or.inr ⟨hc, hp⟩)))
    · exact Finset.mem_insert.mpr (Or.inr ((M.mem_bondsWithin h A f).mpr ⟨hp, hc⟩))
  · intro hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · apply (M.mem_bondsWithin h (insert n A) f).mpr
      rcases he with ⟨hp, hc⟩ | ⟨hc, hp⟩
      · exact ⟨Finset.mem_insert.mpr (Or.inl hp), Finset.mem_insert_of_mem hc⟩
      · exact ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert.mpr (Or.inl hc)⟩
    · obtain ⟨hp, hc⟩ := (M.mem_bondsWithin h A f).mp hf
      exact (M.mem_bondsWithin h (insert n A) f).mpr
        ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem hc⟩

/-- Proposition 15.4 (4)'s exact local rank calculation. The original bond
count increases by one, including its multiplicities; hence the original
integer-valued recollision number is unchanged. -/
theorem section15_recollisionNumber_insert_one_bond (h : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) {A : Finset M.Atom} {n : M.Atom}
    (hn : n ∉ A) (hc : (M.bondSimpleGraph A).Preconnected)
    {e : M.BondEdge} (he : M.Section15BondTo h A n e)
    (hunique : ∀ f, M.Section15BondTo h A n f → f = e) :
    M.recollisionNumber h (insert n A) = M.recollisionNumber h A := by
  obtain ⟨a, ha, hna⟩ := M.section15BondTo_adjacent h he
  have hcompA := section15_bondComponentNumber_eq_one ⟨a, ha⟩ hc
  have hcompB := section15_bondComponentNumber_eq_one
    (Finset.insert_nonempty n A) (section15_insert_preconnected ha hna hc)
  have hne : e ∉ M.bondsWithin h A := by
    intro hm
    obtain ⟨hp, hc⟩ := (M.mem_bondsWithin h A e).mp hm
    rcases he with ⟨he, _⟩ | ⟨he, _⟩
    · exact hn (he ▸ hp)
    · exact hn (he ▸ hc)
  have hb : M.bondNumberWithin h (insert n A) = M.bondNumberWithin h A + 1 := by
    unfold bondNumberWithin
    rw [M.section15_bondsWithin_insert h hacyclic he hunique, Finset.card_insert_of_notMem hne]
  simp only [recollisionNumber, hb, Finset.card_insert_of_notMem hn, hcompA, hcompB]
  omega

/-- If `X₀(A)` is empty, an outside atom attached to `A` has exactly one
original attaching bond. This derives uniqueness from the actual closure
definition instead of assuming a simple graph. -/
theorem section15_unique_bond_of_XZero_empty (h : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (hzero : M.section15XZero h A = ∅)
    {n : M.Atom} (hn : n ∉ A) {e : M.BondEdge}
    (he : M.Section15BondTo h A n e) :
    ∀ f, M.Section15BondTo h A n f → f = e := by
  intro f hf
  by_contra hne
  have hmem : n ∈ M.section15XZero h A :=
    (M.mem_section15XZero h A n).mpr ⟨hn, f, e, hne, hf, he⟩
  simp only [hzero, Finset.notMem_empty] at hmem

end
end Boltzmann.Molecule.RawIncidence
