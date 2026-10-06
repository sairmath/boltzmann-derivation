module

public import Boltzmann.Molecule.Section15Transversal

/-!
# Section 15: valence and one-step transversal closure

Locked source: arXiv:2408.07818v3, printed pages 180–181,
Proposition 15.4 (2)–(3). Two distinct bonds on the same side exhaust the
two original ports on that side. This finite-incidence fact is the reason
that closure atoms have no remaining child, respectively parent, outside
the region that activated them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Two distinct original bonds exhaust the two ports at an atom on a
given side. The conclusion is equality of original bond identities. -/
theorem section15_two_side_bonds_exhaust (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {n : M.Atom} (side : Side) {e f g : M.BondEdge} (hef : e ≠ f)
    (he : M.portAtom (h.portOnSide e side) = n)
    (hf : M.portAtom (h.portOnSide f side) = n)
    (hg : M.portAtom (h.portOnSide g side) = n) : g = e ∨ g = f := by
  have hne : h.portOnSide e side ≠ h.portOnSide f side := by
    intro hp
    apply hef
    apply Subtype.ext
    simpa only [h.portEdge_portOnSide] using congrArg M.portEdge hp
  have hmem (b : M.BondEdge) (hb : M.portAtom (h.portOnSide b side) = n) :
      h.portOnSide b side ∈ M.portsAtAtomOnSide n side :=
    (M.mem_portsAtAtomOnSide n side _).mpr ⟨hb, h.portSide_portOnSide b side⟩
  have hsub : ({h.portOnSide e side, h.portOnSide f side} : Finset M.Port) ⊆
      M.portsAtAtomOnSide n side := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmem e he
    · exact hmem f hf
  have hcard : (M.portsAtAtomOnSide n side).card = 2 := by
    cases side with
    | top => exact htop n
    | bottom => exact hbottom n
  have heq : ({h.portOnSide e side, h.portOnSide f side} : Finset M.Port) =
      M.portsAtAtomOnSide n side := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_pair hne, hcard]
  have hgmem := hmem g hg
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hgmem
  rcases hgmem with hp | hp
  · left
    apply Subtype.ext
    simpa only [h.portEdge_portOnSide] using congrArg M.portEdge hp
  · right
    apply Subtype.ext
    simpa only [h.portEdge_portOnSide] using congrArg M.portEdge hp

/-- When two child bonds activate an atom, all its children are already
in the activating set; this is derived from actual atomic valence. -/
theorem section15TwoChildrenIn_all_children (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {n a : M.Atom} (hn : M.Section15TwoChildrenIn h A n)
    (hna : M.Parent n a) : a ∈ A := by
  obtain ⟨e, f, hef, he, hf⟩ := hn
  obtain ⟨g, hgn, hga⟩ := (h.parent_iff_exists_bondEdge n a).mp hna
  have hge : g = e ∨ g = f := M.section15_two_side_bonds_exhaust
    h htop hbottom .bottom hef he.1 hf.1 hgn.symm
  rcases hge with rfl | rfl
  · exact hga ▸ he.2
  · exact hga ▸ hf.2

/-- The parent version of the same actual two-port exhaustion argument. -/
theorem section15TwoParentsIn_all_parents (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} {n a : M.Atom} (hn : M.Section15TwoParentsIn h A n)
    (han : M.Parent a n) : a ∈ A := by
  obtain ⟨e, f, hef, he, hf⟩ := hn
  obtain ⟨g, hga, hgn⟩ := (h.parent_iff_exists_bondEdge a n).mp han
  have hge : g = e ∨ g = f := M.section15_two_side_bonds_exhaust
    h htop hbottom .top hef he.1 hf.1 hgn.symm
  rcases hge with rfl | rfl
  · exact hga ▸ he.2
  · exact hga ▸ hf.2

/-- The original witness induces an actual transversal decomposition after
adjoining `X₀(A)`: remove the activated atoms from each of its two parts.
Parent exclusion for newly activated atoms follows from the two original
ports, rather than from a new closure hypothesis. -/
def Section15TransversalWitness.closeZero {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) :
    M.Section15TransversalWitness (M.section15XZero h A ∪ A) where
  plus := w.plus \ M.section15XZero h A
  minus := w.minus \ M.section15XZero h A
  disjoint := Finset.disjoint_left.mpr fun _ hp hm =>
    (Finset.disjoint_left.mp w.disjoint) (Finset.mem_sdiff.mp hp).1
      (Finset.mem_sdiff.mp hm).1
  cover := by
    ext n
    have hc : n ∈ w.plus ∨ n ∈ w.minus ↔ n ∉ A := by
      have hc := congrArg (fun S : Finset M.Atom => n ∈ S) w.cover
      simpa using hc
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  minus_not_parent := by
    intro a ha b hb hab
    obtain ⟨ham, haX⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hbX | hbA
      · have hbnotA := ((M.mem_section15XZero h A b).mp hbX).1
        rcases w.mem_plus_or_minus hbnotA with hbp | hbm
        · exact w.minus_not_parent a ham b (Finset.mem_union_right _ hbp) hab
        · have hbminus : b ∈ M.section15XMinusZero h A := by
            rw [M.section15XMinusZero_eq h w]
            exact Finset.mem_inter.mpr ⟨hbX, hbm⟩
          have hparents := (Finset.mem_filter.mp hbminus).2.2
          exact w.minus_not_mem ham
            (M.section15TwoParentsIn_all_parents h htop hbottom hparents hab)
      · exact w.minus_not_parent a ham b (Finset.mem_union_left _ hbA) hab
    · exact w.minus_not_parent a ham b
        (Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1) hab
  base_not_parent := by
    intro a ha b hb hab
    obtain ⟨hbp, _⟩ := Finset.mem_sdiff.mp hb
    rcases Finset.mem_union.mp ha with haX | haA
    · have hanotA := ((M.mem_section15XZero h A a).mp haX).1
      rcases w.mem_plus_or_minus hanotA with hap | ham
      · have haplus : a ∈ M.section15XPlusZero h A := by
          rw [M.section15XPlusZero_eq h w]
          exact Finset.mem_inter.mpr ⟨haX, hap⟩
        have hchildren := (Finset.mem_filter.mp haplus).2.2
        exact w.plus_not_mem hbp
          (M.section15TwoChildrenIn_all_children h htop hbottom hchildren hab)
      · exact w.minus_not_parent a ham b (Finset.mem_union_right _ hbp) hab
    · exact w.base_not_parent a haA b hbp hab

/-- One more printed stage, after adjoining the base, is exactly one
application of the actual two-bond activation operation. -/
theorem section15XStage_succ_union (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) :
    M.section15XStage h A (q + 1) ∪ A =
      M.section15XZero h (M.section15XStage h A q ∪ A) ∪
        (M.section15XStage h A q ∪ A) := by
  ext n
  simp only [Finset.mem_union, M.mem_section15XStage_succ, M.mem_section15XZero]
  tauto

/-- All finite stages adjoined to a transversal base remain transversal.
This uses only the actual two top and two bottom ports at each atom. -/
theorem section15XStage_union_transversal (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (hA : M.Section15IsTransversal A) (q : ℕ) :
    M.Section15IsTransversal (M.section15XStage h A q ∪ A) := by
  induction q with
  | zero =>
    obtain ⟨w⟩ := hA
    exact ⟨w.closeZero h htop hbottom⟩
  | succ q ih =>
    rw [M.section15XStage_succ_union h A q]
    obtain ⟨w⟩ := ih
    exact ⟨w.closeZero h htop hbottom⟩

/-- Proposition 15.4 (3), preservation of transversality for the actual
union `X(A) ∪ A`. It follows from finite stabilization and the proved
one-step two-port argument; it is not supplied as an interface assumption. -/
theorem section15X_union_transversal (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (hA : M.Section15IsTransversal A) :
    M.Section15IsTransversal (M.section15X h A ∪ A) := by
  obtain ⟨q, hq⟩ := M.section15X_finite_stabilization h A
  rw [← hq]
  exact M.section15XStage_union_transversal h htop hbottom hA q

end
end Boltzmann.Molecule.RawIncidence
