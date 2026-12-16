module

public import Boltzmann.Molecule.Cutting.ToyChildBound
public import Boltzmann.Molecule.Cutting.ToyDownTransport

/-!
# Section 15: the live-alternative-path port obstruction

Source: Lemma 12.6, page 135, reused in Proposition 15.1, page 185.
Two distinct surviving children occupy both original bottom ports; the
dual assertion holds for two parents. These statements do not suppose
goodness, primitivity, or absence of a fixed end as an input. They supply
the local incidence step in the nonprimitive-pair reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Two distinct live original children fill both bottom ports. -/
theorem section15_two_children_noBottom (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (bottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom}
    {a b c : M.Atom} (live : a ∈ S) (liveB : b ∈ S) (liveC : c ∈ S)
    (different : b ≠ c) (first : M.Parent a b) (second : M.Parent a c)
    (p : M.Port) (atAtom : M.portAtom p = a) (side : M.portSide p = .bottom) :
    M.portForm S p ≠ .nonemptyEnd .fixed := by
  obtain ⟨q, hq, sq, fq, eq⟩ := M.toy_child_live_bottom_port path acyclic allC live liveB first
  obtain ⟨r, hr, sr, fr, er⟩ := M.toy_child_live_bottom_port path acyclic allC live liveC second
  have distinct : q ≠ r := by
    intro same
    subst r
    exact different (path.eq_atom_of_edgeAtAtomOnSide eq er)
  have subset : ({q, r} : Finset M.Port) ⊆ M.bottomPortsAt a := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨(M.mem_bottomPortsAt a q).mpr ⟨hq, sq⟩,
      Finset.singleton_subset_iff.mpr ((M.mem_bottomPortsAt a r).mpr ⟨hr, sr⟩)⟩
  have ports : ({q, r} : Finset M.Port) = M.bottomPortsAt a :=
    Finset.eq_of_subset_of_card_le subset (by rw [M.card_bottomPortsAt bottom a]; simp [distinct])
  have member : p ∈ ({q, r} : Finset M.Port) :=
    ports.symm ▸ (M.mem_bottomPortsAt a p).mpr ⟨atAtom, side⟩
  rcases Finset.mem_insert.mp member with rfl | member
  · rw [fq]
    exact EdgeForm.noConfusion
  · have equal := Finset.mem_singleton.mp member
    rw [equal, fr]
    exact EdgeForm.noConfusion

/-- Two distinct live original parents fill both top ports. Reversal
is used only to prove the original port statement, not to replace data. -/
theorem section15_two_parents_noTop (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) {S : Finset M.Atom}
    {a b c : M.Atom} (live : a ∈ S) (liveB : b ∈ S) (liveC : c ∈ S)
    (different : b ≠ c) (first : M.Parent b a) (second : M.Parent c a)
    (p : M.Port) (atAtom : M.portAtom p = a) (side : M.portSide p = .top) :
    M.portForm S p ≠ .nonemptyEnd .fixed := by
  have reversed := M.toyReverse.section15_two_children_noBottom
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
    (M.toyReverse_twoBottomPorts top) live liveB liveC different
    ((M.toyReverse_parent a b).mpr first) ((M.toyReverse_parent a c).mpr second)
    p atAtom (by change (M.portSide p).toyReverse = .bottom; rw [side]; rfl)
  simpa only [M.toyReverse_portForm allC] using reversed

end
end Boltzmann.Molecule.RawIncidence
