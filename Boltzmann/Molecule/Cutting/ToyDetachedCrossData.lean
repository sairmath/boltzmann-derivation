module

public import Boltzmann.Molecule.Cutting.ToyThreeCompOne

/-!
# Original cross data after removing detached lower components

Removing whole lower components without upper adjacency retains every
original cross-bond identity and each original upper fiber. Connectivity
between the surviving lower endpoints is unchanged, by actual path
restriction to the closed complement. This is an identity of existing
carriers, not a claim about a global cutting execution or its fixed ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Detached lower components can be removed without changing original
cross bonds, their individual fibers, X, two-connections, or connectivity
of surviving lower endpoints. All identities precede any count comparison. -/
theorem toy_detached_removal_preserves_cross_data (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (components : Finset (M.BondComponent D))
    (hdetached : ∀ c ∈ components, ∀ a ∈ M.toyBondComponentAtoms D c,
      ∀ b ∈ U, ¬ M.BondAdjacent a b) :
    let R := D \ M.toySelectedComponentAtoms D components
    M.toyCrossBonds orientation U R = M.toyCrossBonds orientation U D ∧
    (∀ atom, M.toyCrossAt orientation U R atom = M.toyCrossAt orientation U D atom) ∧
    M.toyX orientation U R = M.toyX orientation U D ∧
    M.toyTwoConnections orientation U R = M.toyTwoConnections orientation U D ∧
    (∀ a b : M.AtomIn R,
      M.SameBondComponentWithin R a b ↔
        M.SameBondComponentWithin D
          ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
          ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩) := by
  classical
  let R := D \ M.toySelectedComponentAtoms D components
  have hcross : M.toyCrossBonds orientation U R = M.toyCrossBonds orientation U D := by
    ext edge
    rw [M.mem_toyCrossBonds, M.mem_toyCrossBonds]
    constructor
    · rintro ⟨hu, hd⟩
      exact ⟨hu, (Finset.mem_sdiff.mp hd).1⟩
    · rintro ⟨hu, hd⟩
      refine ⟨hu, Finset.mem_sdiff.mpr ⟨hd, ?_⟩⟩
      intro hremoved
      let c := M.atomBondComponent D ⟨orientation.childAtom edge, hd⟩
      have hc : c ∈ components :=
        (M.mem_toySelectedComponentAtoms D components ⟨orientation.childAtom edge, hd⟩).mp hremoved
      have hchild : orientation.childAtom edge ∈ M.toyBondComponentAtoms D c :=
        (M.toy_mem_bondComponentAtoms D c ⟨orientation.childAtom edge, hd⟩).mpr rfl
      exact hdetached c hc _ hchild _ hu (Or.inr ⟨edge.val, orientation.parentVia_endpoints edge⟩)
  have hfibers : ∀ atom, M.toyCrossAt orientation U R atom = M.toyCrossAt orientation U D atom := by
    intro atom
    simp only [toyCrossAt, hcross]
  refine ⟨hcross, hfibers, ?_, ?_, ?_⟩
  · change M.toyX orientation U R = _
    simp only [toyX, hfibers]
  · change M.toyTwoConnections orientation U R = _
    simp only [toyTwoConnections, hfibers]
  · intro a b
    constructor
    · exact toy_sameBondComponent_mono Finset.sdiff_subset
    · intro hab
      apply M.toy_sameBondComponent_restrict_closed ?_ hab a.property b.property
      intro first hfirst second hsecond hadj
      refine Finset.mem_sdiff.mpr ⟨hsecond, ?_⟩
      intro hremoved
      exact (Finset.mem_sdiff.mp hfirst).2
        (M.toySelectedComponentAtoms_closed D components hremoved
          (Finset.mem_sdiff.mp hfirst).1 (M.bondAdjacent_symm hadj))

end Boltzmann.Molecule.RawIncidence
