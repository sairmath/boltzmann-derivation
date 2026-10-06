module

public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessBoundary
public import Boltzmann.Molecule.Cutting.ToyThreeCompRun

/-!
# MAINTR preprocessing and the genuine loss of an original base atom

Locked source: arXiv:2408.07818v3, Definition 15.9, Option 2, page 184,
and its nonempty-upper-closure application on page 186. A nonempty upper
closure has a genuine initial two-connection. Removing that upper atom
either removes an original base neighbor during the degree-two cascade,
or leaves that neighbor in the actual degree-three seed Z. Cutting a set
containing Z therefore removes an original base atom in either case.

This supplies a geometric progress fact for the literal central core; it
does not postulate the final degree invariant or claim Proposition 15.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- An empty initial upper activation cannot produce later upper stages. -/
theorem section15XPlusStage_empty_of_zero_empty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (zeroEmpty : M.section15XPlusZero orientation A = ∅) (q : ℕ) :
    M.section15XPlusStage orientation A q = ∅ := by
  induction q with
  | zero => exact zeroEmpty
  | succ q ih =>
      simpa only [section15XPlusStage, ih, Finset.notMem_empty, false_or,
        Finset.empty_union, section15XPlusZero] using zeroEmpty

/-- The source's large or nonempty upper closure always has an actual
initial two-connection; no activation is supplied independently. -/
theorem section15XPlusZero_nonempty_of_XPlus_nonempty (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (upper : (M.section15XPlus orientation A).Nonempty) :
    (M.section15XPlusZero orientation A).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro empty
  obtain ⟨n, member⟩ := upper
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  rw [M.section15XPlusStage_empty_of_zero_empty orientation A empty q] at stage
  exact Finset.notMem_empty _ stage

/-- A removed original neighbor forces an actual surviving base atom to
have degree three, or the base atom has already been removed. -/
theorem section15MaintrPreprocess_neighbor_removed_or_seed (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {a q : M.Atom} (inBase : a ∈ A)
    (inUpperSeed : q ∈ M.section15XPlusZero orientation A)
    (adjacent : M.BondAdjacent a q) :
    a ∉ (M.section15MaintrPreprocess orientation A).2 ∨
      a ∈ M.section15MaintrPreprocessZ orientation A := by
  by_cases live : a ∈ (M.section15MaintrPreprocess orientation A).2
  · have removed : q ∉ (M.section15MaintrPreprocess orientation A).2 := by
      rw [M.section15MaintrPreprocess_remaining orientation A]
      exact fun member => (Finset.mem_sdiff.mp member).2
        (Finset.mem_union_left _ inUpperSeed)
    have upper := M.toy_degree_le_three_of_missing_neighbor path acyclic allC top bottom
      (Finset.mem_univ a) (Finset.mem_univ q) removed adjacent
    have degrees := M.section15MaintrPreprocess_degrees path acyclic allC full top bottom
      orientation w (Finset.mem_inter.mpr ⟨inBase, live⟩)
    have three : M.degreeIn (M.section15MaintrPreprocess orientation A).2 a = 3 := by omega
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨inBase, live⟩, three⟩)
  · exact Or.inl live

/-- After the actual preprocessing and any seed-containing cut, at least
one original base atom is genuinely absent. SELECT2's proved seed
preservation supplies the displayed inclusion, not a completion assertion. -/
theorem section15MaintrPreprocess_seed_cut_hits_base (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (upper : (M.section15XPlus orientation A).Nonempty)
    {selected : Finset M.Atom}
    (seed : M.section15MaintrPreprocessZ orientation A ⊆ selected) :
    ∃ a ∈ A, a ∉ (M.section15MaintrPreprocess orientation A).2 \ selected := by
  obtain ⟨q, inQ⟩ := M.section15XPlusZero_nonempty_of_XPlus_nonempty orientation upper
  obtain ⟨_, _, e, f, _, edge, _⟩ := Finset.mem_filter.mp inQ
  have adjacent : M.BondAdjacent (orientation.childAtom e) q := by
    apply Or.inr
    rw [← edge.1]
    exact ⟨e.1, orientation.parentVia_endpoints e⟩
  refine ⟨orientation.childAtom e, edge.2, ?_⟩
  rcases M.section15MaintrPreprocess_neighbor_removed_or_seed path acyclic allC full top bottom
      orientation w edge.2 inQ adjacent with removed | inSeed
  · exact fun member => removed (Finset.mem_sdiff.mp member).1
  · exact fun member => (Finset.mem_sdiff.mp member).2 (seed inSeed)

end
end Boltzmann.Molecule.RawIncidence
