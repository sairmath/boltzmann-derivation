module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoTwoMarks
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# A surviving degree-three atom in a partly removed original region

The region is connected by actual bonds in its original whole state. If it
has both a removed atom and a surviving atom, an original path crosses the
current boundary. The surviving endpoint of that bond meets a broken
maximal ov-segment, so its degree in the current whole state is at most
three. After lower degree-two cleanup, the local no-bottom condition gives
the matching lower bound and the endpoint has degree exactly three.

Only one boundary edge is needed. This does not assert a boundary-to-component
bijection, current connectivity of the surviving region, or a charge bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A partly removed originally connected region has an actual original
bond crossing from a surviving atom to a removed atom. -/
theorem p1218_region_surviving_boundary
    {S0 T A : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S0 A x y)
    (survives : (A ∩ T).Nonempty) (removed : (A \ T).Nonempty) :
    ∃ a ∈ A ∩ T, ∃ b ∈ A \ T, M.PostCutBondAdjacent S0 a b := by
  classical
  obtain ⟨a, ha⟩ := survives
  obtain ⟨haA, haT⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hb⟩ := removed
  obtain ⟨hbA, hbT⟩ := Finset.mem_sdiff.mp hb
  let live : Finset (M.AtomIn A) := Finset.univ.filter fun x => x.1 ∈ T
  have inLive : (⟨a, haA⟩ : M.AtomIn A) ∈ live := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haT⟩
  have outsideLive : (⟨b, hbA⟩ : M.AtomIn A) ∉ live := by
    intro member
    exact hbT (Finset.mem_filter.mp member).2
  obtain ⟨x, hx, y, hy, edge⟩ := FiniteMarkedSelection.exists_boundary
    (r := fun x y : M.AtomIn A => M.PostCutBondAdjacent S0 x.1 y.1)
    (A := live) connected inLive outsideLive
  have hxT : x.1 ∈ T := (Finset.mem_filter.mp hx).2
  have hyT : y.1 ∉ T := by
    intro member
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, member⟩)
  refine ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hxT⟩,
    y.1, Finset.mem_sdiff.mpr ⟨y.2, hyT⟩, ?_⟩
  rcases edge with edge | edge
  · exact edge
  · exact M.postCutBondAdjacent_symm edge

/-- The surviving boundary endpoint has degree at most three in the current
whole state. Regularity, acyclicity and a current connectivity claim are not
needed for this upper bound. -/
theorem p1218_region_surviving_degree_le_three
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S0 T A : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S0 A x y)
    (survives : (A ∩ T).Nonempty) (removed : (A \ T).Nonempty) :
    ∃ a ∈ A ∩ T, M.degreeIn T a ≤ 3 := by
  obtain ⟨a, ha, b, hb, edge⟩ :=
    p1218_region_surviving_boundary connected survives removed
  have fixed := M.r106_fixedPortsIn_nonempty_of_bondAdjacent hpath
    (M.bondAdjacent_of_postCutBondAdjacent edge) (Finset.mem_sdiff.mp hb).2
  exact ⟨a, ha, M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty htop hbottom fixed⟩

/-- After terminal lower cleanup, a nonempty survivor of a partly removed
original region contains a degree-three atom. Every degree is read in T. -/
theorem p1218_region_surviving_degree_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S0 T A L : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S0 A x y)
    (hAL : A ⊆ L) (survives : (A ∩ T).Nonempty) (removed : (A \ T).Nonempty)
    (noBottom : M.NoCBottomFixedEndIn T (L ∩ T))
    (terminal : ∀ a ∈ L ∩ T, M.degreeIn T a ≠ 2) :
    ∃ a ∈ A ∩ T, M.degreeIn T a = 3 := by
  obtain ⟨a, ha, upper⟩ := p1218_region_surviving_degree_le_three
    hpath htop hbottom connected survives removed
  obtain ⟨haA, haT⟩ := Finset.mem_inter.mp ha
  have haLower : a ∈ L ∩ T := Finset.mem_inter.mpr ⟨hAL haA, haT⟩
  have lower := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
    haT haLower noBottom
  have notTwo := terminal a haLower
  exact ⟨a, ha, by omega⟩

end Boltzmann.Molecule.RawIncidence
