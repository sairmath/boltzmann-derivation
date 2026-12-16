module

public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessInvariant
public import Boltzmann.Molecule.Cutting.Section15Select2RankMonotone
public import Boltzmann.Molecule.Section15ClosureRankUpper
public import Boltzmann.Molecule.Cutting.SegmentCount

/-!
# Section 15: the genuine top-bond charge for preprocessing

Locked source: arXiv:2408.07818v3, proof of Proposition 15.10, page 185.
Each degree-two atom cut in Option 2(1) has two fixed top ports and no fixed
bottom port. Fullness and the actual cut rule identify the two distinct
original incoming bonds, whose parents have already been cut. Thus all top
ports of `Z₀` inject into internal bonds of `Z₀` or the two bottom ports per
original seed atom. Original induced rank monotonicity gives the printed
bound `|Z₀| ≤ ρ(A) + 2|X₀⁺(A)|` without assuming that bound or parent closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- At an actual degree-two atom with two nonfixed bottom ports, each top
port is fixed. This follows from the port cardinalities, not graph degree. -/
theorem section15MaintrPreprocess_top_fixed
    (allC : M.IsCMolecule) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S (A ∩ S))
    {n : M.Atom} (member : n ∈ A ∩ S) (degree : M.degreeIn S n = 2)
    {p : M.Port} (atom : M.portAtom p = n) (side : M.portSide p = .top) :
    M.portForm S p = .nonemptyEnd .fixed := by
  have subset : M.bottomPortsAt n ⊆ M.nonFixedPortsIn S n := by
    intro q hq
    obtain ⟨qatom, qside⟩ := (M.mem_bottomPortsAt n q).mp hq
    exact (M.mem_nonFixedPortsIn S n q).mpr
      ⟨qatom, noBottom q (qatom ▸ member) (allC _) qside⟩
  have equal : M.bottomPortsAt n = M.nonFixedPortsIn S n := by
    apply Finset.eq_of_subset_of_card_le subset
    change M.degreeIn S n ≤ _
    rw [degree, M.card_bottomPortsAt bottom]
  by_contra nonfixed
  have port : p ∈ M.bottomPortsAt n :=
    equal ▸ (M.mem_nonFixedPortsIn S n p).mpr ⟨atom, nonfixed⟩
  exact Side.noConfusion (side.symm.trans ((M.mem_bottomPortsAt n p).mp port).2)

/-- The lost top port identifies its own actual original bond and a parent
already missing from the current carrier. The bond identity is retained. -/
theorem section15MaintrPreprocess_top_bond
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (full : M.IsFull)
    (bottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A S : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S (A ∩ S))
    {n : M.Atom} (member : n ∈ A ∩ S) (degree : M.degreeIn S n = 2)
    {p : M.Port} (atom : M.portAtom p = n) (side : M.portSide p = .top) :
    ∃ e : M.BondEdge, orientation.portOnSide e .top = p ∧
      orientation.parentAtom e ∉ S := by
  have old : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp full _
  have fixed := M.section15MaintrPreprocess_top_fixed allC bottom noBottom member degree atom side
  obtain ⟨b, _, missing, _, _, _, sees⟩ := M.exists_cut_ovParent_of_newlyFixed_top path
    (Finset.subset_univ S) (allC _) side (atom ▸ (Finset.mem_inter.mp member).2) old fixed
  let e : M.BondEdge := ⟨M.portEdge p, M.edgeForm_eq_bond_of_seesAtom path sees⟩
  have port : orientation.portOnSide e .top = p :=
    (orientation.eq_portOnSide e .top rfl side).symm
  have parent : orientation.parentAtom e = b := by
    rcases sees with ⟨wrong, _⟩ | ⟨_, high, incidence, chain⟩
    · exact False.elim (Side.noConfusion (side.symm.trans wrong))
    · have edge := M.toy_oSerialChain_eq allC chain
      rw [← edge] at incidence
      exact path.eq_atom_of_edgeAtAtomOnSide
        (orientation.parentVia_endpoints e).2.1 incidence
  exact ⟨e, port, parent ▸ missing⟩

/-- The two original incoming bonds at each recorded `Z₀` atom come from
`Z₀` or the original upper seed, proved using its actual pre-cut witness. -/
theorem section15MaintrPreprocessZ0_top_bond
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {p : M.Port} (member : M.portAtom p ∈ M.section15MaintrPreprocessZ0 orientation A)
    (side : M.portSide p = .top) :
    ∃ e : M.BondEdge, orientation.portOnSide e .top = p ∧
      orientation.parentAtom e ∈ M.section15XPlusZero orientation A ∪
        M.section15MaintrPreprocessZ0 orientation A := by
  have run := (M.section15MaintrPreprocess_spec orientation A).1
  obtain ⟨R, _, inR, degree, noBottom, removed⟩ := run.cut_witness path acyclic allC bottom
    (M.section15MaintrPreprocess_initial_noBottom path acyclic allC full orientation w)
    (List.mem_toFinset.mp member)
  obtain ⟨e, port, missing⟩ := M.section15MaintrPreprocess_top_bond path allC full bottom
    orientation noBottom inR degree rfl side
  refine ⟨e, port, ?_⟩
  by_cases upper : orientation.parentAtom e ∈ M.section15XPlusZero orientation A
  · exact Finset.mem_union_left _ upper
  · apply Finset.mem_union_right
    exact removed (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, upper⟩, missing⟩)

/-- Count the original top ports of a selected atom set exactly. -/
theorem section15TopPorts_biUnion_card (top : M.AtomsHaveTwoTopPorts)
    (Z : Finset M.Atom) : (Z.biUnion M.topPortsAt).card = 2 * Z.card := by
  rw [Finset.card_biUnion]
  · simp [M.card_topPortsAt top, Nat.mul_comm]
  · intro a _ b _ different
    apply Finset.disjoint_left.mpr
    intro p pa pb
    exact different (((M.mem_topPortsAt a p).mp pa).1.symm.trans
      ((M.mem_topPortsAt b p).mp pb).1)

/-- Two top ports per cleanup atom are charged injectively to actual
internal bonds or to seed bottom bonds, never to collapsed endpoint pairs. -/
theorem section15MaintrPreprocessZ0_top_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    2 * (M.section15MaintrPreprocessZ0 orientation A).card ≤
      M.bondNumberWithin orientation (M.section15MaintrPreprocessZ0 orientation A) +
        2 * (M.section15XPlusZero orientation A).card := by
  let Z := M.section15MaintrPreprocessZ0 orientation A
  let Q := M.section15XPlusZero orientation A
  let ports := Z.biUnion M.topPortsAt
  let bonds := M.bondsWithin orientation Z ∪ M.section15SideBonds orientation .bottom Q
  have witness (p : ↥ports) : ∃ e : M.BondEdge,
      orientation.portOnSide e .top = p.val ∧ e ∈ bonds := by
    obtain ⟨n, inZ, port⟩ := Finset.mem_biUnion.mp p.property
    obtain ⟨atom, side⟩ := (M.mem_topPortsAt n p.val).mp port
    have inZ' : M.portAtom p.val ∈ Z := atom ▸ inZ
    obtain ⟨e, equal, parent⟩ := M.section15MaintrPreprocessZ0_top_bond path acyclic allC
      full bottom orientation w inZ' side
    refine ⟨e, equal, ?_⟩
    rcases Finset.mem_union.mp parent with upper | inside
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, upper⟩)
    · apply Finset.mem_union_left
      apply (M.mem_bondsWithin orientation Z e).mpr
      refine ⟨inside, ?_⟩
      change M.portAtom (orientation.portOnSide e .top) ∈ Z
      rw [equal]
      exact inZ'
  let bond (p : ↥ports) := Classical.choose (witness p)
  have chosen (p : ↥ports) := Classical.choose_spec (witness p)
  let map : ↥ports ↪ ↥bonds := {
    toFun := fun p => ⟨bond p, (chosen p).2⟩
    inj' := by
      intro p q equal
      have edgeEqual : bond p = bond q := congrArg Subtype.val equal
      exact Subtype.ext ((chosen p).1.symm.trans
        ((congrArg (fun e => orientation.portOnSide e .top) edgeEqual).trans (chosen q).1)) }
  have count : ports.card ≤ bonds.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective map map.injective
  have cardPorts := M.section15TopPorts_biUnion_card top Z
  have unionCount := Finset.card_union_le (M.bondsWithin orientation Z)
    (M.section15SideBonds orientation .bottom Q)
  have seedCount := M.section15SideBonds_card_le orientation top bottom .bottom Q
  change (Z.biUnion M.topPortsAt).card ≤ _ at count
  rw [cardPorts] at count
  change 2 * Z.card ≤ (M.bondsWithin orientation Z ∪
    M.section15SideBonds orientation .bottom Q).card at count
  change 2 * Z.card ≤ (M.bondsWithin orientation Z).card + 2 * Q.card
  omega

/-- The exact original source estimate on `Z₀`, derived from top-bond
accounting and monotonicity of Definition 3.13's multigraph rank. -/
theorem section15MaintrPreprocessZ0_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    ((M.section15MaintrPreprocessZ0 orientation A).card : ℤ) ≤
      M.recollisionNumber orientation A + 2 * (M.section15XPlusZero orientation A).card := by
  have count := M.section15MaintrPreprocessZ0_top_count path acyclic allC full top bottom orientation w
  have countZ : 2 * ((M.section15MaintrPreprocessZ0 orientation A).card : ℤ) ≤
      M.bondNumberWithin orientation (M.section15MaintrPreprocessZ0 orientation A) +
        2 * (M.section15XPlusZero orientation A).card := by exact_mod_cast count
  have mono := M.section15RecollisionNumber_mono orientation
    (M.section15MaintrPreprocessZ0_subset orientation A)
  unfold recollisionNumber at mono
  unfold recollisionNumber
  omega

end

end Boltzmann.Molecule.RawIncidence
