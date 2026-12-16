module

public import Boltzmann.Molecule.Parent
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Bond components and recollision number

This file formalizes paper Definition 3.13.  Connectivity forgets bond
orientation but not the restriction to the selected atom set.  The bond count
itself retains bond identities, so distinct parallel bonds are counted
separately exactly as required by the molecule incidence model.

The recollision number is integer-valued at this layer.  Remark 3.14's
nonnegativity theorem below identifies it canonically with a natural number
after proving the finite-multigraph inequality; no truncated natural
subtraction is used in the definition.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-- Two atoms are adjacent in the underlying undirected bond multigraph.
The existential relation forgets the bond identity only for connectivity;
bond multiplicities remain visible in `bondsWithin`. -/
def BondAdjacent (M : RawIncidence) (a b : M.Atom) : Prop :=
  M.Parent a b ∨ M.Parent b a

/-- Undirected bond adjacency is symmetric. -/
theorem bondAdjacent_symm (M : RawIncidence) {a b : M.Atom}
    (h : M.BondAdjacent a b) : M.BondAdjacent b a := by
  exact h.symm

/-- The finite atom carrier of a selected subset `A`. -/
abbrev AtomIn (M : RawIncidence) (A : Finset M.Atom) :=
  {a : M.Atom // a ∈ A}

/-- Connectivity inside `A`, generated only by bonds whose two endpoints are
members of `A`.  The subtype carrier enforces the path restriction at every
intermediate atom. -/
def SameBondComponentWithin (M : RawIncidence) (A : Finset M.Atom)
    (a b : M.AtomIn A) : Prop :=
  Relation.EqvGen (fun x y : M.AtomIn A => M.BondAdjacent x.1 y.1) a b

/-- The component relation on a selected atom set. -/
def bondComponentSetoid (M : RawIncidence) (A : Finset M.Atom) :
    Setoid (M.AtomIn A) :=
  Relation.EqvGen.setoid
    (fun x y : M.AtomIn A => M.BondAdjacent x.1 y.1)

/-- Equality in the component quotient is exactly bond connectivity inside
the selected atom set. -/
theorem bondComponentSetoid_rel_iff (M : RawIncidence)
    (A : Finset M.Atom) (a b : M.AtomIn A) :
    (M.bondComponentSetoid A).r a b ↔
      M.SameBondComponentWithin A a b := by
  rfl

/-- The finite type of connected components of the bond graph induced by
`A`. -/
abbrev BondComponent (M : RawIncidence) (A : Finset M.Atom) :=
  Quotient (M.bondComponentSetoid A)

/-- The simple graph underlying the induced bond multigraph.  Self-loops are
discarded only in this auxiliary graph; `bondsWithin` below still counts every
bond identity, including loops and parallel bonds. -/
def bondSimpleGraph (M : RawIncidence) (A : Finset M.Atom) :
    SimpleGraph (M.AtomIn A) :=
  SimpleGraph.fromRel fun a b => M.Parent a.1 b.1

@[simp]
theorem bondSimpleGraph_adj (M : RawIncidence) (A : Finset M.Atom)
    (a b : M.AtomIn A) :
    (M.bondSimpleGraph A).Adj a b ↔
      a ≠ b ∧ M.BondAdjacent a.1 b.1 := by
  rfl

/-- Simple-graph reachability is exactly the component relation used in
Definition 3.13.  Removing self-loops does not change connectivity. -/
theorem bondSimpleGraph_reachable_iff (M : RawIncidence)
    (A : Finset M.Atom) (a b : M.AtomIn A) :
    (M.bondSimpleGraph A).Reachable a b ↔
      M.SameBondComponentWithin A a b := by
  constructor
  · intro hab
    rw [SimpleGraph.reachable_iff_reflTransGen] at hab
    apply Relation.EqvGen.reflTransGen_le_eqvGen _
    exact Relation.ReflTransGen.mono
      (fun x y hxy => (M.bondSimpleGraph_adj A x y).mp hxy |>.2) a b hab
  · intro hab
    induction hab with
    | rel x y hxy =>
        by_cases hEq : x = y
        · subst y
          exact SimpleGraph.Reachable.refl x
        · exact SimpleGraph.Adj.reachable
            ((M.bondSimpleGraph_adj A x y).mpr ⟨hEq, hxy⟩)
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two quotient constructors agree exactly when their atoms lie in the same
bond component. -/
theorem bondComponentMk_eq_iff (M : RawIncidence) (A : Finset M.Atom)
    (a b : M.AtomIn A) :
    Quotient.mk (M.bondComponentSetoid A) a =
        Quotient.mk (M.bondComponentSetoid A) b ↔
      M.SameBondComponentWithin A a b := by
  exact Quotient.eq

/-- The component containing a selected atom. -/
def atomBondComponent (M : RawIncidence) (A : Finset M.Atom)
    (a : M.AtomIn A) : M.BondComponent A :=
  Quotient.mk (M.bondComponentSetoid A) a

/-- A fixed representative atom selected from a connected component. -/
noncomputable def bondComponentRepresentative (M : RawIncidence)
    (A : Finset M.Atom) (component : M.BondComponent A) : M.AtomIn A :=
  Quotient.out component

/-- The fixed representative of the component containing `a`. -/
noncomputable def atomComponentRepresentative (M : RawIncidence)
    (A : Finset M.Atom) (a : M.AtomIn A) : M.AtomIn A :=
  M.bondComponentRepresentative A (M.atomBondComponent A a)

/-- The selected representative really belongs to the component it
represents. -/
theorem atomComponentRepresentative_same (M : RawIncidence)
    (A : Finset M.Atom) (a : M.AtomIn A) :
    M.SameBondComponentWithin A (M.atomComponentRepresentative A a) a := by
  change (M.bondComponentSetoid A)
    (Quotient.out (Quotient.mk (M.bondComponentSetoid A) a)) a
  exact Quotient.mk_out a

/-- Component representatives are constant on connected components. -/
theorem atomComponentRepresentative_eq_of_same (M : RawIncidence)
    (A : Finset M.Atom) {a b : M.AtomIn A}
    (hab : M.SameBondComponentWithin A a b) :
    M.atomComponentRepresentative A a =
      M.atomComponentRepresentative A b := by
  exact congrArg Quotient.out ((M.bondComponentMk_eq_iff A a b).mpr hab)

/-- Definition 3.13's `#comp(A)`.  The empty atom set has no components;
every isolated selected atom contributes one quotient class. -/
noncomputable def bondComponentNumber (M : RawIncidence)
    (A : Finset M.Atom) : ℕ := by
  classical
  exact Fintype.card (M.BondComponent A)

/-- Bond identities whose parent and child endpoints both lie in `A`.
The endpoint maps come from the unique bottom and top ports in the oriented
bond certificate. -/
noncomputable def bondsWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact Finset.univ.filter fun bond =>
    h.parentAtom bond ∈ A ∧ h.childAtom bond ∈ A

@[simp]
theorem mem_bondsWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (bond : M.BondEdge) :
    bond ∈ M.bondsWithin h A ↔
      h.parentAtom bond ∈ A ∧ h.childAtom bond ∈ A := by
  classical
  simp [bondsWithin]

/-- Definition 3.13's `#bond(A)`, retaining multiplicity of parallel bond
identities. -/
noncomputable def bondNumberWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) : ℕ :=
  (M.bondsWithin h A).card

/-- A bond identity selected by `bondsWithin`. -/
abbrev BondIn (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :=
  {bond : M.BondEdge // bond ∈ M.bondsWithin h A}

/-- A selected bond has exactly the displayed unordered pair of endpoint
atoms.  The disjunction forgets orientation but not the bond identity. -/
def BondConnectsWithin (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (bond : M.BondIn h A) (a b : M.AtomIn A) : Prop :=
  (h.parentAtom bond.1 = a.1 ∧ h.childAtom bond.1 = b.1) ∨
    (h.parentAtom bond.1 = b.1 ∧ h.childAtom bond.1 = a.1)

/-- Adjacency in the induced multigraph is witnessed by an actual selected
bond identity.  This is the bridge that preserves parallel-bond
multiplicity in the counting argument. -/
theorem bondAdjacent_iff_exists_bondIn_connects (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a b : M.AtomIn A) :
    M.BondAdjacent a.1 b.1 ↔
      ∃ bond : M.BondIn h A, M.BondConnectsWithin h A bond a b := by
  constructor
  · rintro (hab | hba)
    · rcases (h.parent_iff_exists_bondEdge a.1 b.1).mp hab with
        ⟨bond, ha, hb⟩
      have hmem : bond ∈ M.bondsWithin h A := by
        rw [M.mem_bondsWithin]
        constructor
        · rw [← ha]
          exact a.2
        · rw [← hb]
          exact b.2
      exact ⟨⟨bond, hmem⟩, Or.inl ⟨ha.symm, hb.symm⟩⟩
    · rcases (h.parent_iff_exists_bondEdge b.1 a.1).mp hba with
        ⟨bond, hb, ha⟩
      have hmem : bond ∈ M.bondsWithin h A := by
        rw [M.mem_bondsWithin]
        constructor
        · rw [← hb]
          exact b.2
        · rw [← ha]
          exact a.2
      exact ⟨⟨bond, hmem⟩, Or.inr ⟨hb.symm, ha.symm⟩⟩
  · rintro ⟨⟨bond, hbond⟩, hconnects⟩
    rcases hconnects with hconnects | hconnects
    · left
      rw [h.parent_iff_exists_bondEdge]
      exact ⟨bond, hconnects.1.symm, hconnects.2.symm⟩
    · right
      rw [h.parent_iff_exists_bondEdge]
      exact ⟨bond, hconnects.1.symm, hconnects.2.symm⟩

/-- A fixed bond identity can connect two ordered endpoint pairs only in the
same order or in the opposite order. -/
theorem BondConnectsWithin.order_eq_or_swap {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A : Finset M.Atom}
    {bond : M.BondIn h A} {a b c d : M.AtomIn A}
    (hab : M.BondConnectsWithin h A bond a b)
    (hcd : M.BondConnectsWithin h A bond c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · left
    exact ⟨Subtype.ext (hab.1.symm.trans hcd.1),
      Subtype.ext (hab.2.symm.trans hcd.2)⟩
  · right
    exact ⟨Subtype.ext (hab.1.symm.trans hcd.1),
      Subtype.ext (hab.2.symm.trans hcd.2)⟩
  · right
    exact ⟨Subtype.ext (hab.2.symm.trans hcd.2),
      Subtype.ext (hab.1.symm.trans hcd.1)⟩
  · left
    exact ⟨Subtype.ext (hab.2.symm.trans hcd.2),
      Subtype.ext (hab.1.symm.trans hcd.1)⟩

@[simp]
theorem card_bondIn (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Fintype.card (M.BondIn h A) = M.bondNumberWithin h A := by
  classical
  change Fintype.card ↥(M.bondsWithin h A) =
    (M.bondsWithin h A).card
  exact Fintype.card_coe _

@[simp]
theorem card_atomIn (M : RawIncidence) (A : Finset M.Atom) :
    Fintype.card (M.AtomIn A) = A.card := by
  classical
  simp [AtomIn]

/-- Data attached to a nonrepresentative atom: a neighboring atom strictly
closer to the fixed component representative, and one actual bond identity
joining the pair. -/
structure BondDescent (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a : M.AtomIn A) where
  neighbor : M.AtomIn A
  adjacent : (M.bondSimpleGraph A).Adj a neighbor
  closer :
    (M.bondSimpleGraph A).dist neighbor
        (M.atomComponentRepresentative A a) <
      (M.bondSimpleGraph A).dist a
        (M.atomComponentRepresentative A a)
  bond : M.BondIn h A
  connects : M.BondConnectsWithin h A bond a neighbor

/-- Every nonrepresentative atom admits one step along a shortest bond path
toward its fixed component representative. -/
theorem exists_bondDescent (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a : M.AtomIn A) (ha : a ≠ M.atomComponentRepresentative A a) :
    Nonempty (M.BondDescent h A a) := by
  let G := M.bondSimpleGraph A
  let root := M.atomComponentRepresentative A a
  have hreach : G.Reachable a root :=
    (M.bondSimpleGraph_reachable_iff A a root).mpr
      (M.atomComponentRepresentative_same A a).symm
  obtain ⟨path, hlength⟩ := hreach.exists_walk_length_eq_dist
  have hnonempty : ¬ path.Nil := SimpleGraph.Walk.not_nil_of_ne ha
  let neighbor := path.snd
  have hadj : G.Adj a neighbor := path.adj_snd hnonempty
  have hcloser : G.dist neighbor root < G.dist a root := by
    have htail : G.dist neighbor root ≤ path.tail.length :=
      SimpleGraph.dist_le path.tail
    have htailLength := path.length_tail_add_one hnonempty
    rw [hlength] at htailLength
    omega
  have hbondAdjacent : M.BondAdjacent a.1 neighbor.1 :=
    (M.bondSimpleGraph_adj A a neighbor).mp hadj |>.2
  rcases (M.bondAdjacent_iff_exists_bondIn_connects h A a neighbor).mp
      hbondAdjacent with ⟨bond, hconnects⟩
  exact ⟨⟨neighbor, hadj, hcloser, bond, hconnects⟩⟩

/-- A deterministic choice of the descent data used in the finite-cardinality
injection. -/
noncomputable def bondDescent (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a : M.AtomIn A) (ha : a ≠ M.atomComponentRepresentative A a) :
    M.BondDescent h A a :=
  Classical.choice (M.exists_bondDescent h A a ha)

/-- Each atom is sent either to its component (when it is the chosen
representative) or to a selected bond on a shortest path toward that
representative.  The strictly decreasing distance makes these choices a
rooted spanning forest inside the induced multigraph. -/
noncomputable def recollisionCardMap (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.AtomIn A → M.BondIn h A ⊕ M.BondComponent A := fun a =>
  if ha : a = M.atomComponentRepresentative A a then
    Sum.inr (M.atomBondComponent A a)
  else
    Sum.inl (M.bondDescent h A a ha).bond

theorem recollisionCardMap_of_representative (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a : M.AtomIn A) (ha : a = M.atomComponentRepresentative A a) :
    M.recollisionCardMap h A a = Sum.inr (M.atomBondComponent A a) := by
  simp only [recollisionCardMap, dite_eq_left ha]

theorem recollisionCardMap_of_nonrepresentative (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a : M.AtomIn A) (ha : a ≠ M.atomComponentRepresentative A a) :
    M.recollisionCardMap h A a =
      Sum.inl (M.bondDescent h A a ha).bond := by
  simp only [recollisionCardMap, dite_eq_right ha]

/-- The vertex-to-bond-or-component map is injective.  If two non-root atoms
selected the same bond from opposite ends, their two strict distance
inequalities would contradict each other. -/
theorem recollisionCardMap_injective (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Function.Injective (M.recollisionCardMap h A) := by
  intro a b hab
  by_cases ha : a = M.atomComponentRepresentative A a
  · by_cases hb : b = M.atomComponentRepresentative A b
    · have hcomponent : M.atomBondComponent A a =
          M.atomBondComponent A b := by
        rw [M.recollisionCardMap_of_representative h A a ha,
          M.recollisionCardMap_of_representative h A b hb] at hab
        exact Sum.inr.inj hab
      have hrepresentative : M.atomComponentRepresentative A a =
          M.atomComponentRepresentative A b :=
        congrArg Quotient.out hcomponent
      exact ha.trans (hrepresentative.trans hb.symm)
    · rw [M.recollisionCardMap_of_representative h A a ha,
        M.recollisionCardMap_of_nonrepresentative h A b hb] at hab
      cases hab
  · by_cases hb : b = M.atomComponentRepresentative A b
    · rw [M.recollisionCardMap_of_nonrepresentative h A a ha,
        M.recollisionCardMap_of_representative h A b hb] at hab
      cases hab
    · have hbond : (M.bondDescent h A a ha).bond =
          (M.bondDescent h A b hb).bond := by
        rw [M.recollisionCardMap_of_nonrepresentative h A a ha,
          M.recollisionCardMap_of_nonrepresentative h A b hb] at hab
        exact Sum.inl.inj hab
      let descentA := M.bondDescent h A a ha
      let descentB := M.bondDescent h A b hb
      have hconnectsB : M.BondConnectsWithin h A descentA.bond
          b descentB.neighbor := by
        simpa [descentA, descentB, hbond] using descentB.connects
      rcases descentA.connects.order_eq_or_swap hconnectsB with
          hsame | hswap
      · exact hsame.1
      · have hadj : (M.bondSimpleGraph A).Adj a b := by
          simpa only [descentA, hswap.2] using descentA.adjacent
        have hsameComponent : M.SameBondComponentWithin A a b :=
          (M.bondSimpleGraph_reachable_iff A a b).mp hadj.reachable
        have hrepresentative : M.atomComponentRepresentative A a =
            M.atomComponentRepresentative A b :=
          M.atomComponentRepresentative_eq_of_same A hsameComponent
        have hcloserA :
            (M.bondSimpleGraph A).dist b
                (M.atomComponentRepresentative A a) <
              (M.bondSimpleGraph A).dist a
                (M.atomComponentRepresentative A a) := by
          simpa only [descentA, hswap.2] using descentA.closer
        have hcloserB :
            (M.bondSimpleGraph A).dist a
                (M.atomComponentRepresentative A b) <
              (M.bondSimpleGraph A).dist b
                (M.atomComponentRepresentative A b) := by
          simpa only [descentB, hswap.1.symm] using descentB.closer
        rw [← hrepresentative] at hcloserB
        omega

/-- The exact finite-multigraph cardinal inequality underlying Remark 3.14.
It counts all selected bond identities, so parallel bonds are not collapsed. -/
theorem atomCard_le_bondNumber_add_componentNumber (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    A.card ≤ M.bondNumberWithin h A + M.bondComponentNumber A := by
  classical
  have hcard := Fintype.card_le_of_injective (M.recollisionCardMap h A)
    (M.recollisionCardMap_injective h A)
  rw [M.card_atomIn, Fintype.card_sum, M.card_bondIn] at hcard
  simpa only [bondComponentNumber] using hcard

/-- Paper Definition 3.13:
`rho(A) = #bond(A) - |A| + #comp(A)`.

The codomain is `Int` so the displayed subtraction is literal before
Remark 3.14's graph-theoretic nonnegativity result is established. -/
noncomputable def recollisionNumber (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) : ℤ :=
  (M.bondNumberWithin h A : ℤ) - (A.card : ℤ) +
    (M.bondComponentNumber A : ℤ)

/-- The recollision number is the literal integer excess of bonds plus
components over atoms. -/
theorem recollisionNumber_eq_card_excess (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.recollisionNumber h A =
      ((M.bondNumberWithin h A : ℤ) +
        (M.bondComponentNumber A : ℤ)) - (A.card : ℤ) := by
  simp only [recollisionNumber]
  omega

/-- Paper Remark 3.14: every recollision number is nonnegative.  No parent
acyclicity hypothesis is needed; this is the circuit-rank inequality for the
finite induced bond multigraph. -/
theorem recollisionNumber_nonneg (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    0 ≤ M.recollisionNumber h A := by
  have hcard := M.atomCard_le_bondNumber_add_componentNumber h A
  have hcardInt : (A.card : ℤ) ≤
      (M.bondNumberWithin h A : ℤ) +
        (M.bondComponentNumber A : ℤ) := by
    exact_mod_cast hcard
  rw [M.recollisionNumber_eq_card_excess h A]
  omega

/-- Canonical natural-number presentation justified by Remark 3.14, while
leaving the source-faithful definition itself integer-valued. -/
theorem recollisionNumber_eq_natCast_toNat (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.recollisionNumber h A =
      (M.recollisionNumber h A).toNat := by
  exact (Int.toNat_of_nonneg (M.recollisionNumber_nonneg h A)).symm

/-- A selected atom set is recollisional precisely when its recollision
number is positive. -/
def IsRecollisional (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) : Prop :=
  0 < M.recollisionNumber h A

/-- The paper uses `cyclic` as a synonym for `recollisional`. -/
abbrev IsCyclic (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) : Prop :=
  M.IsRecollisional h A

@[simp]
theorem isCyclic_iff_isRecollisional (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.IsCyclic h A ↔ M.IsRecollisional h A :=
  Iff.rfl

end

end RawIncidence

end Boltzmann.Molecule
