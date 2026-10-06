module

public import Boltzmann.Molecule.Cutting.ToyUp
public import Boltzmann.Molecule.Cutting.SegmentCount
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Section 11: incidence carriers for two-layer toy models

Locked source: arXiv:2408.07818v3, printed pages 99--113.
The graph, component quotient, degree, port forms, parent relation, and
elementary pieces are the existing molecule definitions. In particular the
components of `X` use `BondComponent X`, never ambient ov-connectivity.

`ToyTwoLayerStructure` is the combinatorial part of Definition 11.1. It is
not an assertion that a physical molecule satisfies Proposition 10.4, nor
does it encode the phase-space goodness of Definition 9.4 or initial links.
Those source attachments remain separate from these finite carriers.
Quantitative versions of the informal comparisons retain their constants as
explicit parameters; no universal numerical value is assigned to `<<`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Actual bond identities directed from the upper to the lower atom set. -/
noncomputable def toyCrossBonds (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact Finset.univ.filter fun e =>
    orientation.parentAtom e ∈ U ∧ orientation.childAtom e ∈ D

@[simp] theorem mem_toyCrossBonds (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (e : M.BondEdge) :
    e ∈ M.toyCrossBonds orientation U D ↔
      orientation.parentAtom e ∈ U ∧ orientation.childAtom e ∈ D := by
  classical
  simp [toyCrossBonds]

/-- The cross-bond fiber at one upper atom; parallel identities are retained. -/
noncomputable def toyCrossAt (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (n : M.Atom) : Finset M.BondEdge := by
  classical
  exact (M.toyCrossBonds orientation U D).filter fun e =>
    orientation.parentAtom e = n

@[simp] theorem mem_toyCrossAt (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (n : M.Atom) (e : M.BondEdge) :
    e ∈ M.toyCrossAt orientation U D n ↔
      e ∈ M.toyCrossBonds orientation U D ∧ orientation.parentAtom e = n := by
  classical
  simp only [toyCrossAt, Finset.mem_filter]

/-- The fixed set `X` of printed page 100, formed before any cutting. -/
noncomputable def toyX (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact U.filter fun n => (M.toyCrossAt orientation U D n).Nonempty

@[simp] theorem mem_toyX (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (n : M.Atom) :
    n ∈ M.toyX orientation U D ↔
      n ∈ U ∧ (M.toyCrossAt orientation U D n).Nonempty := by
  classical
  simp [toyX]

/-- The upper atoms with exactly two cross-bond identities, printed page 100. -/
noncomputable def toyTwoConnections (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact U.filter fun n => (M.toyCrossAt orientation U D n).card = 2

/-- An atom with two cross bonds belongs to the fixed set `X`. -/
theorem toyTwoConnections_subset_toyX (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    M.toyTwoConnections orientation U D ⊆ M.toyX orientation U D := by
  classical
  intro n hn
  obtain ⟨hnU, hcard⟩ := Finset.mem_filter.mp hn
  exact (M.mem_toyX orientation U D n).mpr
    ⟨hnU, Finset.card_pos.mp (by omega)⟩

/-- Incidence-level part of Definition 11.1. Both tree assertions concern
the induced atom carriers. `NoTwoOvSegments` is an explicit structural input,
so the auxiliary simple graphs never license discarding parallel bonds. -/
structure ToyTwoLayerStructure (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (rho : ℕ) : Prop where
  disjoint : Disjoint U D
  cover : U ∪ D = Finset.univ
  noReverseParent : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u
  upperTree : (M.bondSimpleGraph U).IsTree
  lowerTree : (M.bondSimpleGraph D).IsTree
  cMolecule : M.IsCMolecule
  full : M.IsFull
  noTwoOvSegments : M.NoTwoOvSegments
  crossingLowerBound : rho ≤ (M.toyCrossBonds orientation U D).card

/-- Definition 11.2's additional condition, on actual cross-bond fibers. -/
def ToyModelI (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (U D : Finset M.Atom) (rho : ℕ) : Prop :=
  M.ToyTwoLayerStructure orientation U D rho ∧
    ∀ n ∈ U, (M.toyCrossAt orientation U D n).card = 1

/-- The absence of 2-connections in Definitions 11.9 and 11.15 is expressed
by the source's stronger and precise at-most-one-bond condition. -/
def ToyAtMostOneCross (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom) : Prop :=
  ∀ n ∈ U, (M.toyCrossAt orientation U D n).card ≤ 1

/-- Definition 11.9 / (11.5), with the small ratio explicitly supplied. -/
def ToyModelIPlus (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (rho : ℕ) (delta : ℚ) : Prop :=
  M.ToyTwoLayerStructure orientation U D rho ∧
    M.ToyAtMostOneCross orientation U D ∧ 0 ≤ delta ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) ≤
        delta * (M.toyX orientation U D).card

/-- Definition 11.3 in a surviving state. Adjacency is tested only between
atoms of the displayed lower subset; degree uses the whole surviving state. -/
def ToyProper (M : RawIncidence) (S D : Finset M.Atom) : Prop :=
  (∀ n ∈ D, M.degreeIn S n ≠ 1 ∧ M.degreeIn S n ≠ 2) ∧
  (∀ n ∈ D, ∀ m ∈ D, M.BondAdjacent n m →
    ¬ (M.degreeIn S n = 3 ∧ M.degreeIn S m = 3)) ∧
  (∀ n ∈ D, ∀ m ∈ D, ∀ r ∈ D, n ≠ r →
    M.BondAdjacent n m → M.BondAdjacent r m →
    ¬ (M.degreeIn S n = 3 ∧ M.degreeIn S m = 4 ∧ M.degreeIn S r = 3))

/-- Two actual bonds with the same distinct endpoints are equal under the
explicit Proposition 10.4(2) input. No cardinality argument is involved. -/
theorem toy_bond_eq_of_endpoints (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hC : M.IsCMolecule)
    (h104 : M.NoTwoOvSegments) {e f : M.BondEdge}
    (hne : orientation.parentAtom e ≠ orientation.childAtom e)
    (hp : orientation.parentAtom e = orientation.parentAtom f)
    (hc : orientation.childAtom e = orientation.childAtom f) : e = f := by
  apply Subtype.ext
  apply (M.toy_sameMaximalOvSegment_iff hC).mp
  have hmem (g : M.BondEdge) (s : Side) :
      M.portAtom (orientation.portOnSide g s) ∈ M.segmentAtoms g.1 := by
    have := M.portAtom_mem_segmentAtoms (orientation.portOnSide g s)
    simpa only [orientation.portEdge_portOnSide] using this
  exact h104 _ _ hne _ _ (hmem e .bottom) (hmem e .top)
    (hp ▸ hmem f .bottom) (hc ▸ hmem f .top)

/-- In toy model I, the fixed set `X` is exactly the upper carrier. -/
theorem ToyModelI.toyX_eq {orientation : M.BondOrientationWellFormed}
    {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) : M.toyX orientation U D = U := by
  classical
  ext n
  rw [M.mem_toyX]
  exact ⟨And.left, fun hn => ⟨hn, Finset.card_pos.mp (by rw [h.2 n hn]; omega)⟩⟩

/-- Under at-most-one cross bond, projection to the upper endpoint is
injective on the actual crossing carrier. -/
theorem toy_cross_parent_injective (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (h : M.ToyAtMostOneCross orientation U D) :
    Function.Injective (fun e : ↥(M.toyCrossBonds orientation U D) =>
      orientation.parentAtom e.1) := by
  classical
  intro e f hef
  apply Subtype.ext
  have hle := h (orientation.parentAtom e.1)
    ((M.mem_toyCrossBonds orientation U D e.1).mp e.2).1
  exact (Finset.card_le_one.mp hle)
    e.1
    ((M.mem_toyCrossAt orientation U D _ e.1).mpr ⟨e.2, rfl⟩)
    f.1
    ((M.mem_toyCrossAt orientation U D _ f.1).mpr ⟨f.2, hef.symm⟩)

/-- Actual crossing bonds and `X` are equinumerous by their endpoint map.
The proof checks both fibers; it never manufactures an equivalence from
an equality of cardinalities. -/
theorem toy_cross_card_eq_X_card (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (h : M.ToyAtMostOneCross orientation U D) :
    (M.toyCrossBonds orientation U D).card = (M.toyX orientation U D).card := by
  classical
  apply Finset.card_bij (fun e _ => orientation.parentAtom e)
  · intro e he
    exact (M.mem_toyX orientation U D _).mpr
      ⟨((M.mem_toyCrossBonds orientation U D e).mp he).1,
        ⟨e, (M.mem_toyCrossAt orientation U D _ e).mpr ⟨he, rfl⟩⟩⟩
  · intro e he f hf hef
    exact congrArg Subtype.val (M.toy_cross_parent_injective orientation U D h
      (show (fun e : ↥(M.toyCrossBonds orientation U D) =>
        orientation.parentAtom e.1) ⟨e, he⟩ =
          (fun e : ↥(M.toyCrossBonds orientation U D) =>
        orientation.parentAtom e.1) ⟨f, hf⟩ from hef))
  · intro n hn
    obtain ⟨_, e, he⟩ := (M.mem_toyX orientation U D n).mp hn
    exact ⟨e, ((M.mem_toyCrossAt orientation U D n e).mp he).1,
      ((M.mem_toyCrossAt orientation U D n e).mp he).2⟩

end Boltzmann.Molecule.RawIncidence
