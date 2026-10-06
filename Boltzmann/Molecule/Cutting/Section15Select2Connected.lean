module

public import Boltzmann.Molecule.Cutting.Section15Select2Complete

/-!
# SELECT2 keeps connected, disjoint sets on the actual atom carrier

Locked source: arXiv:2408.07818v3, Definition 15.7, pages 182--183.
Connectivity is the existing induced bond-component relation. It is proved
for the initial components and preserved along the actual original-bond
paths of every legal step. No simple-graph connectivity statement is used
to infer a multigraph cycle-rank equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Nonempty connectivity of a selected set in its own induced bond graph. -/
def Section15Select2Connected (M : RawIncidence) (U : Finset M.Atom) : Prop :=
  U.Nonempty ∧ ∀ a b : M.AtomIn U, M.SameBondComponentWithin U a b

private theorem section15SameBondComponent_mono
    {M : RawIncidence} {U V : Finset M.Atom} (subset : U ⊆ V)
    {a b : M.AtomIn U} (same : M.SameBondComponentWithin U a b) :
    M.SameBondComponentWithin V ⟨a.1, subset a.2⟩ ⟨b.1, subset b.2⟩ := by
  induction same with
  | rel a b adjacent => exact Relation.EqvGen.rel _ _ adjacent
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- An initial quotient-component fiber is connected inside that same
fiber, not merely connected in the larger seed. -/
theorem section15Select2SeedComponent_connected (M : RawIncidence)
    (seed : Finset M.Atom) (a : M.AtomIn seed) :
    M.Section15Select2Connected (M.section15Select2SeedComponent seed a) := by
  let U := M.section15Select2SeedComponent seed a
  have restrict : ∀ x y : M.AtomIn seed,
      M.SameBondComponentWithin seed x y →
      ∀ (hx : x.1 ∈ U) (hy : y.1 ∈ U),
        M.SameBondComponentWithin U ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y same
    induction same with
    | rel x y adjacent =>
        intro hx hy
        exact Relation.EqvGen.rel _ _ adjacent
    | refl x =>
        intro hx hy
        exact Relation.EqvGen.refl _
    | symm x y _ ih =>
        intro hx hy
        exact Relation.EqvGen.symm _ _ (ih hy hx)
    | trans x y z hxy _ ih₁ ih₂ =>
        intro hx hz
        obtain ⟨_, _, hxclass⟩ := Finset.mem_filter.mp hx
        have hyclass : M.atomBondComponent seed y = M.atomBondComponent seed a :=
          ((M.bondComponentMk_eq_iff seed x y).mpr hxy).symm.trans hxclass
        have hy : y.1 ∈ U := Finset.mem_filter.mpr ⟨y.2, y.2, hyclass⟩
        exact Relation.EqvGen.trans _ _ _ (ih₁ hx hy) (ih₂ hy hz)
  refine ⟨⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, rfl⟩⟩, ?_⟩
  intro x y
  obtain ⟨hx, _, hxclass⟩ := Finset.mem_filter.mp x.2
  obtain ⟨hy, _, hyclass⟩ := Finset.mem_filter.mp y.2
  exact restrict ⟨x.1, hx⟩ ⟨y.1, hy⟩
    ((M.bondComponentMk_eq_iff seed _ _).mp (hxclass.trans hyclass.symm)) x.2 y.2

theorem section15Select2Initial_connected (M : RawIncidence)
    (seed : Finset M.Atom) {U : Finset M.Atom}
    (hU : U ∈ M.section15Select2Initial seed) : M.Section15Select2Connected U := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
  exact M.section15Select2SeedComponent_connected seed a

namespace Section15BondPath

variable {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
  {A : Finset M.Atom}

/-- Adjacent positions are witnessed by the original stored bond. -/
theorem adjacent (p : M.Section15BondPath orientation A) (i : Fin p.length) :
    M.BondAdjacent (p.vertex i.castSucc) (p.vertex i.succ) := by
  have parent : M.Parent (orientation.parentAtom (p.bond i))
      (orientation.childAtom (p.bond i)) :=
    ⟨(p.bond i).1, orientation.parentVia_endpoints (p.bond i)⟩
  rcases p.incident i with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · exact Or.inl (hp ▸ hc ▸ parent)
  · exact Or.inr (hp ▸ hc ▸ parent)

/-- Every vertex is connected to the first vertex through the same actual
path, inside any set containing all its vertices. -/
theorem first_connected_vertex (p : M.Section15BondPath orientation A)
    (S : Finset M.Atom) (inside : ∀ i, p.vertex i ∈ S) (i : Fin (p.length + 1)) :
    M.SameBondComponentWithin S ⟨p.first, inside 0⟩ ⟨p.vertex i, inside i⟩ := by
  have all : ∀ n (bound : n ≤ p.length),
      M.SameBondComponentWithin S ⟨p.first, inside 0⟩
        ⟨p.vertex ⟨n, by omega⟩, inside _⟩ := by
    intro n
    induction n with
    | zero =>
        intro bound
        exact Relation.EqvGen.refl _
    | succ n ih =>
        intro bound
        have previous := ih (by omega)
        have adjacent := p.adjacent ⟨n, by omega⟩
        exact Relation.EqvGen.trans _ _ _ previous
          (Relation.EqvGen.rel _ _ adjacent)
  exact all i.val (by omega)

/-- The union of the two endpoint sets and the interior contains every
original vertex, including the case of equal endpoint atoms. -/
theorem vertices_in_union (p : M.Section15BondPath orientation A)
    {U V : Finset M.Atom} (first : p.first ∈ U) (last : p.last ∈ V) :
    ∀ i, p.vertex i ∈ U ∪ V ∪ p.interior := by
  intro i
  by_cases initial : i.val = 0
  · have eq : i = 0 := Fin.ext initial
    subst i
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl first)))
  · by_cases terminal : i.val = p.length
    · have eq : i = Fin.last p.length := Fin.ext terminal
      subst i
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr last)))
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩

/-- Joining connected sets along one of the stored paths gives a connected
set on the literal union of their atoms and the path's intermediate atoms. -/
theorem union_connected (p : M.Section15BondPath orientation A)
    {U V : Finset M.Atom}
    (hU : M.Section15Select2Connected U) (hV : M.Section15Select2Connected V)
    (first : p.first ∈ U) (last : p.last ∈ V) :
    M.Section15Select2Connected (U ∪ V ∪ p.interior) := by
  let S := U ∪ V ∪ p.interior
  have hUS : U ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hVS : V ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have inside := p.vertices_in_union first last
  have toFirst : ∀ x : M.AtomIn S,
      M.SameBondComponentWithin S x ⟨p.first, inside 0⟩ := by
    intro x
    rcases Finset.mem_union.mp x.2 with huv | hi
    · rcases Finset.mem_union.mp huv with hu | hv
      · exact section15SameBondComponent_mono hUS (hU.2 ⟨x.1, hu⟩ ⟨p.first, first⟩)
      · have toLast := section15SameBondComponent_mono hVS
          (hV.2 ⟨x.1, hv⟩ ⟨p.last, last⟩)
        exact Relation.EqvGen.trans _ _ _ toLast
          (Relation.EqvGen.symm _ _ (p.first_connected_vertex S inside (Fin.last p.length)))
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hi
      have path := Relation.EqvGen.symm _ _ (p.first_connected_vertex S inside i)
      have hx : (⟨p.vertex i, inside i⟩ : M.AtomIn S) = x := Subtype.ext hi
      rw [hx] at path
      exact path
  refine ⟨⟨p.first, inside 0⟩, ?_⟩
  intro x y
  exact Relation.EqvGen.trans _ _ _ (toFirst x)
    (Relation.EqvGen.symm _ _ (toFirst y))

end Section15BondPath

/-- Every set remains connected in its own induced carrier. -/
theorem Section15Select2Step.connected
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family next : M.Section15Select2Family}
    (step : M.Section15Select2Step orientation A family next)
    (connected : ∀ U ∈ family, M.Section15Select2Connected U) :
    ∀ U ∈ next, M.Section15Select2Connected U := by
  cases step with
  | merge step =>
      cases step with
      | merge path hU hV _ shortest _ _ =>
          intro W hW
          rcases Finset.mem_insert.mp hW with rfl | hW
          · exact path.union_connected (connected _ hU) (connected _ hV)
              shortest.1 shortest.2.1
          · exact connected W (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW))
  | excursion path hU first last _ _ _ _ =>
      intro W hW
      rcases Finset.mem_insert.mp hW with rfl | hW
      · simpa only [Finset.union_self] using
          path.union_connected (connected _ hU) (connected _ hU) first last
      · exact connected W (Finset.mem_of_mem_erase hW)

theorem Section15Select2Run.connected
    {M : RawIncidence} {orientation : M.BondOrientationWellFormed}
    {A : Finset M.Atom} {family final : M.Section15Select2Family} {steps}
    (run : M.Section15Select2Run orientation A family steps final)
    (connected : ∀ U ∈ family, M.Section15Select2Connected U) :
    ∀ U ∈ final, M.Section15Select2Connected U := by
  induction run with
  | nil => exact connected
  | cons step _ ih => exact ih (step.connected connected)

/-- Definition 15.7 constructs connected disjoint current sets, terminates
under its actual path stopping condition, and contains the source seed.
The Proposition-15.8 properness and rank budget are not conclusions here. -/
theorem section15Select2_connected_terminal (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y Z : Finset M.Atom)
    (hY : Y ⊆ A) (hZ : Z ⊆ A) :
    ∃ steps final,
      M.Section15Select2Run orientation A
        (M.section15Select2Initial (Z ∪ Y)) steps final ∧
      M.Section15Select2Terminal orientation A final ∧
      Z ∪ Y ⊆ M.section15Select2Support final ∧
      M.section15Select2Support final ⊆ A ∧
      (↑final : Set (Finset M.Atom)).Pairwise Disjoint ∧
      (∀ U ∈ final, M.Section15Select2Connected U) ∧
      (M.section15Select2Support final).card ≤ (Z ∪ Y).card + 3 * steps.length := by
  obtain ⟨steps, final, run, terminal, seed, inside, disjoint, count⟩ :=
    M.section15Select2_exists_terminal orientation A Y Z hY hZ
  exact ⟨steps, final, run, terminal, seed, inside, disjoint,
    run.connected (fun _ member => M.section15Select2Initial_connected _ member), count⟩

/-- Select one of the proved terminating executions. The record contains
only the actual intermediate families and final family; its properties
are established by the construction below rather than postulated inputs. -/
def section15Select2Execution (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y Z : Finset M.Atom)
    (hY : Y ⊆ A) (hZ : Z ⊆ A) :
    List M.Section15Select2Family × M.Section15Select2Family :=
  let existence := M.section15Select2_connected_terminal orientation A Y Z hY hZ
  ⟨Classical.choose existence, Classical.choose (Classical.choose_spec existence)⟩

theorem section15Select2Execution_spec (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Y Z : Finset M.Atom)
    (hY : Y ⊆ A) (hZ : Z ⊆ A) :
    let result := M.section15Select2Execution orientation A Y Z hY hZ
    M.Section15Select2Run orientation A
        (M.section15Select2Initial (Z ∪ Y)) result.1 result.2 ∧
      M.Section15Select2Terminal orientation A result.2 ∧
      Z ∪ Y ⊆ M.section15Select2Support result.2 ∧
      M.section15Select2Support result.2 ⊆ A ∧
      (↑result.2 : Set (Finset M.Atom)).Pairwise Disjoint ∧
      (∀ U ∈ result.2, M.Section15Select2Connected U) ∧
      (M.section15Select2Support result.2).card ≤ (Z ∪ Y).card + 3 * result.1.length :=
  Classical.choose_spec (Classical.choose_spec
    (M.section15Select2_connected_terminal orientation A Y Z hY hZ))

/-- Definition 15.7(4): output the union of the connected current sets of
one constructed finite execution. -/
def section15SELECT2 (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Z Y : Finset M.Atom)
    (hZ : Z ⊆ A) (hY : Y ⊆ A) : Finset M.Atom :=
  M.section15Select2Support (M.section15Select2Execution orientation A Y Z hY hZ).2

/-- The literal selected output contains all originally marked atoms and
contains no atom outside the actual source molecule. -/
theorem section15SELECT2_seed_subset (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Z Y : Finset M.Atom)
    (hZ : Z ⊆ A) (hY : Y ⊆ A) :
    Z ∪ Y ⊆ M.section15SELECT2 orientation A Z Y hZ hY ∧
      M.section15SELECT2 orientation A Z Y hZ hY ⊆ A := by
  have spec := M.section15Select2Execution_spec orientation A Y Z hY hZ
  exact ⟨spec.2.2.1, spec.2.2.2.1⟩

end
end Boltzmann.Molecule.RawIncidence
