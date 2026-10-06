module

public import Boltzmann.Molecule.Cutting.Section122
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentCount
public import Boltzmann.Molecule.Cutting.Prop123Components

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

variable {M : RawIncidence}

private theorem closed_subset_convex {A B : Finset M.Atom} (inside : B ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ A)
    (closed : ∀ a ∈ B, ∀ b ∈ A, M.Parent a b → b ∈ B) :
    ∀ a ∈ B, ∀ b ∈ B, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ B := by
  intro a ha b hb c first last
  have along : ∀ x, Relation.TransGen M.Parent a x →
      Relation.TransGen M.Parent x b → x ∈ B := by
    intro x path
    induction path with
    | single edge =>
        intro rest
        exact closed a ha _ (convex a (inside ha) b (inside hb) _ (.single edge) rest) edge
    | @tail x y beforePath edge ih =>
        intro rest
        exact closed x (ih ((Relation.TransGen.single edge).trans rest)) y
          (convex a (inside ha) b (inside hb) y (.tail beforePath edge) rest) edge
  exact along c first last

private theorem component_parent_closed (A : Finset M.Atom) (c : M.BondComponent A) :
    ∀ a ∈ M.componentOfClass A c, ∀ b ∈ A, M.Parent a b → b ∈ M.componentOfClass A c := by
  intro a ha b hb parent
  obtain ⟨haA, same⟩ := (M.mem_componentOfClass A c a).mp ha
  apply (M.mem_componentOfClass A c b).mpr
  refine ⟨hb, ?_⟩
  have edge : M.SameBondComponentWithin A ⟨a, haA⟩ ⟨b, hb⟩ :=
    Relation.EqvGen.rel _ _ (Or.inl parent)
  exact ((M.bondComponentMk_eq_iff A _ _).mpr edge).symm.trans same

/-- Original restricted physical-layer components produce the exact
convexity and native connectivity needed by the actual P12.5 tallies. -/
theorem q1217_original_layer_component_geometry
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.incidence.BondComponent (data.layers.atomsAt layer)) :
    let A := data.incidence.componentOfClass (data.layers.atomsAt layer) component
    A.Nonempty ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c,
        Relation.TransGen data.incidence.Parent a c →
        Relation.TransGen data.incidence.Parent c b → c ∈ A) ∧
      (generalCutOutputData data wf A true).incidence.IsOvConnected Finset.univ := by
  intro A
  let S := data.layers.atomsAt layer
  have layerConvex : ∀ a ∈ S, ∀ b ∈ S, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ S := by
    intro a ha b hb c first last
    have above := wf.layerWellFormed.atomLayer_le_of_precedes first
    have below := wf.layerWellFormed.atomLayer_le_of_precedes last
    have layerA := (data.layers.mem_atomsAt layer a).mp ha
    have layerB := (data.layers.mem_atomsAt layer b).mp hb
    rw [layerA] at above
    rw [layerB] at below
    apply (data.layers.mem_atomsAt layer c).mpr
    exact Subtype.ext (le_antisymm above below)
  have inside : A ⊆ S := data.incidence.componentOfClass_subset S component
  have convex := closed_subset_convex inside layerConvex (component_parent_closed S component)
  have nonempty : A.Nonempty := by
    refine ⟨(Quotient.out component).val, ?_⟩
    apply (data.incidence.mem_componentOfClass S component _).mpr
    exact ⟨(Quotient.out component).property, Quotient.out_eq component⟩
  refine ⟨nonempty, convex, ?_⟩
  let F := generalCutOutputData data wf A true
  have components : F.incidence.bondComponentNumber Finset.univ ≤ 1 := by
    have count := q1215_actual_free_component_count_le data wf wf.linePathWellFormed.bondOrientation A
    exact count.trans_eq (data.incidence.proposition129_bondComponentNumber_componentOfClass S component)
  have card : Fintype.card (F.incidence.BondComponent Finset.univ) ≤ 1 := by
    rw [F.incidence.def128_card_bondComponent]
    exact components
  letI : Subsingleton (F.incidence.BondComponent Finset.univ) :=
    Fintype.card_le_one_iff_subsingleton.mp card
  intro a _ b _
  apply F.incidence.ovConnected_of_sameBondComponent_univ
  apply (F.incidence.bondComponentMk_eq_iff Finset.univ _ _).mp
  exact Subsingleton.elim _ _

end Boltzmann.HardSphere
