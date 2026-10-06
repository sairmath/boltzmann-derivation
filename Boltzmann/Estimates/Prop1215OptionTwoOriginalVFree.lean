module

public import Boltzmann.Estimates.Prop1215OptionTwoActualFreeTree

/-!
# Actual free DOWN on an original Definition 12.14 V component

The actual thin order makes a whole thin layer parent-convex. Definition
12.14 V is a union of its original bond components; its components inherit
that convexity and the original lower forest. Materialize the exact source
component as free and run the already constructed original DOWN once.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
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

/-- The components are the literal original V components, with convexity,
connectedness, nonemptiness and forest property derived from the original
thin order and lower forest. -/
theorem q1215_original_V_component_geometry
    (data : MoleculeData) (wf : data.WellFormed)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let M := data.incidence
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := M.definition1214LayerV hbond R lower upper Y
    ∀ c : M.BondComponent V,
      let A := M.componentOfClass V c
      A.Nonempty ∧
      (∀ a b : M.AtomIn A, M.SameBondComponentWithin A a b) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ x,
        Relation.TransGen M.Parent a x → Relation.TransGen M.Parent x b → x ∈ A) ∧
      M.IsForestIn hbond A := by
  classical
  intro M hbond V c A
  let D := R.atomsAtThin lower
  let W := R.atomsAtThin upper ∪ Y
  have layerConvex : ∀ a ∈ D, ∀ b ∈ D, ∀ x,
      Relation.TransGen M.Parent a x → Relation.TransGen M.Parent x b → x ∈ D := by
    intro a ha b hb x first last
    have above := q1215_thin_parent_path_order M R ordered first
    have below := q1215_thin_parent_path_order M R ordered last
    rw [(R.mem_atomsAtThin lower a).mp ha |>.2] at above
    rw [(R.mem_atomsAtThin lower b).mp hb |>.2] at below
    exact (R.mem_atomsAtThin lower x).mpr ⟨by simp [empty], ThinLayer.le_antisymm above below⟩
  have vInside : V ⊆ D := M.ud_definition1214V_subset hbond D W
  have vClosed : ∀ a ∈ V, ∀ b ∈ D, M.Parent a b → b ∈ V := by
    intro a ha b hb parent
    obtain ⟨haD, attached⟩ := (M.ud_mem_definition1214V hbond D W a).mp ha
    apply (M.ud_mem_definition1214V hbond D W b).mpr
    refine ⟨hb, ?_⟩
    have edge : M.SameBondComponentWithin D ⟨a, haD⟩ ⟨b, hb⟩ :=
      Relation.EqvGen.rel _ _ (Or.inl parent)
    have same := (M.bondComponentMk_eq_iff D _ _).mpr edge
    change M.atomBondComponent D ⟨a, haD⟩ = M.atomBondComponent D ⟨b, hb⟩ at same
    change (M.udBondsBetween hbond (M.componentOfClass D (M.atomBondComponent D ⟨b, hb⟩)) W).Nonempty
    rw [← same]
    exact attached
  have vConvex := closed_subset_convex vInside layerConvex vClosed
  have inside : A ⊆ V := M.componentOfClass_subset V c
  have componentConvex := closed_subset_convex inside vConvex (component_parent_closed V c)
  have nonempty : A.Nonempty := by
    refine ⟨(Quotient.out c).val, ?_⟩
    apply (M.mem_componentOfClass V c _).mpr
    exact ⟨(Quotient.out c).property, Quotient.out_eq c⟩
  have sourceForest : M.IsForestIn hbond A := by
    have monotone := M.def128_recollisionNumber_subset_le hbond (inside.trans vInside)
    have nonnegative := M.recollisionNumber_nonneg hbond A
    change M.recollisionNumber hbond D = 0 at forest
    unfold IsForestIn
    omega
  exact ⟨nonempty, M.lemma127_isConnectedIn_componentOfClass V c, componentConvex, sourceForest⟩

/-- Apply the free branch of Option 2 to this exact original V component.
No native tree, shape or count hypotheses are needed. -/
theorem q1215_option2_original_V_free_component_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let V := data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y
    ∀ c : data.incidence.BondComponent V,
      let A := data.incidence.componentOfClass V c
      let free := generalCutOutputData data wf A true
      ∃ (fin : DownState free.incidence) (T : free.incidence.proposition1217Tally),
        free.incidence.DownCountedRun free.incidence.initialDownState fin 0 1 0 ∧
        fin.remaining = ∅ ∧ T.start = Finset.univ ∧
        free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin ∧
        T.fourCount = 1 ∧
        ∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 := by
  intro V c A free
  obtain ⟨nonempty, connected, convex, tree⟩ :=
    q1215_original_V_component_geometry data wf R empty ordered lower upper Y forest c
  exact q1215_option2_actual_free_tree_down data wf regular noTwo full A nonempty connected convex tree

end Boltzmann.HardSphere
