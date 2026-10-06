module

public import Boltzmann.Molecule.Section10.ExactLayerCyclePaths
public import Boltzmann.Molecule.Cutting.Proposition125
public import Boltzmann.Molecule.Cutting.Prop125Choice1
public import Boltzmann.Molecule.Cutting.OvOrder

/-!
# The original forest supplies the descent input of Choice 1

The two halves of the literal Parent descent avoid its specified O-atom.
They lift to the graph with that original O-edge erased. The closing
ov-segments retain their lines and meet at the actual common endpoint;
they need not be disjoint from the descent. This is the source producer
needed by P12.5 Choice1, not an assumed cycle/seriality or exception budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem path_connected {M : RawIncidence} {a b : M.Atom}
    (walk : Relation.ReflTransGen M.Parent a b) :
    ∀ (S : Finset M.Atom),
      (∀ x, Relation.ReflTransGen M.Parent a x →
        Relation.ReflTransGen M.Parent x b → x ∈ S) →
      ∀ (ha : a ∈ S) (hb : b ∈ S),
        M.SameBondComponentWithin S ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction walk with
  | refl => intro S _ ha hb; exact Relation.EqvGen.refl _
  | @tail b c walk edge ih =>
      intro S inside ha hc
      have hb : b ∈ S := inside b walk (.single edge)
      exact Relation.EqvGen.trans _ _ _
        (ih S (fun x left right => inside x left (right.tail edge)) ha hb)
        (Relation.EqvGen.rel _ _ (Or.inl edge))

private theorem layer_le_weak {data : MoleculeData} (wf : data.WellFormed)
    {a b : data.incidence.Atom} (walk : Relation.ReflTransGen data.incidence.Parent a b) :
    (data.layers.atomLayer b).1 ≤ (data.layers.atomLayer a).1 := by
  induction walk with
  | refl => exact le_refl _
  | tail _ edge ih => exact (wf.parentLayersMonotone edge).trans ih

private theorem serial_chain_line {M : RawIncidence} {a b : M.Edge}
    (walk : Relation.ReflTransGen M.OSerialNext a b) : M.lineOfEdge a = M.lineOfEdge b := by
  induction walk with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (M.lineOfEdge_eq_of_oSerialNext edge)

/-- Source exact forests supply the actual Proposition10.4(3) descent
instance used by Choice1, with cross-O ov-parenthood left intact. -/
theorem q1217_exact_forest_choice_one_seriality
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer) :
    data.incidence.p125Prop104Three data.layers := by
  intro n n' q x y z e f same direct last kind upper eVia fVia lower
  let M := data.incidence
  have lastReach : Relation.TransGen M.Parent q n' :=
    M.precedes_of_ovParent wf.linePathWellFormed last
  have yx : M.Parent y x := ⟨e, eVia⟩
  have xz : M.Parent x z := ⟨f, fVia⟩
  have nx : Relation.TransGen M.Parent n x := Relation.TransGen.trans_right upper (.single yx)
  have xq : Relation.TransGen M.Parent x q := Relation.TransGen.trans_left (.single xz) lower
  have xn' := xq.trans lastReach
  let layer := data.layers.atomLayer n
  have layerOf (a : M.Atom) (above : Relation.ReflTransGen M.Parent n a)
      (below : Relation.ReflTransGen M.Parent a n') : data.layers.atomLayer a = layer := by
    apply Subtype.ext
    have hi := layer_le_weak wf above
    have lo := layer_le_weak wf below
    rw [← same] at lo
    exact le_antisymm hi lo
  have xLayer : data.layers.atomLayer x = layer := layerOf x nx.to_reflTransGen xn'.to_reflTransGen
  let omitted : data.LayerOAtom layer := ⟨⟨x, kind⟩, xLayer⟩
  let S := (data.layers.atomsAt layer).erase x
  have upperInside : ∀ a, Relation.ReflTransGen M.Parent n a →
      Relation.ReflTransGen M.Parent a y → a ∈ S := by
    intro a above below
    have ax : Relation.TransGen M.Parent a x := Relation.TransGen.trans_right below (.single yx)
    have ne : a ≠ x := by
      intro equal
      exact wf.parentAcyclic x (equal ▸ ax)
    exact Finset.mem_erase.mpr ⟨ne, (data.layers.mem_atomsAt _ _).mpr
      (layerOf a above (ax.trans xn').to_reflTransGen)⟩
  have lowerInside : ∀ a, Relation.ReflTransGen M.Parent z a →
      Relation.ReflTransGen M.Parent a q → a ∈ S := by
    intro a above below
    have xa : Relation.TransGen M.Parent x a := Relation.TransGen.trans_left (.single xz) above
    have ne : a ≠ x := by
      intro equal
      exact wf.parentAcyclic x (equal ▸ xa)
    exact Finset.mem_erase.mpr ⟨ne, (data.layers.mem_atomsAt _ _).mpr
      (layerOf a (nx.trans xa).to_reflTransGen
        (Relation.TransGen.trans_right below lastReach).to_reflTransGen)⟩
  have nIn : n ∈ S := upperInside n .refl upper
  have yIn : y ∈ S := upperInside y upper .refl
  have zIn : z ∈ S := lowerInside z .refl lower
  have qIn : q ∈ S := lowerInside q lower .refl
  have lastIn : n' ∈ S := by
    refine Finset.mem_erase.mpr ⟨?_, (data.layers.mem_atomsAt _ _).mpr same.symm⟩
    intro equal
    exact wf.parentAcyclic x (equal ▸ xn')
  obtain ⟨u, v, uAt, vAt, uv⟩ := direct
  obtain ⟨r, s, rAt, sAt, rs⟩ := last
  have nLine := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide uAt
  have qLine := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide rAt
  have n'LineU : M.AtomOnLine n' (M.lineOfEdge u) := by
    rw [← serial_chain_line uv]
    exact data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide vAt
  have n'LineR : M.AtomOnLine n' (M.lineOfEdge r) := by
    rw [← serial_chain_line rs]
    exact data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide sAt
  have yLine := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide eVia.2.1
  have zLine := data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide fVia.2.2
  have yLayer := (data.layers.mem_atomsAt _ _).mp (Finset.mem_erase.mp yIn).2
  have zLayer := (data.layers.mem_atomsAt _ _).mp (Finset.mem_erase.mp zIn).2
  have qLayer := (data.layers.mem_atomsAt _ _).mp (Finset.mem_erase.mp qIn).2
  let ul := data.exactLayerLineOfAtomOnLine wf layer n rfl (M.lineOfEdge u) nLine
  let rl := data.exactLayerLineOfAtomOnLine wf layer q qLayer (M.lineOfEdge r) qLine
  let el := data.exactLayerLineOfAtomOnLine wf layer y yLayer (M.lineOfEdge e) yLine
  let fl := data.exactLayerLineOfAtomOnLine wf layer z zLayer (M.lineOfEdge f) zLine
  have up := data.exactLayer_deletedO_sameComponent_of_bond_path wf layer omitted
    (path_connected upper S upperInside nIn yIn) ul el nLine yLine
  have down := data.exactLayer_deletedO_sameComponent_of_bond_path wf layer omitted
    (path_connected lower S lowerInside zIn qIn) fl rl zLine qLine
  have closing := data.exactLayer_deletedO_sameComponent_of_bond_path wf layer omitted
    (Relation.EqvGen.refl (⟨n', lastIn⟩ : M.AtomIn S)) ul rl n'LineU n'LineR
  have distinct : f ≠ e := by
    intro equal
    have self := M.parentVia_of_edgeAtAtomOnSide wf.linePathWellFormed fVia.2.1 (equal ▸ eVia.2.2)
    exact wf.parentAcyclic x (.single ⟨f, self⟩)
  have serial := data.exactLayer_serial_at_O_of_deleted_graph_connection wf layer omitted
    (forest layer) f e distinct ⟨.bottom, fVia.2.1⟩ ⟨.top, eVia.2.2⟩ fl el rfl rfl
    (Relation.EqvGen.trans _ _ _ down
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ closing) up))
  refine ⟨x, kind, ?_⟩
  rcases serial with serial | reverse
  · exact serial
  · have self := M.parentVia_of_edgeAtAtomOnSide wf.linePathWellFormed fVia.2.1 reverse.2.1
    exact (wf.parentAcyclic x (.single ⟨f, self⟩)).elim

private theorem c_chain_list {M : RawIncidence} {n q : M.Atom}
    (chain : Relation.TransGen M.OvCStep n q) :
    ∃ atoms : List M.Atom, atoms ≠ [] ∧ (∀ a ∈ atoms, M.atomKind a = .C) ∧
      List.IsChain M.OvParent (n :: atoms) ∧ atoms.getLast? = some q := by
  induction chain with
  | @single q step => exact ⟨[q], by simp, by simpa using step.2, by simpa using step.1, rfl⟩
  | @tail q r _ step ih =>
      obtain ⟨atoms, nonempty, kinds, connected, last⟩ := ih
      refine ⟨atoms ++ [r], by simp, ?_, ?_, by simp⟩
      · intro a member
        rcases List.mem_append.mp member with member | member
        · exact kinds a member
        · simpa using (List.mem_singleton.mp member) ▸ step.2
      · apply List.IsChain.append connected (by simp)
        intro a ha b hb
        have aq : a = q := by simpa only [List.getLast?_cons_of_ne_nil nonempty, last, Option.mem_def, Option.some.injEq] using ha.symm
        have br : b = r := by simpa using hb.symm
        exact aq ▸ br ▸ step.1

/-- The exact forest discharges the named descendant-chain assumption of
the existing original Choice1 legal cutting producer. -/
theorem q1217_exact_forest_descendant_ov_parent_chain
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer) :
    data.incidence.DescendantOvParentChain data.layers := by
  intro n n' q same direct descendant last qC
  obtain ⟨e, serial⟩ := data.incidence.p125_exists_serialPath
    (q1217_exact_forest_choice_one_seriality data wf forest) same direct last descendant .refl
  have chain := data.incidence.p125_transGen_ovCStep_of_serialPath serial qC
  obtain ⟨atoms, nonempty, kinds, connected, lastQ⟩ := c_chain_list chain
  refine ⟨atoms, nonempty, kinds, ?_⟩
  apply List.IsChain.append connected (by simp)
  intro a ha b hb
  have aq : a = q := by simpa only [List.getLast?_cons_of_ne_nil nonempty, lastQ, Option.mem_def, Option.some.injEq] using ha.symm
  have bn' : b = n' := by simpa using hb.symm
  exact aq ▸ bn' ▸ last

end Boltzmann.HardSphere
