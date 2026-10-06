module

public import Boltzmann.Molecule.Section10.ExactLayerCyclePaths
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# The original exact layer forests supply the Lemma 12.6 cycle endpoints

A same-layer bond and a genuine directed detour force both endpoint atoms
to be C-atoms. At an O endpoint the remaining detour connects its two
incident lines while avoiding that very atom. Proposition 10.4's already
proved exact-forest seriality then contradicts their equal orientation.
The detour form is retained for the actual parent-convex free restriction.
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
  | refl =>
      intro S _ ha hb
      exact Relation.EqvGen.refl _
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

private theorem no_same_side_serial {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {a : M.Atom} {e f : M.Edge} {side : Side}
    (he : M.EdgeAtAtomOnSide a side e) (hf : M.EdgeAtAtomOnSide a side f)
    (serial : M.SerialAt a e f ∨ M.SerialAt a f e) : False := by
  cases side <;> rcases serial with serial | serial
  · exact acyclic a (.single ⟨f, M.parentVia_of_edgeAtAtomOnSide path hf serial.2.1⟩)
  · exact acyclic a (.single ⟨e, M.parentVia_of_edgeAtAtomOnSide path he serial.2.1⟩)
  · exact acyclic a (.single ⟨e, M.parentVia_of_edgeAtAtomOnSide path serial.1 he⟩)
  · exact acyclic a (.single ⟨f, M.parentVia_of_edgeAtAtomOnSide path serial.1 hf⟩)

/-- Source-facing form of Proposition 10.4(3) used after parent-convex
restriction: the detour contains a genuine intermediate original atom.
No cycle-end or target goodness hypothesis is introduced. -/
theorem q1217_exact_forest_parent_detour_endpoints
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    {n q n' : data.incidence.Atom}
    (same : data.layers.atomLayer n = data.layers.atomLayer n')
    (direct : data.incidence.Parent n n')
    (upper : data.incidence.Precedes q n) (lower : data.incidence.Precedes n' q) :
    data.incidence.atomKind n = .C ∧ data.incidence.atomKind n' = .C := by
  obtain ⟨e, directEdge⟩ := direct
  have first : data.incidence.atomKind n = .C := by
    cases kind : data.incidence.atomKind n with
    | C => rfl
    | O =>
      exfalso
      obtain ⟨a, firstStep, rest⟩ := Relation.TransGen.head'_iff.mp upper
      have detour : data.incidence.Precedes n' a := lower.trans_right rest
      obtain ⟨f, firstEdge⟩ := firstStep
      have different : f ≠ e := by
        intro equal
        have owner := data.incidence.eq_of_edgeAtAtomOnSide wf.linePathWellFormed
          (equal ▸ firstEdge.2.2) directEdge.2.2
        exact wf.parentAcyclic n' (owner ▸ detour)
      let S := (data.layers.atomsAt (data.layers.atomLayer n)).erase n
      have inside : ∀ x, Relation.ReflTransGen data.incidence.Parent a x →
          Relation.ReflTransGen data.incidence.Parent x n' → x ∈ S := by
        intro x left right
        have down : data.incidence.Precedes x n := .head' ⟨f, firstEdge⟩ left
        have hne : x ≠ n := fun equal => wf.parentAcyclic n (equal ▸ down)
        have hi := wf.layerWellFormed.atomLayer_le_of_precedes down
        have lo := layer_le_weak wf right
        have eqLayer : data.layers.atomLayer x = data.layers.atomLayer n := by
          apply Subtype.ext
          rw [← same] at lo
          exact le_antisymm hi lo
        exact Finset.mem_erase.mpr ⟨hne, (data.layers.mem_atomsAt _ _).mpr eqLayer⟩
      have ha : a ∈ S := inside a .refl detour.to_reflTransGen
      have hn' : n' ∈ S := inside n' detour.to_reflTransGen .refl
      let omitted : data.LayerOAtom (data.layers.atomLayer n) := ⟨⟨n, kind⟩, rfl⟩
      have serial := data.exactLayer_serial_at_O_of_avoiding_connection wf _ omitted
        (forest _) f e different ⟨.bottom, firstEdge.2.1⟩ ⟨.bottom, directEdge.2.1⟩
        ⟨a, n', ha, hn', (data.incidence.parentVia_atomsOnLine firstEdge).2,
          (data.incidence.parentVia_atomsOnLine directEdge).2,
          path_connected detour.to_reflTransGen S inside ha hn'⟩
      exact no_same_side_serial wf.linePathWellFormed wf.parentAcyclic
        firstEdge.2.1 directEdge.2.1 serial
  have last : data.incidence.atomKind n' = .C := by
    cases kind : data.incidence.atomKind n' with
    | C => rfl
    | O =>
      exfalso
      obtain ⟨a, rest, lastStep⟩ := Relation.TransGen.tail'_iff.mp lower
      have detour : data.incidence.Precedes a n := upper.trans_left rest
      obtain ⟨f, lastEdge⟩ := lastStep
      have different : f ≠ e := by
        intro equal
        have owner := data.incidence.eq_of_edgeAtAtomOnSide wf.linePathWellFormed
          (equal ▸ lastEdge.2.1) directEdge.2.1
        exact wf.parentAcyclic n (owner ▸ detour)
      let S := (data.layers.atomsAt (data.layers.atomLayer n')).erase n'
      have inside : ∀ x, Relation.ReflTransGen data.incidence.Parent n x →
          Relation.ReflTransGen data.incidence.Parent x a → x ∈ S := by
        intro x left right
        have down : data.incidence.Precedes n' x := .tail' right ⟨f, lastEdge⟩
        have hne : x ≠ n' := fun equal => wf.parentAcyclic n' (equal ▸ down)
        have hi := layer_le_weak wf left
        have lo := wf.layerWellFormed.atomLayer_le_of_precedes down
        have eqLayer : data.layers.atomLayer x = data.layers.atomLayer n' := by
          apply Subtype.ext
          rw [same] at hi
          exact le_antisymm hi lo
        exact Finset.mem_erase.mpr ⟨hne, (data.layers.mem_atomsAt _ _).mpr eqLayer⟩
      have hn : n ∈ S := inside n .refl detour.to_reflTransGen
      have ha : a ∈ S := inside a detour.to_reflTransGen .refl
      let omitted : data.LayerOAtom (data.layers.atomLayer n') := ⟨⟨n', kind⟩, rfl⟩
      have serial := data.exactLayer_serial_at_O_of_avoiding_connection wf _ omitted
        (forest _) f e different ⟨.top, lastEdge.2.2⟩ ⟨.top, directEdge.2.2⟩
        ⟨a, n, ha, hn, (data.incidence.parentVia_atomsOnLine lastEdge).1,
          (data.incidence.parentVia_atomsOnLine directEdge).1,
          Relation.EqvGen.symm _ _ (path_connected detour.to_reflTransGen S inside hn ha)⟩
      exact no_same_side_serial wf.linePathWellFormed wf.parentAcyclic
        lastEdge.2.2 directEdge.2.2 serial
  exact ⟨first, last⟩

/-- The exact original layer forests prove the named cycle endpoint input
of Lemma 12.6, with its original molecule and layer assignment. -/
theorem q1217_cycle_ends_of_exact_layer_forests
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer) :
    data.incidence.CycleEndsAreCAtoms data.layers := by
  intro n n' same direct chain
  obtain ⟨chain, nonempty, _kinds, connected⟩ := chain
  cases chain with
  | nil => exact (nonempty rfl).elim
  | cons q rest =>
      have first := (List.isChain_cons.mp connected).1 q rfl
      have last := data.incidence.precedes_of_isChain_ovParent wf.linePathWellFormed q
        (rest ++ [n']) (List.isChain_cons.mp connected).2 n' (by simp)
      exact q1217_exact_forest_parent_detour_endpoints data wf forest same direct
        (data.incidence.precedes_of_ovParent wf.linePathWellFormed first) last

end Boltzmann.HardSphere
