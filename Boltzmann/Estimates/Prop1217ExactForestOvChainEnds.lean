module

public import Boltzmann.Molecule.Section10.ExactLayerCyclePaths
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# Exact forests supply the true ov-segment cycle endpoints

Lemma12.6 also encounters a bond represented by an ov-segment through
O-atoms. Keep that segment rather than replacing it by a Parent step.
The two original endpoint ports and the genuine C-chain create the exact
same-layer connection avoiding the endpoint required by Proposition10.4.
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

private theorem same_side_not_serial {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {a : M.Atom} {e f : M.Edge} {side : Side}
    (he : M.EdgeAtAtomOnSide a side e) (hf : M.EdgeAtAtomOnSide a side f)
    (serial : M.SerialAt a e f ∨ M.SerialAt a f e) : False := by
  cases side <;> rcases serial with serial | serial
  · exact acyclic a (.single ⟨f, M.parentVia_of_edgeAtAtomOnSide path hf serial.2.1⟩)
  · exact acyclic a (.single ⟨e, M.parentVia_of_edgeAtAtomOnSide path he serial.2.1⟩)
  · exact acyclic a (.single ⟨e, M.parentVia_of_edgeAtAtomOnSide path serial.1 he⟩)
  · exact acyclic a (.single ⟨f, M.parentVia_of_edgeAtAtomOnSide path serial.1 hf⟩)

private theorem first_C
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    {n q n' : data.incidence.Atom}
    (same : data.layers.atomLayer n = data.layers.atomLayer n')
    (direct : data.incidence.OvParent n n') (first : data.incidence.OvParent n q)
    (qC : data.incidence.atomKind q = .C) (lower : data.incidence.Precedes n' q) :
    data.incidence.atomKind n = .C := by
  let M := data.incidence
  cases kind : M.atomKind n with
  | C => rfl
  | O =>
    exfalso
    obtain ⟨e, e', eAt, e'At, eChain⟩ := direct
    obtain ⟨f, f', fAt, f'At, fChain⟩ := first
    have upper : M.Precedes q n := M.precedes_of_ovParent wf.linePathWellFormed ⟨f, f', fAt, f'At, fChain⟩
    have different : f ≠ e := by
      intro equal
      obtain ⟨p, _owner, side, edge⟩ := M.exists_port_of_edgeAtAtomOnSide eAt
      have seesLast : M.SeesAtom p n' := Or.inl ⟨side, e', e'At, by rw [edge]; exact eChain⟩
      have seesQ : M.SeesAtom p q := Or.inl ⟨side, f', f'At, by rw [edge]; exact equal ▸ fChain⟩
      rcases M.eq_or_precedes_of_seesAtom_bottom wf.linePathWellFormed side seesLast seesQ qC with same | reverse
      · exact wf.parentAcyclic q (same ▸ lower)
      · exact wf.parentAcyclic.precedes_asymm lower reverse
    let S := (data.layers.atomsAt (data.layers.atomLayer n)).erase n
    have inside : ∀ x, Relation.ReflTransGen M.Parent q x →
        Relation.ReflTransGen M.Parent x n' → x ∈ S := by
      intro x left right
      have down : M.Precedes x n := upper.trans_left left
      have hne : x ≠ n := fun equal => wf.parentAcyclic n (equal ▸ down)
      have hi := wf.layerWellFormed.atomLayer_le_of_precedes down
      have lo := layer_le_weak wf right
      have layer : data.layers.atomLayer x = data.layers.atomLayer n := by
        apply Subtype.ext
        rw [← same] at lo
        exact le_antisymm hi lo
      exact Finset.mem_erase.mpr ⟨hne, (data.layers.mem_atomsAt _ _).mpr layer⟩
    have qIn : q ∈ S := inside q .refl lower.to_reflTransGen
    have lastIn : n' ∈ S := inside n' lower.to_reflTransGen .refl
    have qLine : M.AtomOnLine q (M.lineOfEdge f) := by
      rw [← serial_chain_line fChain]
      exact data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide f'At
    have lastLine : M.AtomOnLine n' (M.lineOfEdge e) := by
      rw [← serial_chain_line eChain]
      exact data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide e'At
    let omitted : data.LayerOAtom (data.layers.atomLayer n) := ⟨⟨n, kind⟩, rfl⟩
    have serial := data.exactLayer_serial_at_O_of_avoiding_connection wf _ omitted (forest _) f e
      different ⟨.bottom, fAt⟩ ⟨.bottom, eAt⟩
      ⟨q, n', qIn, lastIn, qLine, lastLine, path_connected lower.to_reflTransGen S inside qIn lastIn⟩
    exact same_side_not_serial wf.linePathWellFormed wf.parentAcyclic fAt eAt serial

private theorem last_C
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    {n q n' : data.incidence.Atom}
    (same : data.layers.atomLayer n = data.layers.atomLayer n')
    (direct : data.incidence.OvParent n n') (last : data.incidence.OvParent q n')
    (qC : data.incidence.atomKind q = .C) (upper : data.incidence.Precedes q n) :
    data.incidence.atomKind n' = .C := by
  let M := data.incidence
  cases kind : M.atomKind n' with
  | C => rfl
  | O =>
    exfalso
    obtain ⟨e, e', eAt, e'At, eChain⟩ := direct
    obtain ⟨f, f', fAt, f'At, fChain⟩ := last
    have lower : M.Precedes n' q := M.precedes_of_ovParent wf.linePathWellFormed ⟨f, f', fAt, f'At, fChain⟩
    have different : f' ≠ e' := by
      intro equal
      obtain ⟨p, _owner, side, edge⟩ := M.exists_port_of_edgeAtAtomOnSide e'At
      have seesFirst : M.SeesAtom p n := Or.inr ⟨side, e, eAt, by rw [edge]; exact eChain⟩
      have seesQ : M.SeesAtom p q := Or.inr ⟨side, f, fAt, by rw [edge]; exact equal ▸ fChain⟩
      rcases M.eq_or_precedes_of_seesAtom_top wf.linePathWellFormed side seesFirst seesQ qC with same | reverse
      · exact wf.parentAcyclic q (same ▸ upper)
      · exact wf.parentAcyclic.precedes_asymm upper reverse
    let S := (data.layers.atomsAt (data.layers.atomLayer n')).erase n'
    have inside : ∀ x, Relation.ReflTransGen M.Parent n x →
        Relation.ReflTransGen M.Parent x q → x ∈ S := by
      intro x left right
      have down : M.Precedes n' x := lower.trans_right right
      have hne : x ≠ n' := fun equal => wf.parentAcyclic n' (equal ▸ down)
      have hi := layer_le_weak wf left
      have lo := wf.layerWellFormed.atomLayer_le_of_precedes down
      have layer : data.layers.atomLayer x = data.layers.atomLayer n' := by
        apply Subtype.ext
        rw [same] at hi
        exact le_antisymm hi lo
      exact Finset.mem_erase.mpr ⟨hne, (data.layers.mem_atomsAt _ _).mpr layer⟩
    have firstIn : n ∈ S := inside n .refl upper.to_reflTransGen
    have qIn : q ∈ S := inside q upper.to_reflTransGen .refl
    have qLine : M.AtomOnLine q (M.lineOfEdge f') := by
      rw [serial_chain_line fChain]
      exact data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide fAt
    have firstLine : M.AtomOnLine n (M.lineOfEdge e') := by
      rw [serial_chain_line eChain]
      exact data.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide eAt
    let omitted : data.LayerOAtom (data.layers.atomLayer n') := ⟨⟨n', kind⟩, rfl⟩
    have serial := data.exactLayer_serial_at_O_of_avoiding_connection wf _ omitted (forest _) f' e'
      different ⟨.top, f'At⟩ ⟨.top, e'At⟩
      ⟨q, n, qIn, firstIn, qLine, firstLine,
        Relation.EqvGen.symm _ _ (path_connected upper.to_reflTransGen S inside firstIn qIn)⟩
    exact same_side_not_serial wf.linePathWellFormed wf.parentAcyclic f'At e'At serial

/-- The same-layer ov-segment and the actual nonempty C-chain have C
endpoints, even when the direct ov-segment crosses O-atoms. This is the
source instance of Proposition10.4 needed by the full Lemma12.6 branch. -/
theorem q1217_exact_forest_ov_chain_endpoints
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    {n n' : data.incidence.Atom}
    (same : data.layers.atomLayer n = data.layers.atomLayer n')
    (direct : data.incidence.OvParent n n') (chain : data.incidence.CChainFrom n n') :
    data.incidence.atomKind n = .C ∧ data.incidence.atomKind n' = .C := by
  let M := data.incidence
  obtain ⟨chain, nonempty, kinds, connected⟩ := chain
  cases chain with
  | nil => exact (nonempty rfl).elim
  | cons q rest =>
    have first := (List.isChain_cons.mp connected).1 q rfl
    have firstKind := kinds q List.mem_cons_self
    have lower := M.precedes_of_isChain_ovParent wf.linePathWellFormed q
      (rest ++ [n']) (List.isChain_cons.mp connected).2 n' (by simp)
    obtain ⟨last, lastIn, lastParent⟩ := M.exists_last_of_isChain_ovParent (q :: rest) n'
      (by simp) (List.isChain_cons.mp connected).2
    have lastKind := kinds last lastIn
    have upper := M.precedes_of_isChain_ovParent wf.linePathWellFormed n
      ((q :: rest) ++ [n']) connected last (List.mem_append_left _ lastIn)
    exact ⟨first_C data wf forest same direct first firstKind lower,
      last_C data wf forest same direct lastParent lastKind upper⟩

end Boltzmann.HardSphere
