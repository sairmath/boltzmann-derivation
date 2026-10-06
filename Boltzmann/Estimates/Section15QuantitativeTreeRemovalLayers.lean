module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalCarriers
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Section 15 tree, file 9: the layers, roots and profile of `M°`

Locked source: arXiv:2408.07818v3, printed page 178 (removal of the isolated
empty top roots, the definitions of `ρ'` and `κ`), Definitions 3.13 and 3.18
(printed pages 29–31) and Definition 7.1 (printed page 62).

`M°` keeps the layer bounds and every layer value, so a layer of `M°` is a
layer of `M`. An isolated top root occurs only in the top layer. Hence:
* every layer of `M°` has the atoms of the same layer of `M`, and the lines
  of `M` outside `J(M)` occurring (crossing) there;
* every layer of `M°` has the same induced bond multigraph, up to the
  literal carrier renaming, so `R_k` is unchanged (Definition 3.13);
* below the top the crossing numbers `s_k` are unchanged, and at the top
  exactly the `|J(M)|` isolated roots are lost.

Consequently `|M|`, `ρ'` and `κ` are unchanged (target R3), `s° + |J(M)| = s`,
the root labels of `M°` are those of `M` outside `J(M)`, `J(M°) = ∅`
(target R2), and `s° ≤ κ + ρ'` (target R4): every root of `M` outside `J(M)`
meets `M_ℓ`, crosses a lower layer, or has initial support.

Nonclaims: no clause of Definition 3.20 is transported here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.Estimates.Section15QuantitativeCount Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

/-! ## An isolated top root occurs only in the top layer -/

theorem isolated_eq_top_of_occurs {source : InitialGainMolecule}
    {line : source.molecule.data.incidence.Line} (isolated : IsIsolatedTopRootLine source line)
    {layer : AtomLayer source.molecule.data.layers.bounds}
    (occurs : source.molecule.data.layers.LineOccursAt line layer) :
    layer = source.molecule.data.layers.bounds.top := by
  apply Subtype.ext
  have born := isolated.2.2.1
  have start := occurs.1
  have upper := AtomLayer.le_upper layer
  change layer.1 = source.molecule.data.layers.bounds.ellHi
  omega

/-- An isolated top root is an occurring line of the top layer. -/
theorem isolated_mem_linesOccurringAt_top {source : InitialGainMolecule}
    {line : source.molecule.data.incidence.Line} (isolated : IsIsolatedTopRootLine source line) :
    line ∈ source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top :=
  isolated.2.1.1

variable (source : InitialGainMolecule)

/-! ## Layers read back -/

theorem removal_mem_atomsAt_iff (atom : (removal source).molecule.data.incidence.Atom)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    atom ∈ (removal source).molecule.data.layers.atomsAt layer ↔
      removalAtomOf source atom ∈ source.molecule.data.layers.atomsAt layer := by
  rw [LayerData.mem_atomsAt, LayerData.mem_atomsAt]
  rfl

theorem removal_lineOccursAt_iff (line : (removal source).molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.layers.LineOccursAt line layer ↔
      source.molecule.data.layers.LineOccursAt (removalLineOf source line) layer :=
  Iff.rfl

theorem removal_lineCrossesAt_iff (line : (removal source).molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.layers.LineCrossesAt line layer ↔
      source.molecule.data.layers.LineCrossesAt (removalLineOf source line) layer :=
  Iff.rfl

theorem removal_isRootLine_iff (line : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.data.layers.IsRootLine line ↔
      source.molecule.data.layers.IsRootLine (removalLineOf source line) :=
  Iff.rfl

theorem removal_mem_linesOccurringAt_iff (line : (removal source).molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    line ∈ (removal source).molecule.data.layers.linesOccurringAt layer ↔
      removalLineOf source line ∈ source.molecule.data.layers.linesOccurringAt layer := by
  rw [LayerData.mem_linesOccurringAt, LayerData.mem_linesOccurringAt]
  exact removal_lineOccursAt_iff source line layer

theorem removal_mem_linesCrossingAt_iff (line : (removal source).molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    line ∈ (removal source).molecule.data.layers.linesCrossingAt layer ↔
      removalLineOf source line ∈ source.molecule.data.layers.linesCrossingAt layer := by
  rw [LayerData.mem_linesCrossingAt, LayerData.mem_linesCrossingAt]
  exact removal_lineCrossesAt_iff source line layer

/-- The line embedding of `M°` into `M`. -/
def removalLineEmbedding :
    (removal source).molecule.data.incidence.Line ↪ source.molecule.data.incidence.Line :=
  ⟨removalLineOf source, removalLineOf_injective source⟩

/-- The atom embedding of `M°` into `M`. -/
def removalAtomEmbedding :
    (removal source).molecule.data.incidence.Atom ↪ source.molecule.data.incidence.Atom :=
  ⟨removalAtomOf source, removalAtomOf_injective source⟩

theorem removal_atomsAt_map (layer : AtomLayer source.molecule.data.layers.bounds) :
    ((removal source).molecule.data.layers.atomsAt layer).map (removalAtomEmbedding source) =
      source.molecule.data.layers.atomsAt layer := by
  ext atom
  simp only [Finset.mem_map, removalAtomEmbedding, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨kept, member, rfl⟩
    exact (removal_mem_atomsAt_iff source kept layer).mp member
  · intro member
    refine ⟨removalAtomFor source atom, ?_, removalAtomOf_removalAtomFor source atom⟩
    rw [removal_mem_atomsAt_iff, removalAtomOf_removalAtomFor]
    exact member

/-- Lines filtered by a layer predicate, read back: exactly the original
lines outside `J(M)` with the same property. -/
private theorem removal_filter_map (property : source.molecule.data.incidence.Line → Prop)
    (property' : (removal source).molecule.data.incidence.Line → Prop)
    [DecidablePred property] [DecidablePred property']
    (same : ∀ line, property' line ↔ property (removalLineOf source line)) :
    ((removal source).molecule.data.incidence.lineFinset.filter property').map
        (removalLineEmbedding source) =
      (source.molecule.data.incidence.lineFinset.filter property).filter
        (fun line => ¬ IsIsolatedTopRootLine source line) := by
  ext line
  simp only [Finset.mem_map, Finset.mem_filter, RawIncidence.mem_lineFinset, true_and,
    removalLineEmbedding, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨kept, holds, rfl⟩
    exact ⟨(same kept).mp holds, removalLineOf_not_isolated source kept⟩
  · rintro ⟨holds, notIsolated⟩
    refine ⟨removalLineFor source line notIsolated, ?_, removalLineOf_removalLineFor _ _ _⟩
    rw [same, removalLineOf_removalLineFor]
    exact holds

theorem removal_linesOccurringAt_map (layer : AtomLayer source.molecule.data.layers.bounds) :
    ((removal source).molecule.data.layers.linesOccurringAt layer).map (removalLineEmbedding source) =
      (source.molecule.data.layers.linesOccurringAt layer).filter
        (fun line => ¬ IsIsolatedTopRootLine source line) := by
  unfold LayerData.linesOccurringAt
  exact removal_filter_map source (fun line => source.molecule.data.layers.LineOccursAt line layer)
    (fun line => (removal source).molecule.data.layers.LineOccursAt line layer)
    (fun line => removal_lineOccursAt_iff source line layer)

theorem removal_linesCrossingAt_map (layer : AtomLayer source.molecule.data.layers.bounds) :
    ((removal source).molecule.data.layers.linesCrossingAt layer).map (removalLineEmbedding source) =
      (source.molecule.data.layers.linesCrossingAt layer).filter
        (fun line => ¬ IsIsolatedTopRootLine source line) := by
  unfold LayerData.linesCrossingAt
  exact removal_filter_map source (fun line => source.molecule.data.layers.LineCrossesAt line layer)
    (fun line => (removal source).molecule.data.layers.LineCrossesAt line layer)
    (fun line => removal_lineCrossesAt_iff source line layer)

theorem removal_rootLines_map :
    (removal source).molecule.data.layers.rootLines.map (removalLineEmbedding source) =
      source.molecule.data.layers.rootLines.filter
        (fun line => ¬ IsIsolatedTopRootLine source line) := by
  unfold LayerData.rootLines
  exact removal_filter_map source source.molecule.data.layers.IsRootLine
    (removal source).molecule.data.layers.IsRootLine
    (fun line => removal_isRootLine_iff source line)

/-- Below the top layer no isolated top root occurs. -/
theorem filter_not_isolated_of_ne_top {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top)
    (lines : Finset source.molecule.data.incidence.Line)
    (occurs : ∀ line ∈ lines, source.molecule.data.layers.LineOccursAt line layer) :
    lines.filter (fun line => ¬ IsIsolatedTopRootLine source line) = lines := by
  apply Finset.filter_true_of_mem
  intro line member isolated
  exact notTop (isolated_eq_top_of_occurs isolated (occurs line member))

theorem card_removal_linesOccurringAt_of_ne_top {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    ((removal source).molecule.data.layers.linesOccurringAt layer).card =
      (source.molecule.data.layers.linesOccurringAt layer).card := by
  rw [← Finset.card_map (removalLineEmbedding source), removal_linesOccurringAt_map,
    filter_not_isolated_of_ne_top source notTop]
  intro line member
  exact (source.molecule.data.layers.mem_linesOccurringAt _ _).mp member

theorem card_removal_linesCrossingAt_of_ne_top {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    ((removal source).molecule.data.layers.linesCrossingAt layer).card =
      (source.molecule.data.layers.linesCrossingAt layer).card := by
  rw [← Finset.card_map (removalLineEmbedding source), removal_linesCrossingAt_map,
    filter_not_isolated_of_ne_top source notTop]
  intro line member
  exact source.molecule.data.layers.lineCrossesAt_imp_lineOccursAt
    ((source.molecule.data.layers.mem_linesCrossingAt _ _).mp member)

/-- `J(M)` is the set of isolated roots. -/
theorem isoLines_eq_filter_rootLines :
    isoLines source = source.molecule.data.layers.rootLines.filter (IsIsolatedTopRootLine source) :=
  rfl

theorem card_removal_rootLines_add :
    (removal source).molecule.data.layers.rootLines.card + (isoLines source).card =
      source.molecule.data.layers.rootLines.card := by
  rw [← Finset.card_map (removalLineEmbedding source), removal_rootLines_map,
    isoLines_eq_filter_rootLines, add_comm, Finset.card_filter_add_card_filter_not]

theorem card_removal_linesOccurringAt_top_add :
    ((removal source).molecule.data.layers.linesOccurringAt
        source.molecule.data.layers.bounds.top).card + (isoLines source).card =
      (source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top).card := by
  rw [← Finset.card_map (removalLineEmbedding source), removal_linesOccurringAt_map]
  have split := Finset.card_filter_add_card_filter_not
    (s := source.molecule.data.layers.linesOccurringAt source.molecule.data.layers.bounds.top)
    (IsIsolatedTopRootLine source)
  have iso : (source.molecule.data.layers.linesOccurringAt
      source.molecule.data.layers.bounds.top).filter (IsIsolatedTopRootLine source) = isoLines source := by
    ext line
    rw [Finset.mem_filter, isoLines_eq_filter_rootLines, Finset.mem_filter,
      LayerData.mem_rootLines]
    exact ⟨fun h => ⟨h.2.1, h.2⟩, fun h => ⟨isolated_mem_linesOccurringAt_top h.2, h.2⟩⟩
  rw [iso] at split
  omega

/-! ## Intersection and connectivity in one layer -/

theorem removal_lineIntersects_iff (line : (removal source).molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.incidence.LineIntersectsAtomSet
        ((removal source).molecule.data.layers.atomsAt layer) line ↔
      source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt layer) (removalLineOf source line) := by
  constructor
  · rintro ⟨atom, member, on⟩
    exact ⟨removalAtomOf source atom, (removal_mem_atomsAt_iff source atom layer).mp member,
      (removal_atomOnLine_iff source atom line).mp on⟩
  · rintro ⟨atom, member, on⟩
    refine ⟨removalAtomFor source atom, ?_, ?_⟩
    · rw [removal_mem_atomsAt_iff, removalAtomOf_removalAtomFor]
      exact member
    · rw [removal_atomOnLine_iff, removalAtomOf_removalAtomFor]
      exact on

theorem removal_isInducedEmptyLineAt_iff (line : (removal source).molecule.data.incidence.Line)
    (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.IsInducedEmptyLineAt layer line ↔
      source.molecule.data.IsInducedEmptyLineAt layer (removalLineOf source line) := by
  rw [MoleculeData.isInducedEmptyLineAt_iff, MoleculeData.isInducedEmptyLineAt_iff,
    removal_mem_linesOccurringAt_iff source line layer, removal_lineIntersects_iff source line layer]

/-- The atoms of one layer, as an equivalence of literal carriers. -/
def removalAtomInEquiv (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.incidence.AtomIn
        ((removal source).molecule.data.layers.atomsAt layer) ≃
      source.molecule.data.incidence.AtomIn (source.molecule.data.layers.atomsAt layer) where
  toFun atom := ⟨removalAtomOf source atom.1, (removal_mem_atomsAt_iff source atom.1 layer).mp atom.2⟩
  invFun atom := ⟨removalAtomFor source atom.1, by
    rw [removal_mem_atomsAt_iff, removalAtomOf_removalAtomFor]
    exact atom.2⟩
  left_inv atom := Subtype.ext (removalAtomFor_removalAtomOf source atom.1)
  right_inv atom := Subtype.ext (removalAtomOf_removalAtomFor source atom.1)

@[simp] theorem removalAtomInEquiv_val (layer : AtomLayer source.molecule.data.layers.bounds)
    (atom : (removal source).molecule.data.incidence.AtomIn
      ((removal source).molecule.data.layers.atomsAt layer)) :
    (removalAtomInEquiv source layer atom).1 = removalAtomOf source atom.1 := rfl

/-- Equivalence-generated relations along an equivalence of carriers. -/
theorem eqvGen_map_iff' {α β : Type*} (f : α ≃ β) {r : α → α → Prop} {s : β → β → Prop}
    (hrel : ∀ x y, r x y ↔ s (f x) (f y)) (x y : α) :
    Relation.EqvGen r x y ↔ Relation.EqvGen s (f x) (f y) := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ ((hrel a b).mp hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ firstIH secondIH => exact Relation.EqvGen.trans _ _ _ firstIH secondIH
  · intro h
    have key : ∀ u v, Relation.EqvGen s u v → Relation.EqvGen r (f.symm u) (f.symm v) := by
      intro u v huv
      induction huv with
      | rel a b hab =>
          apply Relation.EqvGen.rel
          apply (hrel _ _).mpr
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hab
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ firstIH secondIH => exact Relation.EqvGen.trans _ _ _ firstIH secondIH
    simpa only [Equiv.symm_apply_apply] using key _ _ h

theorem removal_sameBondComponentWithin_iff (layer : AtomLayer source.molecule.data.layers.bounds)
    (first second : (removal source).molecule.data.incidence.AtomIn
      ((removal source).molecule.data.layers.atomsAt layer)) :
    (removal source).molecule.data.incidence.SameBondComponentWithin
        ((removal source).molecule.data.layers.atomsAt layer) first second ↔
      source.molecule.data.incidence.SameBondComponentWithin
        (source.molecule.data.layers.atomsAt layer)
        (removalAtomInEquiv source layer first) (removalAtomInEquiv source layer second) :=
  eqvGen_map_iff' (removalAtomInEquiv source layer)
    (fun x y => removal_bondAdjacent_iff source x.1 y.1) first second

/-- Definition 3.19's connection via a layer is read back exactly. -/
theorem removal_linesConnectedVia_iff (layer : AtomLayer source.molecule.data.layers.bounds)
    (first second : (removal source).molecule.data.incidence.Line) :
    (removal source).molecule.data.incidence.LinesConnectedVia
        ((removal source).molecule.data.layers.atomsAt layer) first second ↔
      source.molecule.data.incidence.LinesConnectedVia (source.molecule.data.layers.atomsAt layer)
        (removalLineOf source first) (removalLineOf source second) := by
  constructor
  · rintro ⟨firstAtom, secondAtom, firstMember, secondMember, firstOn, secondOn, connected⟩
    exact ⟨removalAtomOf source firstAtom, removalAtomOf source secondAtom,
      (removal_mem_atomsAt_iff source firstAtom layer).mp firstMember,
      (removal_mem_atomsAt_iff source secondAtom layer).mp secondMember,
      (removal_atomOnLine_iff source firstAtom first).mp firstOn,
      (removal_atomOnLine_iff source secondAtom second).mp secondOn,
      (removal_sameBondComponentWithin_iff source layer _ _).mp connected⟩
  · rintro ⟨firstAtom, secondAtom, firstMember, secondMember, firstOn, secondOn, connected⟩
    let equiv := removalAtomInEquiv source layer
    let firstKept := equiv.symm ⟨firstAtom, firstMember⟩
    let secondKept := equiv.symm ⟨secondAtom, secondMember⟩
    have firstVal : removalAtomOf source firstKept.1 = firstAtom :=
      congrArg Subtype.val (equiv.apply_symm_apply ⟨firstAtom, firstMember⟩)
    have secondVal : removalAtomOf source secondKept.1 = secondAtom :=
      congrArg Subtype.val (equiv.apply_symm_apply ⟨secondAtom, secondMember⟩)
    refine ⟨firstKept.1, secondKept.1, firstKept.2, secondKept.2, ?_, ?_, ?_⟩
    · rw [removal_atomOnLine_iff, firstVal]
      exact firstOn
    · rw [removal_atomOnLine_iff, secondVal]
      exact secondOn
    · have mapped : source.molecule.data.incidence.SameBondComponentWithin
          (source.molecule.data.layers.atomsAt layer) (equiv firstKept) (equiv secondKept) := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact connected
      exact (removal_sameBondComponentWithin_iff source layer firstKept secondKept).mpr mapped

/-! ## Recollision numbers (Definition 3.13) -/

/-- Read a bond of `M°` back as an original bond. -/
def removalBondEdge (bond : (removal source).molecule.data.incidence.BondEdge) :
    source.molecule.data.incidence.BondEdge :=
  ⟨removalEdgeOf source bond.1, bond.2⟩

theorem removal_parentVia {edge : (removal source).molecule.data.incidence.Edge}
    {parent child : (removal source).molecule.data.incidence.Atom}
    (via : (removal source).molecule.data.incidence.ParentVia edge parent child) :
    source.molecule.data.incidence.ParentVia (removalEdgeOf source edge)
      (removalAtomOf source parent) (removalAtomOf source child) :=
  ⟨via.1, (removal_edgeAtAtomOnSide_iff source parent .bottom edge).mp via.2.1,
    (removal_edgeAtAtomOnSide_iff source child .top edge).mp via.2.2⟩

theorem removal_parentAtom (bond : (removal source).molecule.data.incidence.BondEdge) :
    source.molecule.wellFormed.bondOrientation.parentAtom (removalBondEdge source bond) =
      removalAtomOf source
        ((removal source).molecule.wellFormed.bondOrientation.parentAtom bond) :=
  (source.molecule.wellFormed.bondOrientation.eq_parentAtom_of_parentVia
    (removal_parentVia source
      ((removal source).molecule.wellFormed.bondOrientation.parentVia_endpoints bond))).symm

theorem removal_childAtom (bond : (removal source).molecule.data.incidence.BondEdge) :
    source.molecule.wellFormed.bondOrientation.childAtom (removalBondEdge source bond) =
      removalAtomOf source
        ((removal source).molecule.wellFormed.bondOrientation.childAtom bond) :=
  (source.molecule.wellFormed.bondOrientation.eq_childAtom_of_parentVia
    (removal_parentVia source
      ((removal source).molecule.wellFormed.bondOrientation.parentVia_endpoints bond))).symm

/-- A bond lies on a line outside `J(M)`: the line passes through its parent. -/
theorem bond_not_isolated (bond : source.molecule.data.incidence.BondEdge) :
    ¬ IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge bond.1) :=
  not_isolated_of_edgeAtAtomOnSide source
    (source.molecule.wellFormed.bondOrientation.parentVia_endpoints bond).2.1

/-- Bonds between atoms of one layer, as an equivalence of literal carriers. -/
def removalBondInEquiv (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.incidence.BondIn
        (removal source).molecule.wellFormed.bondOrientation
        ((removal source).molecule.data.layers.atomsAt layer) ≃
      source.molecule.data.incidence.BondIn source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt layer) where
  toFun bond := ⟨removalBondEdge source bond.1, by
    have within := ((removal source).molecule.data.incidence.mem_bondsWithin _ _ _).mp bond.2
    rw [source.molecule.data.incidence.mem_bondsWithin, removal_parentAtom, removal_childAtom]
    exact ⟨(removal_mem_atomsAt_iff source _ layer).mp within.1,
      (removal_mem_atomsAt_iff source _ layer).mp within.2⟩⟩
  invFun bond :=
    ⟨⟨removalEdgeFor source bond.1.1 (bond_not_isolated source bond.1), by
      rw [removal_edgeForm, removalEdgeOf_removalEdgeFor]
      exact bond.1.2⟩, by
      rw [(removal source).molecule.data.incidence.mem_bondsWithin]
      have within := (source.molecule.data.incidence.mem_bondsWithin _ _ _).mp bond.2
      rw [removal_mem_atomsAt_iff, removal_mem_atomsAt_iff, ← removal_parentAtom,
        ← removal_childAtom]
      simp only [removalBondEdge, removalEdgeOf_removalEdgeFor]
      exact within⟩
  left_inv bond := by
    apply Subtype.ext
    apply Subtype.ext
    apply removalEdgeOf_injective source
    simp only [removalBondEdge, removalEdgeOf_removalEdgeFor]
  right_inv bond := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [removalBondEdge, removalEdgeOf_removalEdgeFor]

/-- The induced bond multigraphs of one layer are literally isomorphic. -/
def removalInducedBondMultigraphIso (layer : AtomLayer source.molecule.data.layers.bounds) :
    FiniteUndirectedMultigraphIso
      ((removal source).molecule.data.incidence.inducedBondMultigraph
        (removal source).molecule.wellFormed.bondOrientation
        ((removal source).molecule.data.layers.atomsAt layer))
      (source.molecule.data.incidence.inducedBondMultigraph
        source.molecule.wellFormed.bondOrientation (source.molecule.data.layers.atomsAt layer)) where
  vertexEquiv := removalAtomInEquiv source layer
  edgeEquiv := removalBondInEquiv source layer
  endpoints_map bond := by
    change Sym2.mk _ _ = Sym2.map _ (Sym2.mk _ _)
    rw [Sym2.map_mk]
    congr 1
    · apply Subtype.ext
      exact removal_parentAtom source bond.1
    · apply Subtype.ext
      exact removal_childAtom source bond.1

/-- Definition 3.13: `R_k` of every layer is unchanged. -/
theorem removal_recollisionNumber_eq (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.data.incidence.recollisionNumber
        (removal source).molecule.wellFormed.bondOrientation
        ((removal source).molecule.data.layers.atomsAt layer) =
      source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
        (source.molecule.data.layers.atomsAt layer) := by
  rw [← RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber,
    ← RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact (removalInducedBondMultigraphIso source layer).circuitRank_eq

theorem removal_layerRecollisionNumber (layer : AtomLayer source.molecule.data.layers.bounds) :
    (removal source).molecule.layerRecollisionNumber layer =
      source.molecule.layerRecollisionNumber layer :=
  removal_recollisionNumber_eq source layer

theorem removal_layerCrossingNumber_of_ne_top {layer : AtomLayer source.molecule.data.layers.bounds}
    (notTop : layer ≠ source.molecule.data.layers.bounds.top) :
    (removal source).molecule.layerCrossingNumber layer =
      source.molecule.layerCrossingNumber layer :=
  card_removal_linesCrossingAt_of_ne_top source notTop

theorem removal_layerCrossingNumber_top :
    (removal source).molecule.layerCrossingNumber source.molecule.data.layers.bounds.top +
        (isoLines source).card =
      source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top := by
  unfold LabeledMolecule.layerCrossingNumber
  rw [LayerData.linesCrossingAt_top_eq_rootLines]
  exact (congrArg (· + (isoLines source).card)
    (congrArg Finset.card ((removal source).molecule.data.layers.linesCrossingAt_top_eq_rootLines))).trans
    ((card_removal_rootLines_add source).trans rfl)

/-! ## The page-178 profile (target R3) -/

theorem removal_atomCount :
    (removal source).molecule.data.incidence.atomCount =
      source.molecule.data.incidence.atomCount := by
  have bijective := removalAtomOf_bijective source
  have card := Fintype.card_of_bijective bijective
  simpa [RawIncidence.Atom] using card

theorem removal_truncationLowerRho :
    truncationLowerRho (removal source) = truncationLowerRho source := by
  unfold truncationLowerRho
  rw [removal_initialSupportParticleNumber source]
  congr 1
  apply Finset.sum_congr rfl
  intro layer member
  rw [removal_layerCrossingNumber_of_ne_top source (Finset.ne_of_mem_erase member),
    removal_layerRecollisionNumber]

theorem removal_definition71Rho :
    (removal source).definition71Rho + (isoLines source).card = source.definition71Rho := by
  have first := definition71Rho_eq_truncationLowerRho (removal source)
  have second := definition71Rho_eq_truncationLowerRho source
  change (removal source).definition71Rho = truncationLowerRho (removal source) +
    (removal source).molecule.layerCrossingNumber source.molecule.data.layers.bounds.top +
    ((removal source).molecule.layerRecollisionNumber
      source.molecule.data.layers.bounds.top).toNat at first
  rw [removal_layerRecollisionNumber, removal_truncationLowerRho] at first
  have top := removal_layerCrossingNumber_top source
  omega

theorem removal_truncationTopKappa :
    truncationTopKappa (removal source) = truncationTopKappa source := by
  unfold truncationTopKappa
  rw [← Finset.card_map (removalLineEmbedding source)]
  congr 1
  ext line
  simp only [Finset.mem_map, Finset.mem_filter, LayerData.mem_rootLines, removalLineEmbedding,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨kept, ⟨root, meets⟩, rfl⟩
    exact ⟨(removal_isRootLine_iff source kept).mp root,
      (removal_lineIntersects_iff source kept _).mp meets⟩
  · rintro ⟨root, ⟨atom, member, on⟩⟩
    have notIsolated : ¬ IsIsolatedTopRootLine source line :=
      IsIsolatedTopRootLine.not_of_atomOnLine on
    refine ⟨removalLineFor source line notIsolated, ⟨?_, ?_⟩, removalLineOf_removalLineFor _ _ _⟩
    · rw [removal_isRootLine_iff, removalLineOf_removalLineFor]
      exact root
    · rw [removal_lineIntersects_iff, removalLineOf_removalLineFor]
      exact ⟨atom, member, on⟩

/-- Target R3. -/
theorem removalProfile : RemovalProfile := fun source =>
  ⟨removal_atomCount source, removal_truncationLowerRho source,
    removal_truncationTopKappa source, removal_definition71Rho source⟩

/-! ## Roots (target R2) -/

theorem removal_rootCard :
    Boltzmann.HardSphere.Proposition97Blueprint.rootCard (removal source) + (isoLines source).card =
      Boltzmann.HardSphere.Proposition97Blueprint.rootCard source := by
  unfold Boltzmann.HardSphere.Proposition97Blueprint.rootCard
  rw [LayerData.linesCrossingAt_top_eq_rootLines, LayerData.linesCrossingAt_top_eq_rootLines]
  exact card_removal_rootLines_add source

theorem removal_rootLabelSet :
    (removal source).molecule.labels.rootLabelSet (removal source).molecule.data.layers =
      source.molecule.labels.rootLabelSet source.molecule.data.layers \
        (isoLines source).image source.molecule.labels := by
  unfold LineLabeling.rootLabelSet
  have mapped : (removal source).molecule.data.layers.rootLines.image
      (removal source).molecule.labels =
      ((removal source).molecule.data.layers.rootLines.map (removalLineEmbedding source)).image
        source.molecule.labels := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  rw [mapped, removal_rootLines_map, isoLines_eq_filter_rootLines, Finset.filter_not,
    Finset.image_sdiff _ _ source.molecule.labels.injective]

/-- `J(M°) = ∅`: a line of `M°` is isolated in `M°` exactly when its original
line is isolated in `M`, and no retained line is. -/
theorem removal_isolated_iff (line : (removal source).molecule.data.incidence.Line) :
    IsIsolatedTopRootLine (removal source) line ↔
      IsIsolatedTopRootLine source (removalLineOf source line) := by
  unfold IsIsolatedTopRootLine
  rw [removal_isRootLine_iff, removal_isInducedEmptyLineAt_iff,
    removal_lineHasInitialSupport_iff]
  rfl

theorem removal_isoLines_eq_empty : isoLines (removal source) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro line member
  have isolated := (Finset.mem_filter.mp member).2
  exact removalLineOf_not_isolated source line ((removal_isolated_iff source line).mp isolated)

/-- Target R2. -/
theorem removalRoots : RemovalRoots := fun source =>
  ⟨removal_rootCard source, removal_rootLabelSet source, removal_isoLines_eq_empty source⟩

/-! ## The bound `s° ≤ κ + ρ'` (target R4) -/

/-- Page 178: every root of `M` outside `J(M)` meets `M_ℓ`, crosses a layer
below the top, or has initial support. -/
theorem card_nonIsolatedRoots_le :
    (source.molecule.data.layers.rootLines.filter
        (fun line => ¬ IsIsolatedTopRootLine source line)).card ≤
      truncationTopKappa source + truncationLowerRho source := by
  set top := source.molecule.data.layers.bounds.top
  let meeting := source.molecule.data.layers.rootLines.filter fun line =>
    source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt top) line
  let lower := (Finset.univ.erase top).biUnion fun layer =>
    source.molecule.data.layers.linesCrossingAt layer
  let supported := source.molecule.data.incidence.lineFinset.filter fun line =>
    source.gain.LineHasInitialSupport source.molecule.wellFormed line
  have cover : (source.molecule.data.layers.rootLines.filter
      (fun line => ¬ IsIsolatedTopRootLine source line)) ⊆ meeting ∪ (lower ∪ supported) := by
    intro line member
    obtain ⟨rootMember, notIsolated⟩ := Finset.mem_filter.mp member
    have root := (source.molecule.data.layers.mem_rootLines line).mp rootMember
    by_cases meets : source.molecule.data.incidence.LineIntersectsAtomSet
        (source.molecule.data.layers.atomsAt top) line
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨rootMember, meets⟩)
    · apply Finset.mem_union_right
      have occurs : line ∈ source.molecule.data.layers.linesOccurringAt top := by
        apply source.molecule.data.layers.linesCrossingAt_subset_linesOccurringAt
        rw [LayerData.linesCrossingAt_top_eq_rootLines]
        exact rootMember
      by_cases supportedLine : source.gain.LineHasInitialSupport source.molecule.wellFormed line
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨RawIncidence.mem_lineFinset _ _, supportedLine⟩)
      · apply Finset.mem_union_left
        have early : (source.molecule.data.layers.startLayer line).1 ≠
            source.molecule.data.layers.bounds.ellHi := fun born =>
          notIsolated ⟨root, ⟨occurs, meets⟩, born, supportedLine⟩
        have notTop : source.molecule.data.layers.startLayer line ≠ top := fun same =>
          early (congrArg Subtype.val same)
        refine Finset.mem_biUnion.mpr ⟨source.molecule.data.layers.startLayer line,
          Finset.mem_erase.mpr ⟨notTop, Finset.mem_univ _⟩, ?_⟩
        refine (source.molecule.data.layers.mem_linesCrossingAt _ line).mpr ⟨le_rfl, ?_⟩
        have rootFinish : source.molecule.data.layers.finishLayer line = .rootSentinel := root
        rw [rootFinish]
        trivial
  have lowerCard : lower.card ≤ ∑ layer ∈ Finset.univ.erase top,
      source.molecule.layerCrossingNumber layer := Finset.card_biUnion_le
  have lowerBudget : (∑ layer ∈ Finset.univ.erase top, source.molecule.layerCrossingNumber layer) ≤
      ∑ layer ∈ Finset.univ.erase top, (source.molecule.layerCrossingNumber layer +
        (source.molecule.layerRecollisionNumber layer).toNat) :=
    Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  have supportedCard : supported.card = source.initialSupportParticleNumber := rfl
  calc
    _ ≤ (meeting ∪ (lower ∪ supported)).card := Finset.card_le_card cover
    _ ≤ meeting.card + (lower.card + supported.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ truncationTopKappa source + truncationLowerRho source := by
      have meetingCard : meeting.card = truncationTopKappa source := by
        unfold truncationTopKappa
        convert rfl
      rw [meetingCard]
      apply Nat.add_le_add_left
      calc
        lower.card + supported.card ≤
            (∑ layer ∈ Finset.univ.erase top, (source.molecule.layerCrossingNumber layer +
              (source.molecule.layerRecollisionNumber layer).toNat)) +
              source.initialSupportParticleNumber :=
          Nat.add_le_add (lowerCard.trans lowerBudget) supportedCard.le
        _ = truncationLowerRho source := Nat.add_comm _ _

theorem removal_rootCard_le :
    Boltzmann.HardSphere.Proposition97Blueprint.rootCard (removal source) ≤
      truncationTopKappa source + truncationLowerRho source := by
  unfold Boltzmann.HardSphere.Proposition97Blueprint.rootCard
  rw [LayerData.linesCrossingAt_top_eq_rootLines, ← Finset.card_map (removalLineEmbedding source),
    removal_rootLines_map]
  exact card_nonIsolatedRoots_le source

/-- Target R4. -/
theorem removalRootBound : RemovalRootBound := removal_rootCard_le

end

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
