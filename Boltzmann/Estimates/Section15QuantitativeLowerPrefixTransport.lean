module

public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixConstruction

/-!
# Section 15, Case 1: incidence, layers, links and gains of `M<ℓ`

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.18 and 3.19 (printed
pages 25 and 31) and the proof of Proposition 6.3, Case 1 (printed page 178).

`M<ℓ` (`lowerData`) is read back along the restriction maps
`lowerAtomOf`, `lowerLineOf`, ... For a layer `k` of `M<ℓ` and the original
layer `k₀` with the same number (`k.1 = k₀.1 < ℓ`), the following are
proved:
* atom incidence, edge incidence and parent bonds coincide;
* membership in `Mk` and occurrence and crossing in layer `k` coincide;
* so do intersection with `Mk`, bond connectivity inside `Mk`, and Definition
  3.19's "connected via `Mk`";
* every original atom of `Mk₀` and every original line occurring there is
  retained;
* the initial-link line pairs coincide with the original ones under
  `lowerLineOf`, and so do initial-link and gain incidence.

Nonclaims: no Definition 3.20 clause and no exact cluster quantity is stated
here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

/-- Equivalence-generated relations along an equivalence of carriers. -/
theorem eqvGen_map_iff {α β : Type*} (f : α ≃ β) {r : α → α → Prop} {s : β → β → Prop}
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

variable {data : MoleculeData} {wf : data.WellFormed}

/-- A line occurring in a layer below the top is a lower line. -/
theorem isLowerLine_of_lineOccursAt {line : data.incidence.Line}
    {layer : AtomLayer data.layers.bounds} (lt : layer.1 < data.layers.bounds.ellHi)
    (occurs : data.layers.LineOccursAt line layer) : IsLowerLine data line :=
  lt_of_le_of_lt occurs.1 lt

/-! ## Incidence -/

/-- Atom incidence on a line is read back exactly. -/
theorem lower_atomOnLine_iff (separated : TopSeparated data) (atom : (lowerIncidence wf).Atom)
    (line : (lowerIncidence wf).Line) :
    (lowerIncidence wf).AtomOnLine atom line ↔
      data.incidence.AtomOnLine (lowerAtomOf wf atom) (lowerLineOf wf line) := by
  constructor
  · rintro ⟨port, atAtom, onLine⟩
    refine ⟨lowerPortOf wf port, ?_, ?_⟩
    · rw [← lowerAtomOf_portAtom, atAtom]
    · rw [← lowerEdgeOf_portEdge, ← lowerLineOf_lineOfEdge, onLine]
  · rintro ⟨port, atAtom, onLine⟩
    have lower : IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port)) := by
      rw [onLine]
      exact lowerLineOf_lower separated line
    refine ⟨lowerPortFor wf separated port lower, ?_, ?_⟩
    · apply lowerAtomOf_injective wf
      rw [lowerAtomOf_portAtom, lowerPortOf_lowerPortFor, atAtom]
    · apply lowerLineOf_injective wf
      rw [lowerLineOf_lineOfEdge, lowerEdgeOf_portEdge, lowerPortOf_lowerPortFor, onLine]

/-- Edge incidence at an atom side is read back exactly. -/
theorem lower_edgeAtAtomOnSide_iff (separated : TopSeparated data) (atom : (lowerIncidence wf).Atom)
    (side : Side) (edge : (lowerIncidence wf).Edge) :
    (lowerIncidence wf).EdgeAtAtomOnSide atom side edge ↔
      data.incidence.EdgeAtAtomOnSide (lowerAtomOf wf atom) side (lowerEdgeOf wf edge) := by
  rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    refine ⟨lowerPortOf wf port, ?_, atSide, ?_⟩
    · rw [← lowerAtomOf_portAtom, atAtom]
    · rw [← lowerEdgeOf_portEdge, atEdge]
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    have lower : IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port)) := by
      rw [atEdge]
      exact lowerEdgeOf_lower separated edge
    refine ⟨lowerPortFor wf separated port lower, ?_, ?_, ?_⟩
    · apply lowerAtomOf_injective wf
      rw [lowerAtomOf_portAtom, lowerPortOf_lowerPortFor, atAtom]
    · rw [lowerIncidence_portSide, lowerPortOf_lowerPortFor, atSide]
    · apply lowerEdgeOf_injective wf
      rw [lowerEdgeOf_portEdge, lowerPortOf_lowerPortFor, atEdge]

/-- An original edge at a retained atom is retained. -/
theorem lower_edge_of_edgeAtAtomOnSide (separated : TopSeparated data)
    (atom : (lowerIncidence wf).Atom) {side : Side} {edge : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide (lowerAtomOf wf atom) side edge) :
    IsLowerLine data (data.incidence.lineOfEdge edge) := by
  obtain ⟨port, atAtom, _, atEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
  have on : data.incidence.AtomOnLine (lowerAtomOf wf atom) (data.incidence.lineOfEdge edge) :=
    ⟨port, atAtom, by rw [atEdge]⟩
  exact (isLowerLine_iff_of_atomOnLine wf separated on).mpr (lowerAtomOf_lt separated atom)

/-- Parent bonds are read back exactly. -/
theorem lower_parent_iff (separated : TopSeparated data) (parent child : (lowerIncidence wf).Atom) :
    (lowerIncidence wf).Parent parent child ↔
      data.incidence.Parent (lowerAtomOf wf parent) (lowerAtomOf wf child) := by
  constructor
  · rintro ⟨edge, form, atParent, atChild⟩
    exact ⟨lowerEdgeOf wf edge, form,
      (lower_edgeAtAtomOnSide_iff separated parent .bottom edge).mp atParent,
      (lower_edgeAtAtomOnSide_iff separated child .top edge).mp atChild⟩
  · rintro ⟨edge, form, atParent, atChild⟩
    have lower := lower_edge_of_edgeAtAtomOnSide separated parent atParent
    refine ⟨lowerEdgeFor wf separated edge lower, ?_, ?_, ?_⟩
    · rw [lowerIncidence_edgeForm, lowerEdgeOf_lowerEdgeFor]
      exact form
    · apply (lower_edgeAtAtomOnSide_iff separated parent .bottom _).mpr
      rw [lowerEdgeOf_lowerEdgeFor]
      exact atParent
    · apply (lower_edgeAtAtomOnSide_iff separated child .top _).mpr
      rw [lowerEdgeOf_lowerEdgeFor]
      exact atChild

theorem lower_bondAdjacent_iff (separated : TopSeparated data) (first second : (lowerIncidence wf).Atom) :
    (lowerIncidence wf).BondAdjacent first second ↔
      data.incidence.BondAdjacent (lowerAtomOf wf first) (lowerAtomOf wf second) := by
  unfold RawIncidence.BondAdjacent
  rw [lower_parent_iff separated, lower_parent_iff separated]

/-! ## Layers -/

variable (input : LowerInput data)

/-- Every layer of `M<ℓ` lies below the top layer of `M`. -/
theorem lowerLayer_lt (layer : AtomLayer (lowerData wf input).layers.bounds) :
    layer.1 < data.layers.bounds.ellHi := by
  have upper := AtomLayer.le_upper layer
  have below := input.below
  change layer.1 ≤ data.layers.bounds.ellHi - 1 at upper
  omega

/-- The original layer with the same number. -/
def originalLayer (layer : AtomLayer (lowerData wf input).layers.bounds) :
    AtomLayer data.layers.bounds :=
  ⟨layer.1, Finset.mem_Icc.mpr ⟨(AtomLayer.lower_le layer :), le_of_lt (lowerLayer_lt input layer)⟩⟩

@[simp] theorem originalLayer_val (layer : AtomLayer (lowerData wf input).layers.bounds) :
    (originalLayer input layer).1 = layer.1 := rfl

/-- The layer of `M<ℓ` with the number of an original layer below the top. -/
def prefixLayer (layer : AtomLayer data.layers.bounds) (lt : layer.1 < data.layers.bounds.ellHi) :
    AtomLayer (lowerData wf input).layers.bounds :=
  ⟨layer.1, Finset.mem_Icc.mpr ⟨(AtomLayer.lower_le layer :), by
    change layer.1 ≤ data.layers.bounds.ellHi - 1
    omega⟩⟩

@[simp] theorem prefixLayer_val (layer : AtomLayer data.layers.bounds)
    (lt : layer.1 < data.layers.bounds.ellHi) :
    (prefixLayer (wf := wf) input layer lt).1 = layer.1 := rfl

variable {input}

theorem lower_mem_atomsAt_iff (atom : (lowerIncidence wf).Atom)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    atom ∈ (lowerData wf input).layers.atomsAt layer ↔
      lowerAtomOf wf atom ∈ data.layers.atomsAt original := by
  rw [LayerData.mem_atomsAt, LayerData.mem_atomsAt]
  constructor
  · intro equal
    apply Subtype.ext
    exact ((lowerData_atomLayer_val wf input atom).symm.trans
      (congrArg (fun value : AtomLayer (lowerData wf input).layers.bounds => value.1) equal)).trans same
  · intro equal
    apply Subtype.ext
    exact (lowerData_atomLayer_val wf input atom).trans
      ((congrArg (fun value : AtomLayer data.layers.bounds => value.1) equal).trans same.symm)

theorem lower_lineOccursAt_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    (lowerData wf input).layers.LineOccursAt line layer ↔
      data.layers.LineOccursAt (lowerLineOf wf line) original := by
  unfold LayerData.LineOccursAt
  rw [lowerData_startLayer_val, lowerData_finish_contains_iff wf input line layer original same, same]

theorem lower_lineCrossesAt_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    (lowerData wf input).layers.LineCrossesAt line layer ↔
      data.layers.LineCrossesAt (lowerLineOf wf line) original := by
  unfold LayerData.LineCrossesAt
  rw [lowerData_startLayer_val, lowerData_finish_strictlyAfter_iff wf input line layer original same,
    same]

theorem lower_mem_linesOccurringAt_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    line ∈ (lowerData wf input).layers.linesOccurringAt layer ↔
      lowerLineOf wf line ∈ data.layers.linesOccurringAt original := by
  rw [LayerData.mem_linesOccurringAt, LayerData.mem_linesOccurringAt]
  exact lower_lineOccursAt_iff line layer original same

theorem lower_mem_linesCrossingAt_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    line ∈ (lowerData wf input).layers.linesCrossingAt layer ↔
      lowerLineOf wf line ∈ data.layers.linesCrossingAt original := by
  rw [LayerData.mem_linesCrossingAt, LayerData.mem_linesCrossingAt]
  exact lower_lineCrossesAt_iff line layer original same

/-- Every original atom of a layer below the top is a retained atom. -/
theorem lower_atom_surjective (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    {atom : data.incidence.Atom} (member : atom ∈ data.layers.atomsAt original) :
    ∃ restricted ∈ (lowerData wf input).layers.atomsAt layer, lowerAtomOf wf restricted = atom := by
  have lt : (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi := by
    rw [(data.layers.mem_atomsAt _ _).mp member, ← same]
    exact lowerLayer_lt input layer
  refine ⟨lowerAtomFor wf input.separated atom lt, ?_, lowerAtomOf_lowerAtomFor _ _ _ _⟩
  rw [lower_mem_atomsAt_iff _ layer original same, lowerAtomOf_lowerAtomFor]
  exact member

/-- Every original line occurring in a layer below the top is a retained line. -/
theorem lower_line_surjective (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    {line : data.incidence.Line} (occurs : data.layers.LineOccursAt line original) :
    ∃ restricted, lowerLineOf wf restricted = line := by
  have lt : original.1 < data.layers.bounds.ellHi := by
    rw [← same]
    exact lowerLayer_lt input layer
  exact lowerLineOf_surjective wf input.separated line (isLowerLine_of_lineOccursAt lt occurs)

/-! ## Intersection and connectivity in one layer -/

theorem lower_lineIntersects_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    (lowerIncidence wf).LineIntersectsAtomSet ((lowerData wf input).layers.atomsAt layer) line ↔
      data.incidence.LineIntersectsAtomSet (data.layers.atomsAt original) (lowerLineOf wf line) := by
  constructor
  · rintro ⟨atom, member, on⟩
    exact ⟨lowerAtomOf wf atom, (lower_mem_atomsAt_iff atom layer original same).mp member,
      (lower_atomOnLine_iff input.separated atom line).mp on⟩
  · rintro ⟨atom, member, on⟩
    obtain ⟨restricted, restrictedMember, rfl⟩ := lower_atom_surjective layer original same member
    exact ⟨restricted, restrictedMember, (lower_atomOnLine_iff input.separated restricted line).mpr on⟩

theorem lower_isInducedEmptyLineAt_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    (lowerData wf input).IsInducedEmptyLineAt layer line ↔
      data.IsInducedEmptyLineAt original (lowerLineOf wf line) := by
  rw [MoleculeData.isInducedEmptyLineAt_iff, MoleculeData.isInducedEmptyLineAt_iff,
    lower_mem_linesOccurringAt_iff line layer original same,
    lower_lineIntersects_iff line layer original same]

/-- The retained atoms of one layer, as an equivalence of literal carriers. -/
def lowerAtomInEquiv (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1) :
    (lowerIncidence wf).AtomIn ((lowerData wf input).layers.atomsAt layer) ≃
      data.incidence.AtomIn (data.layers.atomsAt original) where
  toFun atom := ⟨lowerAtomOf wf atom.1, (lower_mem_atomsAt_iff atom.1 layer original same).mp atom.2⟩
  invFun atom := ⟨(lower_atom_surjective layer original same atom.2).choose,
    (lower_atom_surjective layer original same atom.2).choose_spec.1⟩
  left_inv atom := by
    apply Subtype.ext
    apply lowerAtomOf_injective wf
    exact (lower_atom_surjective layer original same
      ((lower_mem_atomsAt_iff atom.1 layer original same).mp atom.2)).choose_spec.2
  right_inv atom := Subtype.ext (lower_atom_surjective layer original same atom.2).choose_spec.2

@[simp] theorem lowerAtomInEquiv_val (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (atom : (lowerIncidence wf).AtomIn ((lowerData wf input).layers.atomsAt layer)) :
    (lowerAtomInEquiv layer original same atom).1 = lowerAtomOf wf atom.1 := rfl

theorem lower_sameBondComponentWithin_iff (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (first second : (lowerIncidence wf).AtomIn ((lowerData wf input).layers.atomsAt layer)) :
    (lowerIncidence wf).SameBondComponentWithin ((lowerData wf input).layers.atomsAt layer)
        first second ↔
      data.incidence.SameBondComponentWithin (data.layers.atomsAt original)
        (lowerAtomInEquiv layer original same first) (lowerAtomInEquiv layer original same second) :=
  eqvGen_map_iff (lowerAtomInEquiv layer original same)
    (fun x y => lower_bondAdjacent_iff input.separated x.1 y.1) first second

/-- Definition 3.19's connection via a layer is read back exactly. -/
theorem lower_linesConnectedVia_iff (layer : AtomLayer (lowerData wf input).layers.bounds)
    (original : AtomLayer data.layers.bounds) (same : layer.1 = original.1)
    (first second : (lowerIncidence wf).Line) :
    (lowerIncidence wf).LinesConnectedVia ((lowerData wf input).layers.atomsAt layer) first second ↔
      data.incidence.LinesConnectedVia (data.layers.atomsAt original)
        (lowerLineOf wf first) (lowerLineOf wf second) := by
  constructor
  · rintro ⟨firstAtom, secondAtom, firstMember, secondMember, firstOn, secondOn, connected⟩
    exact ⟨lowerAtomOf wf firstAtom, lowerAtomOf wf secondAtom,
      (lower_mem_atomsAt_iff firstAtom layer original same).mp firstMember,
      (lower_mem_atomsAt_iff secondAtom layer original same).mp secondMember,
      (lower_atomOnLine_iff input.separated firstAtom first).mp firstOn,
      (lower_atomOnLine_iff input.separated secondAtom second).mp secondOn,
      (lower_sameBondComponentWithin_iff layer original same _ _).mp connected⟩
  · rintro ⟨firstAtom, secondAtom, firstMember, secondMember, firstOn, secondOn, connected⟩
    let equiv := lowerAtomInEquiv layer original same
    let firstRestricted := equiv.symm ⟨firstAtom, firstMember⟩
    let secondRestricted := equiv.symm ⟨secondAtom, secondMember⟩
    have firstVal : lowerAtomOf wf firstRestricted.1 = firstAtom :=
      congrArg Subtype.val (equiv.apply_symm_apply ⟨firstAtom, firstMember⟩)
    have secondVal : lowerAtomOf wf secondRestricted.1 = secondAtom :=
      congrArg Subtype.val (equiv.apply_symm_apply ⟨secondAtom, secondMember⟩)
    refine ⟨firstRestricted.1, secondRestricted.1, firstRestricted.2, secondRestricted.2, ?_, ?_, ?_⟩
    · rw [lower_atomOnLine_iff input.separated, firstVal]
      exact firstOn
    · rw [lower_atomOnLine_iff input.separated, secondVal]
      exact secondOn
    · have mapped : data.incidence.SameBondComponentWithin (data.layers.atomsAt original)
          (equiv firstRestricted) (equiv secondRestricted) := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact connected
      exact (lower_sameBondComponentWithin_iff layer original same firstRestricted
        secondRestricted).mpr mapped

/-! ## Initial links and gains -/

variable (wf) in
/-- The initial-link line pairs of `M<ℓ` are the original ones. -/
theorem lower_linkLines (link : (lowerIncidence wf).Link) :
    Sym2.map (lowerLineOf wf)
        ((lowerData wf input).links.linkLines (lowerData_wellFormed wf input).lineEndWellFormed link) =
      data.links.linkLines wf.lineEndWellFormed (lowerLinkOf wf link) := by
  let retained := (componentRestrictionLinkNaming data (lowerComponents wf)).symm link
  have ends : (lowerData wf input).links.linkEnds link =
      Sym2.map (bottomEndNaming wf (lowerComponents wf)) retained.linkEnds := rfl
  have original : data.links.linkEnds (lowerLinkOf wf link) = Sym2.map
      (fun endEdge : ComponentRestrictionBottomEnd data (lowerComponents wf) => endEdge.1)
      retained.linkEnds :=
    (ComponentRestrictionLink.linkEnds_map_val retained).symm
  have read (endEdge : ComponentRestrictionBottomEnd data (lowerComponents wf)) :
      lowerLineOf wf ((lowerIncidence wf).lineOfEdge
        (bottomEndNaming wf (lowerComponents wf) endEdge).1) =
        data.incidence.lineOfEdge endEdge.1.1 := by
    rw [lowerLineOf_lineOfEdge, bottomEndNaming_edge]
    unfold lowerEdgeOf
    rw [Equiv.symm_apply_apply]
  unfold InitialLinkData.linkLines
  rw [ends, original]
  generalize retained.linkEnds = pair
  refine Sym2.inductionOn pair ?_
  intro first second
  show Sym2.mk
      (lowerLineOf wf ((lowerIncidence wf).lineOfEdge
        (bottomEndNaming wf (lowerComponents wf) first).1))
      (lowerLineOf wf ((lowerIncidence wf).lineOfEdge
        (bottomEndNaming wf (lowerComponents wf) second).1)) =
    Sym2.mk (data.incidence.lineOfEdge first.1.1) (data.incidence.lineOfEdge second.1.1)
  rw [read first, read second]

variable (wf) in
theorem lower_lineHasInitialLink_iff (line : (lowerIncidence wf).Line) :
    (lowerData wf input).LineHasInitialLink (lowerData_wellFormed wf input) line ↔
      data.LineHasInitialLink wf (lowerLineOf wf line) := by
  constructor
  · rintro ⟨link, incident⟩
    refine ⟨lowerLinkOf wf link, ?_⟩
    change lowerLineOf wf line ∈ data.links.linkLines wf.lineEndWellFormed (lowerLinkOf wf link)
    rw [← lower_linkLines (input := input) wf link]
    exact Sym2.mem_map.mpr ⟨line, incident, rfl⟩
  · rintro ⟨link, incident⟩
    obtain ⟨restricted, rfl⟩ := (lowerLinkOf_bijective wf input.separated input.below).2 link
    refine ⟨restricted, ?_⟩
    change lowerLineOf wf line ∈ data.links.linkLines wf.lineEndWellFormed _ at incident
    rw [← lower_linkLines (input := input) wf restricted] at incident
    obtain ⟨other, member, same⟩ := Sym2.mem_map.mp incident
    rw [lowerLineOf_injective wf same] at member
    exact member

end

/-! ## Gains -/

noncomputable section

variable (M : InitialGainMolecule) (input : LowerInput M.molecule.data)

theorem lower_lineHasGain_iff (line : (lowerIncidence M.molecule.wellFormed).Line) :
    (lowerGain M input).LineHasGain (lowerData_wellFormed M.molecule.wellFormed input) line ↔
      M.gain.LineHasGain M.molecule.wellFormed (lowerLineOf M.molecule.wellFormed line) := by
  let realization := canonicalComponentRestrictionRealization M.molecule.wellFormed
    (lowerComponents M.molecule.wellFormed)
  let retained := realization.lineEquiv.symm line
  have named : realization.lineEquiv retained = line := realization.lineEquiv.apply_symm_apply line
  have bottom := realization.bottomEndOf_map retained
  rw [named] at bottom
  unfold InitialGainSet.LineHasGain
  change realization.targetWellFormed.lineEndWellFormed.bottomEndOf line ∈
      (realization.restrictInitialGain M.gain).ends ↔ _
  rw [bottom, ComponentRestrictionRealization.mem_restrictInitialGain]
  rfl

theorem lower_lineHasInitialSupport_iff (line : (lowerIncidence M.molecule.wellFormed).Line) :
    (lowerGain M input).LineHasInitialSupport (lowerData_wellFormed M.molecule.wellFormed input) line ↔
      M.gain.LineHasInitialSupport M.molecule.wellFormed (lowerLineOf M.molecule.wellFormed line) := by
  unfold InitialGainSet.LineHasInitialSupport
  rw [lower_lineHasInitialLink_iff M.molecule.wellFormed, lower_lineHasGain_iff M input]

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
