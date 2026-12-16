module

public import Boltzmann.Estimates.Section15QuantitativeLowerPrefixComponents
public import Boltzmann.Molecule.ComponentRestrictionInitialGain
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions

/-!
# Section 15, Case 1: the molecule `M<ℓ`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, Case 1, printed page 178 ("`Mℓ` and `M<ℓ` are two
disconnected components of `M`, which we can cut separately"), with the
layered molecules of Definitions 3.1 and 3.18 (printed pages 25 and 31).

`M<ℓ` is built from existing parts only. The existing canonical
complete-component restriction to `lowerComponents` supplies the incidence,
the internal initial links, the inherited physical labels
(`componentRestrictionLabeling`) and the inherited initial gains
(`restrictInitialGain`). Its layer bounds are then shrunk from `[ellLo, ℓ]` to
`[ellLo, ℓ − 1]`. Every layer value is kept, and the root sentinel stays the
root sentinel. This is legitimate because the restricted atoms and lines live
below `ℓ` and a restricted line with a physical finish ends below `ℓ`. The
lines crossing into `ℓ` are exactly the restricted root lines, i.e.
`r(M<ℓ) = r(Mℓ−1)`. Well-formedness is inherited field by field from
`canonicalRestrictionWellFormed`, and fullness from the original edge forms.

The carrier maps `lowerAtomOf`, `lowerLineOf`, ... read a restricted carrier
back as its original identity. `lowerAtomFor`, ... name an original atom
below `ℓ`, a lower line, ... in `M<ℓ`.

Nonclaims: no clause of Definition 3.20 is transported here, and nothing about
Proposition 9.7 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

/-- The Case 1 hypotheses of page 178 used to build `M<ℓ`: a layer below the
top, the case assumption, and the top clause of Definition 3.20(4) that every
empty end of `Mℓ` is a root particle line. -/
structure LowerInput (data : MoleculeData) : Prop where
  below : data.layers.bounds.ellLo < data.layers.bounds.ellHi
  separated : TopSeparated data
  topRoots : ∀ line, data.IsInducedEmptyLineAt data.layers.bounds.top line →
    data.layers.IsRootLine line

/-! ## Shrinking a finish value -/

/-- Keep a finish value while shrinking the bounds: a physical finish keeps its
layer number, and the root sentinel stays the root sentinel. -/
def shrinkFinish {bounds target : LayerBounds} (lo : target.ellLo = bounds.ellLo) :
    (finish : FinishLayer bounds) →
      (∀ last : AtomLayer bounds, finish = .physical last → last.1 ≤ target.ellHi) →
      FinishLayer target
  | .physical last, fits => .physical ⟨last.1, Finset.mem_Icc.mpr
      ⟨by rw [lo]; exact AtomLayer.lower_le last, fits last rfl⟩⟩
  | .rootSentinel, _ => .rootSentinel

theorem shrinkFinish_contains_iff {bounds target : LayerBounds}
    (lo : target.ellLo = bounds.ellLo) (finish : FinishLayer bounds)
    (fits : ∀ last : AtomLayer bounds, finish = .physical last → last.1 ≤ target.ellHi)
    (layer : AtomLayer target) (original : AtomLayer bounds) (same : layer.1 = original.1) :
    (shrinkFinish lo finish fits).Contains layer ↔ finish.Contains original := by
  cases finish with
  | physical last =>
      change layer.1 ≤ last.1 ↔ original.1 ≤ last.1
      rw [same]
  | rootSentinel => exact Iff.rfl

theorem shrinkFinish_strictlyAfter_iff {bounds target : LayerBounds}
    (lo : target.ellLo = bounds.ellLo) (finish : FinishLayer bounds)
    (fits : ∀ last : AtomLayer bounds, finish = .physical last → last.1 ≤ target.ellHi)
    (layer : AtomLayer target) (original : AtomLayer bounds) (same : layer.1 = original.1) :
    (shrinkFinish lo finish fits).StrictlyAfter layer ↔ finish.StrictlyAfter original := by
  cases finish with
  | physical last =>
      change layer.1 < last.1 ↔ original.1 < last.1
      rw [same]
  | rootSentinel => exact Iff.rfl

theorem shrinkFinish_eq_rootSentinel_iff {bounds target : LayerBounds}
    (lo : target.ellLo = bounds.ellLo) (finish : FinishLayer bounds)
    (fits : ∀ last : AtomLayer bounds, finish = .physical last → last.1 ≤ target.ellHi) :
    shrinkFinish lo finish fits = .rootSentinel ↔ finish = .rootSentinel := by
  cases finish with
  | physical last =>
      change FinishLayer.physical _ = FinishLayer.rootSentinel ↔
        FinishLayer.physical last = FinishLayer.rootSentinel
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | rootSentinel => exact iff_of_true rfl rfl

/-! ## Carrier maps of the restriction -/

variable {data : MoleculeData} (wf : data.WellFormed)

/-- The restricted incidence: the canonical restriction to `lowerComponents`. -/
abbrev lowerIncidence : RawIncidence :=
  (componentRestrictionData data wf (lowerComponents wf)).incidence

/-- The original identity of a restricted atom. -/
def lowerAtomOf (atom : (lowerIncidence wf).Atom) : data.incidence.Atom :=
  ((componentRestrictionAtomNaming data (lowerComponents wf)).symm atom).1

/-- The original identity of a restricted line. -/
def lowerLineOf (line : (lowerIncidence wf).Line) : data.incidence.Line :=
  ((componentRestrictionLineNaming data wf (lowerComponents wf)).symm line).1

/-- The original identity of a restricted edge. -/
def lowerEdgeOf (edge : (lowerIncidence wf).Edge) : data.incidence.Edge :=
  ((componentRestrictionEdgeNaming data (lowerComponents wf)).symm edge).1

/-- The original identity of a restricted port. -/
def lowerPortOf (port : (lowerIncidence wf).Port) : data.incidence.Port :=
  ((componentRestrictionPortNaming data (lowerComponents wf)).symm port).1

/-- The original identity of a restricted initial link. -/
def lowerLinkOf (link : (lowerIncidence wf).Link) : data.incidence.Link :=
  ((componentRestrictionLinkNaming data (lowerComponents wf)).symm link).1

theorem lowerAtomOf_injective : Function.Injective (lowerAtomOf wf) := fun _ _ same =>
  (componentRestrictionAtomNaming data (lowerComponents wf)).symm.injective (Subtype.ext same)

theorem lowerLineOf_injective : Function.Injective (lowerLineOf wf) := fun _ _ same =>
  (componentRestrictionLineNaming data wf (lowerComponents wf)).symm.injective (Subtype.ext same)

theorem lowerEdgeOf_injective : Function.Injective (lowerEdgeOf wf) := fun _ _ same =>
  (componentRestrictionEdgeNaming data (lowerComponents wf)).symm.injective (Subtype.ext same)

theorem lowerPortOf_injective : Function.Injective (lowerPortOf wf) := fun _ _ same =>
  (componentRestrictionPortNaming data (lowerComponents wf)).symm.injective (Subtype.ext same)

theorem lowerLinkOf_injective : Function.Injective (lowerLinkOf wf) := fun _ _ same =>
  (componentRestrictionLinkNaming data (lowerComponents wf)).symm.injective (Subtype.ext same)

@[simp] theorem lowerIncidence_atomKind (atom : (lowerIncidence wf).Atom) :
    (lowerIncidence wf).atomKind atom = data.incidence.atomKind (lowerAtomOf wf atom) := rfl

@[simp] theorem lowerIncidence_edgeForm (edge : (lowerIncidence wf).Edge) :
    (lowerIncidence wf).edgeForm edge = data.incidence.edgeForm (lowerEdgeOf wf edge) := rfl

@[simp] theorem lowerIncidence_portSide (port : (lowerIncidence wf).Port) :
    (lowerIncidence wf).portSide port = data.incidence.portSide (lowerPortOf wf port) := rfl

@[simp] theorem lowerEdgeOf_portEdge (port : (lowerIncidence wf).Port) :
    lowerEdgeOf wf ((lowerIncidence wf).portEdge port) =
      data.incidence.portEdge (lowerPortOf wf port) := by
  change ((componentRestrictionEdgeNaming data (lowerComponents wf)).symm
    (componentRestrictionEdgeNaming data (lowerComponents wf)
      ((componentRestrictionPortNaming data (lowerComponents wf)).symm port).edge)).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem lowerAtomOf_portAtom (port : (lowerIncidence wf).Port) :
    lowerAtomOf wf ((lowerIncidence wf).portAtom port) =
      data.incidence.portAtom (lowerPortOf wf port) := by
  change ((componentRestrictionAtomNaming data (lowerComponents wf)).symm
    (componentRestrictionAtomNaming data (lowerComponents wf)
      ((componentRestrictionPortNaming data (lowerComponents wf)).symm port).atom)).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem lowerLineOf_lineOfEdge (edge : (lowerIncidence wf).Edge) :
    lowerLineOf wf ((lowerIncidence wf).lineOfEdge edge) =
      data.incidence.lineOfEdge (lowerEdgeOf wf edge) := by
  change ((componentRestrictionLineNaming data wf (lowerComponents wf)).symm
    (componentRestrictionLineNaming data wf (lowerComponents wf)
      (((componentRestrictionEdgeNaming data (lowerComponents wf)).symm edge).line wf))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-! ## Retained original identities -/

variable {wf}

theorem lowerLineOf_lower (separated : TopSeparated data) (line : (lowerIncidence wf).Line) :
    IsLowerLine data (lowerLineOf wf line) :=
  (mem_lowerLines_iff wf separated _).mp
    ((componentRestrictionLineNaming data wf (lowerComponents wf)).symm line).2

theorem lowerAtomOf_lt (separated : TopSeparated data) (atom : (lowerIncidence wf).Atom) :
    (data.layers.atomLayer (lowerAtomOf wf atom)).1 < data.layers.bounds.ellHi :=
  (mem_lowerAtoms_iff wf separated _).mp
    ((componentRestrictionAtomNaming data (lowerComponents wf)).symm atom).2

theorem lowerEdgeOf_lower (separated : TopSeparated data) (edge : (lowerIncidence wf).Edge) :
    IsLowerLine data (data.incidence.lineOfEdge (lowerEdgeOf wf edge)) :=
  (mem_lowerEdges_iff wf separated _).mp
    ((componentRestrictionEdgeNaming data (lowerComponents wf)).symm edge).2

variable (wf)

/-- Name an original atom below the top layer in `M<ℓ`. -/
def lowerAtomFor (separated : TopSeparated data) (atom : data.incidence.Atom)
    (lt : (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi) : (lowerIncidence wf).Atom :=
  componentRestrictionAtomNaming data (lowerComponents wf)
    ⟨atom, (mem_lowerAtoms_iff wf separated atom).mpr lt⟩

/-- Name an original lower line in `M<ℓ`. -/
def lowerLineFor (separated : TopSeparated data) (line : data.incidence.Line)
    (lower : IsLowerLine data line) : (lowerIncidence wf).Line :=
  componentRestrictionLineNaming data wf (lowerComponents wf)
    ⟨line, (mem_lowerLines_iff wf separated line).mpr lower⟩

/-- Name an original edge of a lower line in `M<ℓ`. -/
def lowerEdgeFor (separated : TopSeparated data) (edge : data.incidence.Edge)
    (lower : IsLowerLine data (data.incidence.lineOfEdge edge)) : (lowerIncidence wf).Edge :=
  componentRestrictionEdgeNaming data (lowerComponents wf)
    ⟨edge, (mem_lowerEdges_iff wf separated edge).mpr lower⟩

/-- Name an original port on an edge of a lower line in `M<ℓ`. -/
def lowerPortFor (separated : TopSeparated data) (port : data.incidence.Port)
    (lower : IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port))) :
    (lowerIncidence wf).Port :=
  componentRestrictionPortNaming data (lowerComponents wf)
    ⟨port, (mem_lowerPorts_iff wf separated port).mpr lower⟩

/-- Name an original initial link in `M<ℓ`; every link is retained. -/
def lowerLinkFor (separated : TopSeparated data)
    (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi) (link : data.incidence.Link) :
    (lowerIncidence wf).Link :=
  componentRestrictionLinkNaming data (lowerComponents wf) ⟨link, mem_lowerLinks wf separated below link⟩

@[simp] theorem lowerAtomOf_lowerAtomFor (separated : TopSeparated data) (atom : data.incidence.Atom)
    (lt : (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi) :
    lowerAtomOf wf (lowerAtomFor wf separated atom lt) = atom := by
  unfold lowerAtomOf lowerAtomFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem lowerLineOf_lowerLineFor (separated : TopSeparated data) (line : data.incidence.Line)
    (lower : IsLowerLine data line) : lowerLineOf wf (lowerLineFor wf separated line lower) = line := by
  unfold lowerLineOf lowerLineFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem lowerEdgeOf_lowerEdgeFor (separated : TopSeparated data) (edge : data.incidence.Edge)
    (lower : IsLowerLine data (data.incidence.lineOfEdge edge)) :
    lowerEdgeOf wf (lowerEdgeFor wf separated edge lower) = edge := by
  unfold lowerEdgeOf lowerEdgeFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem lowerPortOf_lowerPortFor (separated : TopSeparated data) (port : data.incidence.Port)
    (lower : IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port))) :
    lowerPortOf wf (lowerPortFor wf separated port lower) = port := by
  unfold lowerPortOf lowerPortFor
  rw [Equiv.symm_apply_apply]

@[simp] theorem lowerLinkOf_lowerLinkFor (separated : TopSeparated data)
    (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi) (link : data.incidence.Link) :
    lowerLinkOf wf (lowerLinkFor wf separated below link) = link := by
  unfold lowerLinkOf lowerLinkFor
  rw [Equiv.symm_apply_apply]

theorem lowerAtomOf_surjective (separated : TopSeparated data) (atom : data.incidence.Atom)
    (lt : (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi) :
    ∃ restricted, lowerAtomOf wf restricted = atom :=
  ⟨_, lowerAtomOf_lowerAtomFor wf separated atom lt⟩

theorem lowerLineOf_surjective (separated : TopSeparated data) (line : data.incidence.Line)
    (lower : IsLowerLine data line) : ∃ restricted, lowerLineOf wf restricted = line :=
  ⟨_, lowerLineOf_lowerLineFor wf separated line lower⟩

theorem lowerEdgeOf_surjective (separated : TopSeparated data) (edge : data.incidence.Edge)
    (lower : IsLowerLine data (data.incidence.lineOfEdge edge)) :
    ∃ restricted, lowerEdgeOf wf restricted = edge :=
  ⟨_, lowerEdgeOf_lowerEdgeFor wf separated edge lower⟩

theorem lowerPortOf_surjective (separated : TopSeparated data) (port : data.incidence.Port)
    (lower : IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port))) :
    ∃ restricted, lowerPortOf wf restricted = port :=
  ⟨_, lowerPortOf_lowerPortFor wf separated port lower⟩

theorem lowerLinkOf_bijective (separated : TopSeparated data)
    (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi) :
    Function.Bijective (lowerLinkOf wf) :=
  ⟨lowerLinkOf_injective wf, fun link => ⟨_, lowerLinkOf_lowerLinkFor wf separated below link⟩⟩

/-! ## Bounds and layers of `M<ℓ` -/

variable {wf} (input : LowerInput data)

/-- The layer interval `[ellLo, ℓ − 1]` of `M<ℓ`. -/
def lowerBounds : LayerBounds where
  ellLo := data.layers.bounds.ellLo
  ellHi := data.layers.bounds.ellHi - 1
  nonempty := by have := input.below; omega

variable (wf)

/-- The layers of `M<ℓ`: every original value is kept on the shrunk bounds. -/
def lowerLayers : LayerData (lowerIncidence wf) where
  bounds := lowerBounds input
  atomLayer atom := ⟨(data.layers.atomLayer (lowerAtomOf wf atom)).1, Finset.mem_Icc.mpr
    ⟨(AtomLayer.lower_le (data.layers.atomLayer (lowerAtomOf wf atom)) :), by
      have := lowerAtomOf_lt input.separated atom
      change _ ≤ data.layers.bounds.ellHi - 1
      omega⟩⟩
  startLayer line := ⟨(data.layers.startLayer (lowerLineOf wf line)).1, Finset.mem_Icc.mpr
    ⟨(AtomLayer.lower_le (data.layers.startLayer (lowerLineOf wf line)) :), by
      have : IsLowerLine data (lowerLineOf wf line) := lowerLineOf_lower input.separated line
      unfold IsLowerLine at this
      change _ ≤ data.layers.bounds.ellHi - 1
      omega⟩⟩
  finishLayer line := shrinkFinish (bounds := data.layers.bounds) (target := lowerBounds input) rfl
    (data.layers.finishLayer (lowerLineOf wf line)) (fun last finish => by
      have := lower_finish_lt input.separated input.topRoots
        (lowerLineOf_lower input.separated line) finish
      change _ ≤ data.layers.bounds.ellHi - 1
      omega)

/-- The molecule data of `M<ℓ`. -/
abbrev lowerData : MoleculeData where
  incidence := lowerIncidence wf
  layers := lowerLayers wf input
  links := (componentRestrictionData data wf (lowerComponents wf)).links

@[simp] theorem lowerData_ellLo :
    (lowerData wf input).layers.bounds.ellLo = data.layers.bounds.ellLo := rfl

@[simp] theorem lowerData_ellHi :
    (lowerData wf input).layers.bounds.ellHi = data.layers.bounds.ellHi - 1 := rfl

theorem lowerData_atomLayer_val (atom : (lowerIncidence wf).Atom) :
    ((lowerData wf input).layers.atomLayer atom).1 = (data.layers.atomLayer (lowerAtomOf wf atom)).1 :=
  rfl

theorem lowerData_startLayer_val (line : (lowerIncidence wf).Line) :
    ((lowerData wf input).layers.startLayer line).1 =
      (data.layers.startLayer (lowerLineOf wf line)).1 :=
  rfl

theorem lowerData_finish_contains_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    ((lowerData wf input).layers.finishLayer line).Contains layer ↔
      (data.layers.finishLayer (lowerLineOf wf line)).Contains original :=
  shrinkFinish_contains_iff (bounds := data.layers.bounds)
    (target := (lowerData wf input).layers.bounds) rfl _ _ layer original same

theorem lowerData_finish_strictlyAfter_iff (line : (lowerIncidence wf).Line)
    (layer : AtomLayer (lowerData wf input).layers.bounds) (original : AtomLayer data.layers.bounds)
    (same : layer.1 = original.1) :
    ((lowerData wf input).layers.finishLayer line).StrictlyAfter layer ↔
      (data.layers.finishLayer (lowerLineOf wf line)).StrictlyAfter original :=
  shrinkFinish_strictlyAfter_iff (bounds := data.layers.bounds)
    (target := (lowerData wf input).layers.bounds) rfl _ _ layer original same

/-- Root lines of `M<ℓ` are exactly the restricted original root lines. -/
theorem lowerData_isRootLine_iff (line : (lowerIncidence wf).Line) :
    (lowerData wf input).layers.IsRootLine line ↔ data.layers.IsRootLine (lowerLineOf wf line) := by
  unfold LayerData.IsRootLine
  exact shrinkFinish_eq_rootSentinel_iff (bounds := data.layers.bounds)
    (target := (lowerData wf input).layers.bounds) rfl (data.layers.finishLayer (lowerLineOf wf line)) _

/-- `M<ℓ` is well formed: every field is inherited from the canonical restriction. -/
theorem lowerData_wellFormed : (lowerData wf input).WellFormed := by
  have restriction := canonicalRestrictionWellFormed wf (lowerComponents wf)
  refine ⟨restriction.linePathWellFormed, restriction.atomsHaveTwoTopPorts,
    restriction.atomsHaveTwoBottomPorts, restriction.parentAcyclic, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro parent child relation
    exact restriction.layerWellFormed.parentLayersMonotone relation
  · intro atom line on
    have within := restriction.layerWellFormed.atomsWithinLifespans on
    exact ⟨within.1, (lowerData_finish_contains_iff wf input line _
      (data.layers.atomLayer (lowerAtomOf wf atom)) rfl).mpr within.2⟩
  · exact restriction.initialLinkWellFormed.linkEnds_injective
  · exact restriction.initialLinkWellFormed.ellLo_eq_one
  · exact restriction.initialLinkWellFormed.endpoints_start_at_one

/-- `M<ℓ` is full when `M` is: its edge forms are the original ones. -/
theorem lowerData_isFull (full : data.IsFull) : (lowerData wf input).IsFull := by
  change (lowerIncidence wf).IsFull
  change data.incidence.IsFull at full
  rw [RawIncidence.isFull_iff_no_fixedEnd] at full ⊢
  intro edge
  exact full (lowerEdgeOf wf edge)

end

/-! ## The labeled and decorated molecule `M<ℓ` -/

noncomputable section

/-- `M<ℓ` with the inherited physical labels of its lines. -/
abbrev lowerMolecule (M : LabeledMolecule) (input : LowerInput M.data) : LabeledMolecule where
  data := lowerData M.wellFormed input
  wellFormed := lowerData_wellFormed M.wellFormed input
  labels := componentRestrictionLabeling M (lowerComponents M.wellFormed)

/-- The inherited initial gains of `M<ℓ`: the existing restriction of the
original gain set, read on the shrunk bounds. -/
def lowerGain (M : InitialGainMolecule) (input : LowerInput M.molecule.data) :
    InitialGainSet (lowerData M.molecule.wellFormed input) :=
  let restricted := (canonicalComponentRestrictionRealization M.molecule.wellFormed
    (lowerComponents M.molecule.wellFormed)).restrictInitialGain M.gain
  { ends := restricted.ends
    lowestLayer := restricted.lowestLayer
    startsAtOne := restricted.startsAtOne
    unlinked := restricted.unlinked }

/-- Page 178, Case 1: the decorated molecule `M<ℓ` of a decorated source `M`. -/
abbrev lowerPrefix (M : InitialGainMolecule) (input : LowerInput M.molecule.data) :
    InitialGainMolecule :=
  ⟨lowerMolecule M.molecule input, lowerGain M input⟩

@[simp] theorem lowerPrefix_data (M : InitialGainMolecule) (input : LowerInput M.molecule.data) :
    (lowerPrefix M input).molecule.data = lowerData M.molecule.wellFormed input := rfl

theorem lowerPrefix_isFull (M : InitialGainMolecule) (input : LowerInput M.molecule.data)
    (full : M.molecule.data.IsFull) : (lowerPrefix M input).molecule.data.IsFull :=
  lowerData_isFull M.molecule.wellFormed input full

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
