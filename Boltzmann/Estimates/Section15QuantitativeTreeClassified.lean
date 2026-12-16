module

public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Estimates.Prop97QualifiedInterface

/-!
# Section 15 trees: classification and counts on one leaf

Source: arXiv:2408.07818v3, printed page 178 (proof of Proposition 6.3:
"for each sub-case we have only good, normal, and bad elementary molecules in
`M′`"), Definition 9.4 and Remark 9.5 (printed pages 83--84), with the
author-corrected initial-gain branch already used by GAIN's interface.

The Chapter 15 sequences produce, besides the components of Proposition 15.1,
components of four shapes only: `{2}`, `{3}`, `{4}` and `{33A}`.  For these
no goodness witness is needed to place a component in "good, normal or bad":
a `{2}` is normal, a `{4}` is bad, and a `{3}` or `{33A}` is good or normal by
the very definition of the normal clause.  This module proves that, the
monotonicity of the (corrected) good clauses when the support restriction
shrinks or the list of earlier components grows, and the splitting of the
good-position and Four counts over a concatenated component list.  The leaf
classification and the good, bad and root counters of both GAIN interfaces
(`Proposition97Blueprint` and the qualified `Proposition97Qualified`) are read
as these list notions by `rfl`.

Nonclaims: no component is shown to be good here, no word or cut is built,
and nothing about Proposition 9.7, 15.1 or 6.3 is asserted.  `{33B}` and
`{44}` components are classified only through an explicit goodness proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.HardSphere.Proposition97Blueprint

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## Shapes that need no goodness witness -/

/-- The four elementary shapes of Definition 8.11 that are good, normal or bad
by Definition 9.4 without any witness: `{2}`, `{3}`, `{4}`, `{33A}`. -/
def AllowedShape {M : RawIncidence} (X : M.CutComponent) : Prop :=
  X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA

section Corrected

variable {data : MoleculeData} {d : ℕ}

/-- **Definition 9.4 for the four allowed shapes.**  A `{2}` is normal, a `{4}`
is bad, a `{3}` is good when its corrected good clause holds and normal
otherwise, and a `{33A}` likewise. -/
theorem goodNormalBad_of_allowedShape (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (earlier : data.incidence.CutMolecule)
    {X : data.incidence.CutComponent} (shape : AllowedShape X) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨
      GoodnessContext.IsBad X := by
  rcases shape with two | three | four | thirtyThreeA
  · exact Or.inr (Or.inl (Or.inl two))
  · by_cases good : InitialGainGoodness.Component.IsGoodThree gain ctx earlier X
    · rcases good with old | ⟨_, marked⟩
      · exact Or.inl (Or.inl (Or.inl old))
      · exact Or.inl (Or.inr ⟨Or.inl three, marked⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
  · exact Or.inr (Or.inr four)
  · by_cases good : ctx.IsGoodThirtyThreeA X
    · exact Or.inl (Or.inl (Or.inr (Or.inl good)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨thirtyThreeA, good⟩)))

/-- Every component of a list is good, normal or bad, each read among the
components listed before it, with the corrected initial-gain branch. -/
def ListClassified (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) : Prop :=
  ∀ i X, mol[i]? = some X →
    InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X ∨
      InitialGainGoodness.Component.IsNormal gain ctx (mol.take i) X ∨
      GoodnessContext.IsBad X

/-- A list is classified when each component has an allowed shape or is
proved good among the components before it. -/
theorem listClassified_of_shapes (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule)
    (each : ∀ i X, mol[i]? = some X →
      AllowedShape X ∨ InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X) :
    ListClassified gain ctx mol := by
  intro i X member
  rcases each i X member with shape | good
  · exact goodNormalBad_of_allowedShape gain ctx (mol.take i) shape
  · exact Or.inl good

/-- The same with every component of an allowed shape. -/
theorem listClassified_of_allowedShapes (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule)
    (shapes : ∀ X ∈ mol, AllowedShape X) : ListClassified gain ctx mol :=
  listClassified_of_shapes gain ctx mol fun _ X member =>
    Or.inl (shapes X (List.mem_of_getElem? member))

end Corrected

/-- GAIN's leaf classification is the list classification of the leaf's own
output, gain and context. -/
theorem classified_iff_listClassified {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (input : SourceInput source d epsilon) (word : Word source d) (leaf : Leaf word) :
    Classified input word leaf ↔
      ListClassified (inheritedGain word leaf) (goodnessContext input word leaf)
        (outputMolecule word leaf) :=
  Iff.rfl

/-! ## Monotonicity of goodness in the support restriction -/

section Restriction

variable {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
  {R : Set (Definition94Variables d M)}

/-- The same context with a smaller support restriction. -/
def restrictContext (R : Set (Definition94Variables d M)) : GoodnessContext d M :=
  { ctx with restriction := R }

variable {ctx}

private theorem positionsNear_restrict (hR : R ⊆ ctx.restriction) {e e' : M.Edge}
    (h : ctx.PositionsNear e e') : (restrictContext ctx R).PositionsNear e e' :=
  fun z hz => h z (hR hz)

private theorem positionsFar_restrict (hR : R ⊆ ctx.restriction) {e e' : M.Edge}
    (h : ctx.PositionsFar e e') : (restrictContext ctx R).PositionsFar e e' :=
  fun z hz => h z (hR hz)

private theorem velocitiesNear_restrict (hR : R ⊆ ctx.restriction) {e e' : M.Edge}
    (h : ctx.VelocitiesNear e e') : (restrictContext ctx R).VelocitiesNear e e' :=
  fun z hz => h z (hR hz)

private theorem velocitiesNearWeak_restrict (hR : R ⊆ ctx.restriction) {e e' : M.Edge}
    (h : ctx.VelocitiesNearWeak e e') : (restrictContext ctx R).VelocitiesNearWeak e e' :=
  fun z hz => h z (hR hz)

private theorem velocitiesFar_restrict (hR : R ⊆ ctx.restriction) {e e' : M.Edge}
    (h : ctx.VelocitiesFar e e') : (restrictContext ctx R).VelocitiesFar e e' :=
  fun z hz => h z (hR hz)

private theorem velocitiesFarStrong_restrict (hR : R ⊆ ctx.restriction) {e e' : M.Edge}
    (h : ctx.VelocitiesFarStrong e e') : (restrictContext ctx R).VelocitiesFarStrong e e' :=
  fun z hz => h z (hR hz)

private theorem timesNear_restrict (hR : R ⊆ ctx.restriction) {n n' : M.Atom}
    (h : ctx.TimesNear n n') : (restrictContext ctx R).TimesNear n n' :=
  fun z hz => h z (hR hz)

private theorem timesFar_restrict (hR : R ⊆ ctx.restriction) {n n' : M.Atom}
    (h : ctx.TimesFar n n') : (restrictContext ctx R).TimesFar n n' :=
  fun z hz => h z (hR hz)

theorem isGoodThree_restrict (hR : R ⊆ ctx.restriction) {earlier : M.CutMolecule}
    {X : M.CutComponent} (h : ctx.IsGoodThree earlier X) :
    (restrictContext ctx R).IsGoodThree earlier X := by
  obtain ⟨three, n, atoms, e1, fixed, at1, alternative⟩ := h
  refine ⟨three, n, atoms, e1, fixed, at1, ?_⟩
  rcases alternative with ⟨n', e', live, near | ⟨e, free, atE, serial, position | link⟩⟩ |
      ⟨ei, ej, pair, velocity | position | link⟩
  · exact Or.inl ⟨n', e', live, Or.inl (timesNear_restrict hR near)⟩
  · exact Or.inl ⟨n', e', live, Or.inr ⟨e, free, atE, serial,
      Or.inl (positionsNear_restrict hR position)⟩⟩
  · exact Or.inl ⟨n', e', live, Or.inr ⟨e, free, atE, serial, Or.inr link⟩⟩
  · exact Or.inr ⟨ei, ej, pair, Or.inl (velocitiesNear_restrict hR velocity)⟩
  · exact Or.inr ⟨ei, ej, pair, Or.inr (Or.inl (positionsNear_restrict hR position))⟩
  · exact Or.inr ⟨ei, ej, pair, Or.inr (Or.inr link)⟩

theorem isGoodThirtyThreeA_restrict (hR : R ⊆ ctx.restriction) {X : M.CutComponent}
    (h : ctx.IsGoodThirtyThreeA X) : (restrictContext ctx R).IsGoodThirtyThreeA X := by
  obtain ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, at1, fixed7, at7, alternative⟩ := h
  refine ⟨shape, n1, n2, different, atoms, e1, e7, fixed1, at1, fixed7, at7, ?_⟩
  rcases alternative with position | velocity | time | layer
  · exact Or.inl (positionsFar_restrict hR position)
  · exact Or.inr (Or.inl (velocitiesFarStrong_restrict hR velocity))
  · exact Or.inr (Or.inr (Or.inl (timesFar_restrict hR time)))
  · exact Or.inr (Or.inr (Or.inr layer))

theorem isGoodThirtyThreeB_restrict (hR : R ⊆ ctx.restriction) {X : M.CutComponent}
    (h : ctx.IsGoodThirtyThreeB X) : (restrictContext ctx R).IsGoodThirtyThreeB X := by
  obtain ⟨shape, n1, n2, different, atoms, kind1, kind2, ⟨a, member, ei, ej, pair, far⟩, time⟩ :=
    h
  exact ⟨shape, n1, n2, different, atoms, kind1, kind2,
    ⟨a, member, ei, ej, pair, velocitiesFar_restrict hR far⟩, timesFar_restrict hR time⟩

theorem isGoodFortyFour_restrict (hR : R ⊆ ctx.restriction) {X : M.CutComponent}
    (h : ctx.IsGoodFortyFour X) : (restrictContext ctx R).IsGoodFortyFour X := by
  obtain ⟨shape, n1, n2, different, atoms, e1, e7, free1, at1, free7, at7, becomes,
    position, velocity⟩ := h
  exact ⟨shape, n1, n2, different, atoms, e1, e7, free1, at1, free7, at7, becomes,
    positionsNear_restrict hR position, velocitiesNearWeak_restrict hR velocity⟩

theorem isGoodFour_restrict (hR : R ⊆ ctx.restriction) {earlier : M.CutMolecule}
    {X : M.CutComponent} (h : ctx.IsGoodFour earlier X) :
    (restrictContext ctx R).IsGoodFour earlier X := by
  obtain ⟨four, n, atoms, alternative⟩ := h
  refine ⟨four, n, atoms, ?_⟩
  rcases alternative with ⟨n', e', live, e, free, atE, position | link⟩ |
      ⟨ei, ej, pair, velocity | position | link⟩
  · exact Or.inl ⟨n', e', live, e, free, atE, Or.inl (positionsNear_restrict hR position)⟩
  · exact Or.inl ⟨n', e', live, e, free, atE, Or.inr link⟩
  · exact Or.inr ⟨ei, ej, pair, Or.inl (velocitiesNear_restrict hR velocity)⟩
  · exact Or.inr ⟨ei, ej, pair, Or.inr (Or.inl (positionsNear_restrict hR position))⟩
  · exact Or.inr ⟨ei, ej, pair, Or.inr (Or.inr link)⟩

/-- **Definition 9.4(3) survives a smaller support restriction**: every good
clause asserts its inequality throughout the restriction, with witnesses
chosen before it, and links and layers are unchanged. -/
theorem isGood_restrict (hR : R ⊆ ctx.restriction) {earlier : M.CutMolecule}
    {X : M.CutComponent} (h : ctx.IsGood earlier X) :
    (restrictContext ctx R).IsGood earlier X := by
  rcases h with three | thirtyThreeA | thirtyThreeB | fortyFour | four
  · exact Or.inl (isGoodThree_restrict hR three)
  · exact Or.inr (Or.inl (isGoodThirtyThreeA_restrict hR thirtyThreeA))
  · exact Or.inr (Or.inr (Or.inl (isGoodThirtyThreeB_restrict hR thirtyThreeB)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isGoodFortyFour_restrict hR fortyFour))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isGoodFour_restrict hR four))))

end Restriction

/-- The corrected good clause survives a smaller support restriction; the
initial-gain branch does not read the restriction at all. -/
theorem corrected_isGood_restrict {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    {ctx : GoodnessContext d data.incidence} {R : Set (Definition94Variables d data.incidence)}
    (hR : R ⊆ ctx.restriction) {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent}
    (h : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    InitialGainGoodness.Component.IsGood gain (restrictContext ctx R) earlier X := by
  rcases h with old | marked
  · exact Or.inl (isGood_restrict hR old)
  · exact Or.inr marked

/-- The corrected good empty end does not read the restriction. -/
theorem corrected_isGoodEmptyEnd_restrict {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) {ctx : GoodnessContext d data.incidence}
    (R : Set (Definition94Variables d data.incidence)) {edge : data.incidence.Edge}
    (h : InitialGainGoodness.Component.IsGoodEmptyEnd gain ctx edge) :
    InitialGainGoodness.Component.IsGoodEmptyEnd gain (restrictContext ctx R) edge :=
  h

/-! ## Monotonicity of goodness in the earlier components -/

section Earlier

variable {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)

theorem earlierLivePort_mono {earlier earlier' : M.CutMolecule}
    (sub : ∀ Y ∈ earlier, Y ∈ earlier') {n' : M.Atom} {e' : M.Port}
    (h : GoodnessContext.EarlierLivePort earlier n' e') :
    GoodnessContext.EarlierLivePort earlier' n' e' := by
  obtain ⟨Y, member, atoms, at', live⟩ := h
  exact ⟨Y, sub Y member, atoms, at', live⟩

/-- **More earlier components keep a component good**: the earlier
components only supply witnesses of clauses (3a) and (3e). -/
theorem isGood_mono_earlier {earlier earlier' : M.CutMolecule}
    (sub : ∀ Y ∈ earlier, Y ∈ earlier') {X : M.CutComponent}
    (h : ctx.IsGood earlier X) : ctx.IsGood earlier' X := by
  rcases h with ⟨three, n, atoms, e1, fixed, at1, alternative⟩ | rest | rest | rest |
      ⟨four, n, atoms, alternative⟩
  · refine Or.inl ⟨three, n, atoms, e1, fixed, at1, ?_⟩
    rcases alternative with ⟨n', e', live, rest⟩ | rest
    · exact Or.inl ⟨n', e', earlierLivePort_mono sub live, rest⟩
    · exact Or.inr rest
  · exact Or.inr (Or.inl rest)
  · exact Or.inr (Or.inr (Or.inl rest))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rest)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨four, n, atoms, ?_⟩)))
    rcases alternative with ⟨n', e', live, rest⟩ | rest
    · exact Or.inl ⟨n', e', earlierLivePort_mono sub live, rest⟩
    · exact Or.inr rest

end Earlier

theorem corrected_isGood_mono_earlier {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    {earlier earlier' : data.incidence.CutMolecule} (sub : ∀ Y ∈ earlier, Y ∈ earlier')
    {X : data.incidence.CutComponent}
    (h : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    InitialGainGoodness.Component.IsGood gain ctx earlier' X := by
  rcases h with old | marked
  · exact Or.inl (isGood_mono_earlier ctx sub old)
  · exact Or.inr marked

/-! ## Counts over a concatenated component list -/

section Counts

variable {data : MoleculeData} {d : ℕ}

/-- The number of corrected good positions of a component list, each read
among the components listed before it.  On a leaf of a word this is GAIN's
`goodComponentCount` (`goodComponentCount_eq`). -/
def goodPositionCount (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) : ℕ :=
  ((List.range mol.length).filter fun i =>
    ∃ X, mol[i]? = some X ∧
      InitialGainGoodness.Component.IsGood gain ctx (mol.take i) X).length

theorem goodComponentCount_eq {source : InitialGainMolecule} {epsilon : ℝ}
    (input : SourceInput source d epsilon) (word : Word source d) (leaf : Leaf word) :
    goodComponentCount input word leaf =
      goodPositionCount (inheritedGain word leaf) (goodnessContext input word leaf)
        (outputMolecule word leaf) :=
  rfl

/-- The good positions of the second block of a concatenation, read among the
whole first block and the earlier part of the second. -/
def goodPositionCountAfter (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (first second : data.incidence.CutMolecule) : ℕ :=
  ((List.range second.length).filter fun j =>
    ∃ X, second[j]? = some X ∧
      InitialGainGoodness.Component.IsGood gain ctx (first ++ second.take j) X).length

/-- **The good count splits over a concatenation.** -/
theorem goodPositionCount_append (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (first second : data.incidence.CutMolecule) :
    goodPositionCount gain ctx (first ++ second) =
      goodPositionCount gain ctx first + goodPositionCountAfter gain ctx first second := by
  unfold goodPositionCount goodPositionCountAfter
  rw [List.length_append, List.range_add, List.filter_append, List.length_append,
    List.filter_map, List.length_map]
  congr 2
  · apply List.filter_congr
    intro i member
    have hi : i < first.length := List.mem_range.mp member
    rw [List.getElem?_append_left hi, List.take_append_of_le_length hi.le]
  · apply List.filter_congr
    intro j _
    simp only [Function.comp_apply]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.take_append, Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]
    exact decide_eq_decide.mpr Iff.rfl

/-- The good positions of a first block are counted in any extension. -/
theorem goodPositionCount_le_append (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (first second : data.incidence.CutMolecule) :
    goodPositionCount gain ctx first ≤ goodPositionCount gain ctx (first ++ second) := by
  rw [goodPositionCount_append]
  exact Nat.le_add_right _ _

/-- **The Four count splits over a concatenation.** -/
theorem fourCount_append (first second : data.incidence.CutMolecule) :
    GoodnessContext.fourCount (first ++ second) =
      GoodnessContext.fourCount first + GoodnessContext.fourCount second := by
  unfold GoodnessContext.fourCount
  rw [List.filter_append, List.length_append]

/-- No allowed `{2}`, `{3}` or `{33A}` component is a Four. -/
theorem fourCount_eq_zero_of_noFour (mol : data.incidence.CutMolecule)
    (noFour : ∀ X ∈ mol, ¬ X.IsFour) : GoodnessContext.fourCount mol = 0 := by
  unfold GoodnessContext.fourCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro X member
  simpa using noFour X member

end Counts

/-- GAIN's leaf bad count is the Four count of the output plus the empty ends of
the leaf's molecule. -/
theorem badCount_eq {source : InitialGainMolecule} {d : ℕ} (word : Word source d)
    (leaf : Leaf word) :
    badCount word leaf = GoodnessContext.fourCount (outputMolecule word leaf) +
      GoodnessContext.emptyEndCount (word.target leaf.1).incidence :=
  rfl

/-- GAIN's leaf good count is the good-position count plus the good empty
ends. -/
theorem goodCount_eq {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (input : SourceInput source d epsilon) (word : Word source d) (leaf : Leaf word) :
    goodCount input word leaf =
      goodPositionCount (inheritedGain word leaf) (goodnessContext input word leaf)
        (outputMolecule word leaf) + goodEmptyCount input word leaf :=
  rfl

/-! ## The same readings on GAIN's qualified interface -/

section Qualified

open Boltzmann.HardSphere

variable {source : InitialGainMolecule} {family : Proposition97Qualified.Family} {d : ℕ}
  {epsilon : ℝ}

/-- GAIN's qualified leaf classification is the list classification of the
leaf's own output, gain and qualified context. -/
theorem qualified_classified_iff_listClassified
    (input : Proposition97Qualified.QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    Proposition97Qualified.Classified input word leaf ↔
      ListClassified (inheritedGain word leaf)
        (Proposition97Qualified.goodnessContext input word leaf) (outputMolecule word leaf) :=
  Iff.rfl

/-- GAIN's qualified good-component count is the good-position count of the
leaf's own output. -/
theorem qualified_goodComponentCount_eq
    (input : Proposition97Qualified.QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    Proposition97Qualified.goodComponentCount input word leaf =
      goodPositionCount (inheritedGain word leaf)
        (Proposition97Qualified.goodnessContext input word leaf) (outputMolecule word leaf) :=
  rfl

/-- GAIN's qualified leaf good count is the good-position count plus the
qualified good empty ends. -/
theorem qualified_goodCount_eq
    (input : Proposition97Qualified.QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    Proposition97Qualified.goodCount input word leaf =
      goodPositionCount (inheritedGain word leaf)
          (Proposition97Qualified.goodnessContext input word leaf) (outputMolecule word leaf) +
        Proposition97Qualified.goodEmptyCount input word leaf :=
  rfl

/-- GAIN's qualified bad count is the Four count of the output plus the empty
ends of the leaf's molecule. -/
theorem qualified_badCount_eq (word : Word source d) (leaf : Leaf word) :
    Proposition97Qualified.badCount word leaf =
      GoodnessContext.fourCount (outputMolecule word leaf) +
        GoodnessContext.emptyEndCount (word.target leaf.1).incidence :=
  rfl

/-- GAIN's qualified root number is the number of lines crossing the top. -/
theorem qualified_rootCard_eq (source : InitialGainMolecule) :
    Proposition97Qualified.rootCard source =
      (source.molecule.data.layers.linesCrossingAt source.molecule.data.layers.bounds.top).card :=
  rfl

end Qualified

end
end Boltzmann.Estimates.Section15QuantitativeTree
