module

public import Boltzmann.Molecule.Parent
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Molecule layers, lifespans, and root lines

This file implements the layer data in paper Definition 3.1 and the line sets
in Definition 3.18. Physical atom layers form the finite interval
`[ellLo, ellHi]`. The value printed as `ellHi + 1` for a root line is represented
by the separate constructor `FinishLayer.rootSentinel`; it is never an atom
layer or an event layer.

Parent compatibility deliberately uses a non-strict inequality. Definition
3.1(5c) permits a parent and child to lie in the same physical layer, so the
parent reachability relation remains necessary to order such atoms.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- The nonempty interval of physical layer indices in a molecule. -/
structure LayerBounds where
  ellLo : ℕ
  ellHi : ℕ
  nonempty : ellLo ≤ ellHi
  deriving DecidableEq, Repr

/-- A physical atom layer. The root sentinel is intentionally not included. -/
def AtomLayer (bounds : LayerBounds) :=
  {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi}

namespace LayerBounds

/-- The lowest physical layer. -/
def bottom (bounds : LayerBounds) : AtomLayer bounds :=
  ⟨bounds.ellLo, by simp [bounds.nonempty]⟩

/-- The highest physical layer. -/
def top (bounds : LayerBounds) : AtomLayer bounds :=
  ⟨bounds.ellHi, by simp [bounds.nonempty]⟩

end LayerBounds

namespace AtomLayer

instance (bounds : LayerBounds) : Fintype (AtomLayer bounds) :=
  inferInstanceAs
    (Fintype {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

instance (bounds : LayerBounds) : DecidableEq (AtomLayer bounds) :=
  inferInstanceAs
    (DecidableEq {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

@[simp] theorem lower_le {bounds : LayerBounds} (layer : AtomLayer bounds) :
    bounds.ellLo ≤ layer.1 := by
  exact (Finset.mem_Icc.mp layer.2).1

@[simp] theorem le_upper {bounds : LayerBounds} (layer : AtomLayer bounds) :
    layer.1 ≤ bounds.ellHi := by
  exact (Finset.mem_Icc.mp layer.2).2

end AtomLayer

/-- A line's last physical layer, extended by the root value printed as
`ellHi + 1`. The sentinel is not a physical layer. -/
inductive FinishLayer (bounds : LayerBounds) where
  | physical (layer : AtomLayer bounds)
  | rootSentinel
  deriving DecidableEq

namespace FinishLayer

/-- The numerical endpoint used only to bridge to the paper's notation. -/
def endpointIndex {bounds : LayerBounds} : FinishLayer bounds → ℕ
  | .physical last => last.1
  | .rootSentinel => bounds.ellHi + 1

/-- A physical layer is at or below a finish value. -/
def Contains {bounds : LayerBounds} (finish : FinishLayer bounds)
    (layer : AtomLayer bounds) : Prop :=
  match finish with
  | .physical last => layer.1 ≤ last.1
  | .rootSentinel => True

/-- A finish value lies strictly beyond a physical layer. This is the strict
inequality in equation (3.6). -/
def StrictlyAfter {bounds : LayerBounds} (finish : FinishLayer bounds)
    (layer : AtomLayer bounds) : Prop :=
  match finish with
  | .physical last => layer.1 < last.1
  | .rootSentinel => True

instance instDecidableContains {bounds : LayerBounds}
    (finish : FinishLayer bounds) (layer : AtomLayer bounds) :
    Decidable (finish.Contains layer) := by
  cases finish with
  | physical last =>
      change Decidable (layer.1 ≤ last.1)
      infer_instance
  | rootSentinel =>
      exact isTrue trivial

instance instDecidableStrictlyAfter {bounds : LayerBounds}
    (finish : FinishLayer bounds) (layer : AtomLayer bounds) :
    Decidable (finish.StrictlyAfter layer) := by
  cases finish with
  | physical last =>
      change Decidable (layer.1 < last.1)
      infer_instance
  | rootSentinel =>
      exact isTrue trivial

theorem strictlyAfter_imp_contains {bounds : LayerBounds}
    {finish : FinishLayer bounds} {layer : AtomLayer bounds}
    (h : finish.StrictlyAfter layer) : finish.Contains layer := by
  cases finish with
  | physical last => exact Nat.le_of_lt h
  | rootSentinel => trivial

theorem contains_iff_le_endpointIndex {bounds : LayerBounds}
    (finish : FinishLayer bounds) (layer : AtomLayer bounds) :
    finish.Contains layer ↔ layer.1 ≤ finish.endpointIndex := by
  cases finish with
  | physical last => rfl
  | rootSentinel =>
      exact iff_of_true trivial
        (Nat.le_trans (AtomLayer.le_upper layer) (Nat.le_succ bounds.ellHi))

theorem strictlyAfter_iff_succ_le_endpointIndex {bounds : LayerBounds}
    (finish : FinishLayer bounds) (layer : AtomLayer bounds) :
    finish.StrictlyAfter layer ↔ layer.1 + 1 ≤ finish.endpointIndex := by
  cases finish with
  | physical last => exact Nat.lt_iff_add_one_le
  | rootSentinel =>
      exact iff_of_true trivial
        (Nat.add_le_add_right (AtomLayer.le_upper layer) 1)

@[simp] theorem not_strictlyAfter_top_physical {bounds : LayerBounds}
    (finish : AtomLayer bounds) :
    ¬ (FinishLayer.physical finish).StrictlyAfter bounds.top := by
  intro h
  exact (Nat.not_lt_of_ge (AtomLayer.le_upper finish)) h

end FinishLayer

/-- Layer assignments are data, while their compatibility requirements are
kept in the separate `LayerData.WellFormed` certificate. -/
structure LayerData (M : RawIncidence) where
  bounds : LayerBounds
  atomLayer : M.Atom → AtomLayer bounds
  startLayer : M.Line → AtomLayer bounds
  finishLayer : M.Line → FinishLayer bounds

namespace LayerData

/-- Definition 3.1(5c)'s non-strict layer monotonicity along a parent bond. -/
def ParentLayersMonotone {M : RawIncidence} (data : LayerData M) : Prop :=
  ∀ ⦃parent child : M.Atom⦄, M.Parent parent child →
    (data.atomLayer child).1 ≤ (data.atomLayer parent).1

/-- Source-facing synonym for parent-layer monotonicity. -/
abbrev ParentLayerCompatible {M : RawIncidence} (data : LayerData M) :=
  data.ParentLayersMonotone

/-- A line has the root finish value from Definition 3.3. -/
def IsRootLine {M : RawIncidence} (data : LayerData M) (line : M.Line) : Prop :=
  data.finishLayer line = .rootSentinel

instance instDecidableIsRootLine {M : RawIncidence} (data : LayerData M)
    (line : M.Line) : Decidable (data.IsRootLine line) := by
  unfold IsRootLine
  infer_instance

/-- A particle line containing an atom has ordered lifespan endpoints. This
is derived from Definition 3.1(5c). No order is imposed on a one-edge empty
line, because the printed atom-incidence condition is vacuous there. -/
def HasOrderedLifespans {M : RawIncidence} (data : LayerData M) : Prop :=
  ∀ line : M.Line, (∃ atom : M.Atom, M.AtomOnLine atom line) →
    (data.finishLayer line).Contains (data.startLayer line)

/-- Definition 3.1(5c)'s requirement that every atom incident to a line lies
inside that line's lifespan. -/
def AtomsWithinLifespans {M : RawIncidence} (data : LayerData M) : Prop :=
  ∀ ⦃atom : M.Atom⦄ ⦃line : M.Line⦄, M.AtomOnLine atom line →
    (data.startLayer line).1 ≤ (data.atomLayer atom).1 ∧
      (data.finishLayer line).Contains (data.atomLayer atom)

/-- Definition 3.1(5c) orders the endpoints of every line that actually
contains an atom. -/
theorem AtomsWithinLifespans.hasOrderedLifespans {M : RawIncidence}
    {data : LayerData M} (h : data.AtomsWithinLifespans) :
    data.HasOrderedLifespans := by
  rintro line ⟨atom, hatom⟩
  have hspan := h hatom
  rw [FinishLayer.contains_iff_le_endpointIndex] at hspan ⊢
  exact hspan.1.trans hspan.2

/-- The layer-related requirements of paper Definition 3.1. This does not
duplicate incidence, path, or acyclicity certificates. -/
structure WellFormed {M : RawIncidence} (data : LayerData M) : Prop where
  parentLayersMonotone : data.ParentLayersMonotone
  atomsWithinLifespans : data.AtomsWithinLifespans

/-- Every nonempty particle line in well-formed layer data has an ordered
lifespan, with no additional condition asserted for an empty line. -/
theorem WellFormed.hasOrderedLifespans {M : RawIncidence}
    {data : LayerData M} (h : data.WellFormed) :
    data.HasOrderedLifespans :=
  h.atomsWithinLifespans.hasOrderedLifespans

/-- The atoms in a physical layer, denoted `M_k` in Definition 3.1. -/
def atomsAt {M : RawIncidence} (data : LayerData M)
    (layer : AtomLayer data.bounds) : Finset M.Atom :=
  M.atomFinset.filter fun atom => data.atomLayer atom = layer

/-- The root particle lines `r(M)` from Definition 3.3. -/
def rootLines {M : RawIncidence} (data : LayerData M) : Finset M.Line :=
  M.lineFinset.filter data.IsRootLine

/-- The non-root particle lines `(p \ r)(M)` from Definition 3.3. -/
def nonrootLines {M : RawIncidence} (data : LayerData M) : Finset M.Line :=
  M.lineFinset \ data.rootLines

/-- Equation (3.5): a line occurs in `M_k` when
`startLayer <= k <= finishLayer`. -/
def LineOccursAt {M : RawIncidence} (data : LayerData M)
    (line : M.Line) (layer : AtomLayer data.bounds) : Prop :=
  (data.startLayer line).1 ≤ layer.1 ∧
    (data.finishLayer line).Contains layer

/-- Equation (3.6): a line crosses into `M_k` when
`startLayer <= k < finishLayer`. -/
def LineCrossesAt {M : RawIncidence} (data : LayerData M)
    (line : M.Line) (layer : AtomLayer data.bounds) : Prop :=
  (data.startLayer line).1 ≤ layer.1 ∧
    (data.finishLayer line).StrictlyAfter layer

theorem isRootLine_iff_endpointIndex {M : RawIncidence}
    (data : LayerData M) (line : M.Line) :
    data.IsRootLine line ↔
      (data.finishLayer line).endpointIndex = data.bounds.ellHi + 1 := by
  constructor
  · intro hroot
    rw [IsRootLine] at hroot
    rw [hroot]
    rfl
  · intro hindex
    cases hfinish : data.finishLayer line with
    | physical finish =>
        exfalso
        rw [hfinish] at hindex
        have hlt : finish.1 < data.bounds.ellHi + 1 :=
          Nat.lt_succ_of_le (AtomLayer.le_upper finish)
        exact (Nat.ne_of_lt hlt) hindex
    | rootSentinel => exact hfinish

theorem lineOccursAt_iff_endpointIndex {M : RawIncidence}
    (data : LayerData M) (line : M.Line)
    (layer : AtomLayer data.bounds) :
    data.LineOccursAt line layer ↔
      (data.startLayer line).1 ≤ layer.1 ∧
        layer.1 ≤ (data.finishLayer line).endpointIndex := by
  exact and_congr_right fun _ =>
    FinishLayer.contains_iff_le_endpointIndex (data.finishLayer line) layer

theorem lineCrossesAt_iff_endpointIndex {M : RawIncidence}
    (data : LayerData M) (line : M.Line)
    (layer : AtomLayer data.bounds) :
    data.LineCrossesAt line layer ↔
      (data.startLayer line).1 ≤ layer.1 ∧
        layer.1 + 1 ≤ (data.finishLayer line).endpointIndex := by
  exact and_congr_right fun _ =>
    FinishLayer.strictlyAfter_iff_succ_le_endpointIndex
      (data.finishLayer line) layer

instance instDecidableLineOccursAt {M : RawIncidence} (data : LayerData M)
    (line : M.Line) (layer : AtomLayer data.bounds) :
    Decidable (data.LineOccursAt line layer) := by
  unfold LineOccursAt
  infer_instance

instance instDecidableLineCrossesAt {M : RawIncidence} (data : LayerData M)
    (line : M.Line) (layer : AtomLayer data.bounds) :
    Decidable (data.LineCrossesAt line layer) := by
  unfold LineCrossesAt
  infer_instance

/-- Definition 3.18's set `p(M_k)`. -/
def linesOccurringAt {M : RawIncidence} (data : LayerData M)
    (layer : AtomLayer data.bounds) : Finset M.Line :=
  M.lineFinset.filter fun line => data.LineOccursAt line layer

/-- Definition 3.18's set `r(M_k)`. -/
def linesCrossingAt {M : RawIncidence} (data : LayerData M)
    (layer : AtomLayer data.bounds) : Finset M.Line :=
  M.lineFinset.filter fun line => data.LineCrossesAt line layer

@[simp] theorem mem_atomsAt {M : RawIncidence} (data : LayerData M)
    (layer : AtomLayer data.bounds) (atom : M.Atom) :
    atom ∈ data.atomsAt layer ↔ data.atomLayer atom = layer := by
  simp [atomsAt]

@[simp] theorem mem_rootLines {M : RawIncidence} (data : LayerData M)
    (line : M.Line) : line ∈ data.rootLines ↔ data.IsRootLine line := by
  simp [rootLines]

@[simp] theorem mem_nonrootLines {M : RawIncidence} (data : LayerData M)
    (line : M.Line) : line ∈ data.nonrootLines ↔ ¬ data.IsRootLine line := by
  simp [nonrootLines]

@[simp] theorem mem_linesOccurringAt {M : RawIncidence} (data : LayerData M)
    (layer : AtomLayer data.bounds) (line : M.Line) :
    line ∈ data.linesOccurringAt layer ↔ data.LineOccursAt line layer := by
  simp [linesOccurringAt]

@[simp] theorem mem_linesCrossingAt {M : RawIncidence} (data : LayerData M)
    (layer : AtomLayer data.bounds) (line : M.Line) :
    line ∈ data.linesCrossingAt layer ↔ data.LineCrossesAt line layer := by
  simp [linesCrossingAt]

theorem lineCrossesAt_imp_lineOccursAt {M : RawIncidence}
    (data : LayerData M) {line : M.Line} {layer : AtomLayer data.bounds}
    (h : data.LineCrossesAt line layer) : data.LineOccursAt line layer := by
  exact ⟨h.1, FinishLayer.strictlyAfter_imp_contains h.2⟩

/-- Equation (3.6)'s crossing set is contained in equation (3.5)'s occurring
set. -/
theorem linesCrossingAt_subset_linesOccurringAt {M : RawIncidence}
    (data : LayerData M) (layer : AtomLayer data.bounds) :
    data.linesCrossingAt layer ⊆ data.linesOccurringAt layer := by
  intro line hline
  rw [data.mem_linesOccurringAt]
  exact data.lineCrossesAt_imp_lineOccursAt
    ((data.mem_linesCrossingAt layer line).mp hline)

theorem lineCrossesAt_top_iff_isRootLine {M : RawIncidence}
    (data : LayerData M) (line : M.Line) :
    data.LineCrossesAt line data.bounds.top ↔ data.IsRootLine line := by
  constructor
  · rintro ⟨_, hfinish⟩
    cases hEq : data.finishLayer line with
    | physical finish =>
        exfalso
        have hlt : data.bounds.ellHi < finish.1 := by
          rw [hEq] at hfinish
          change (data.bounds.top).1 < finish.1 at hfinish
          exact hfinish
        exact (Nat.not_lt_of_ge (AtomLayer.le_upper finish)) hlt
    | rootSentinel => exact hEq
  · intro hroot
    refine ⟨AtomLayer.le_upper (data.startLayer line), ?_⟩
    rw [IsRootLine] at hroot
    rw [hroot]
    trivial

/-- The equality `r(M_ellHi) = r(M)` following Definition 3.18. -/
theorem linesCrossingAt_top_eq_rootLines {M : RawIncidence}
    (data : LayerData M) :
    data.linesCrossingAt data.bounds.top = data.rootLines := by
  ext line
  simpa only [data.mem_linesCrossingAt, data.mem_rootLines] using
    data.lineCrossesAt_top_iff_isRootLine line

/-- Parent layer monotonicity extends along the strict descendant order. -/
theorem WellFormed.atomLayer_le_of_precedes {M : RawIncidence}
    {data : LayerData M} (h : data.WellFormed) {lower upper : M.Atom}
    (hprec : M.Precedes lower upper) :
    (data.atomLayer lower).1 ≤ (data.atomLayer upper).1 := by
  induction hprec using Relation.TransGen.trans_induction_on with
  | single hparent => exact h.parentLayersMonotone hparent
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- The start layer of a bottom end is inherited from its unique line owner,
as permitted by Definition 3.1(2). -/
def startLayerOfBottomEnd {M : RawIncidence} (data : LayerData M)
    (endEdge : M.BottomEnd) : AtomLayer data.bounds :=
  data.startLayer (M.lineOfEdge endEdge.1)

/-- The finish layer of a top end is inherited from its unique line owner,
as permitted by Definition 3.1(2). -/
def finishLayerOfTopEnd {M : RawIncidence} (data : LayerData M)
    (endEdge : M.TopEnd) : FinishLayer data.bounds :=
  data.finishLayer (M.lineOfEdge endEdge.1)

@[simp] theorem startLayerOfBottomEnd_bottomEndOf {M : RawIncidence}
    (data : LayerData M) (ends : M.LineEndWellFormed) (line : M.Line) :
    data.startLayerOfBottomEnd (ends.bottomEndOf line) =
      data.startLayer line := by
  simp [startLayerOfBottomEnd]

@[simp] theorem finishLayerOfTopEnd_topEndOf {M : RawIncidence}
    (data : LayerData M) (ends : M.LineEndWellFormed) (line : M.Line) :
    data.finishLayerOfTopEnd (ends.topEndOf line) =
      data.finishLayer line := by
  simp [finishLayerOfTopEnd]

end LayerData

end Boltzmann.Molecule
