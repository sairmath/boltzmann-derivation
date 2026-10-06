module

public import Boltzmann.Molecule.Isomorphism

/-!
# The same original molecule in layer-origin coordinates

Locked source: arXiv:2408.07818v3, Definition 3.1(1a),(2),(3),(5c),
Definitions 3.2--3.3 and 3.22, and Remark 3.24, printed pages 25--27
and 32--33. Rebase the physical interval `[lo, hi]` to `[1, hi-lo+1]`
by the explicit map `k ↦ k-lo+1`. This is a layer-coordinate change,
not a replacement of the original molecule by a collision-word molecule.

The ENTIRE raw incidence is definitionally unchanged: all five identity
carriers, atom kinds, end statuses, primitive port maps, owners and serial
relations are the originals. The complete initial-link data, including
their literal unordered bottom-end pairs, are also unchanged. Physical
finish layers are rebased while the root sentinel stays a root sentinel.
In particular fullness and C-classification are definitionally unchanged.

Original well-formedness proves actual rebased well-formedness. Whenever
an initial link exists, the existing source certificate forces `lo=1`,
so its start-layer-one condition is preserved rather than assumed anew.
No condition is added to atom-free particle-line lifespans.

The construction and well-formedness also cover `lo=0`. The natural-number
restoration formula using the offset `lo-1` is stated ONLY under `1≤lo`.
This file does not identify that truncated natural offset with the real
clock origin `(lo : ℝ)-1`, prove a time-domain or state-transport theorem,
or identify either sign of the paper's input weights. Nor is this a
`MoleculeDataIso`, whose bounds-preservation field would be inappropriate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

private def localClockRebaseBounds (bounds : LayerBounds) : LayerBounds where
  ellLo := 1
  ellHi := bounds.ellHi - bounds.ellLo + 1
  nonempty := by omega

private def localClockRebaseAtomLayer {bounds : LayerBounds}
    (layer : AtomLayer bounds) : AtomLayer (localClockRebaseBounds bounds) :=
  ⟨layer.1 - bounds.ellLo + 1, by
    have upper := layer.le_upper
    change _ ∈ Finset.Icc 1 (bounds.ellHi - bounds.ellLo + 1)
    rw [Finset.mem_Icc]
    omega⟩

private def localClockRebaseFinishLayer {bounds : LayerBounds} :
    FinishLayer bounds → FinishLayer (localClockRebaseBounds bounds)
  | .physical layer => .physical (localClockRebaseAtomLayer layer)
  | .rootSentinel => .rootSentinel

private def localClockRebaseLayers {raw : RawIncidence}
    (layers : LayerData raw) : LayerData raw where
  bounds := localClockRebaseBounds layers.bounds
  atomLayer atom := localClockRebaseAtomLayer (layers.atomLayer atom)
  startLayer line := localClockRebaseAtomLayer (layers.startLayer line)
  finishLayer line := localClockRebaseFinishLayer (layers.finishLayer line)

/-- The actual original molecule with the same incidence and links, and
only the explicitly translated physical layer coordinates. -/
def definition73LocalClockRebase (data : MoleculeData) : MoleculeData where
  incidence := data.incidence
  layers := localClockRebaseLayers data.layers
  links := data.links

/-- Both the complete raw structure and all literal initial-link endpoint
data are unchanged, not merely equivalent in cardinality. -/
theorem definition73LocalClockRebase_incidence_links (data : MoleculeData) :
    data.definition73LocalClockRebase.incidence = data.incidence ∧
      data.definition73LocalClockRebase.links = data.links := ⟨rfl, rfl⟩

/-- The exact rebased interval has the same number of physical layers. -/
theorem definition73LocalClockRebase_bounds (data : MoleculeData) :
    data.definition73LocalClockRebase.layers.bounds.ellLo = 1 ∧
      data.definition73LocalClockRebase.layers.bounds.ellHi =
        data.layers.bounds.ellHi - data.layers.bounds.ellLo + 1 := ⟨rfl, rfl⟩

/-- The SAME original atom has the literal translated physical layer. -/
theorem definition73LocalClockRebase_atomLayer (data : MoleculeData)
    (atom : data.incidence.Atom) :
    (data.definition73LocalClockRebase.layers.atomLayer atom).1 =
      (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 := rfl

/-- Every original particle line, including an atom-free line, keeps its
identity and has the literal translated start layer. -/
theorem definition73LocalClockRebase_startLayer (data : MoleculeData)
    (line : data.incidence.Line) :
    (data.definition73LocalClockRebase.layers.startLayer line).1 =
      (data.layers.startLayer line).1 - data.layers.bounds.ellLo + 1 := rfl

/-- Physical finishes translate by the same map; `none` is the unchanged
root sentinel, never a physical atom layer. -/
theorem definition73LocalClockRebase_finishLayer (data : MoleculeData)
    (line : data.incidence.Line) :
    FinishLayer.exactCode (data.definition73LocalClockRebase.layers.finishLayer line) =
      (FinishLayer.exactCode (data.layers.finishLayer line)).map
        (fun layer => layer - data.layers.bounds.ellLo + 1) := by
  change FinishLayer.exactCode (localClockRebaseFinishLayer (data.layers.finishLayer line)) = _
  cases data.layers.finishLayer line <;> rfl

/-- Root membership is preserved on the literal original line carrier. -/
theorem definition73LocalClockRebase_isRootLine_iff (data : MoleculeData)
    (line : data.incidence.Line) :
    data.definition73LocalClockRebase.layers.IsRootLine line ↔
      data.layers.IsRootLine line := by
  change localClockRebaseFinishLayer (data.layers.finishLayer line) = .rootSentinel ↔
    data.layers.finishLayer line = .rootSentinel
  cases data.layers.finishLayer line <;> simp [localClockRebaseFinishLayer]

/-- Adding the natural offset recovers every original physical layer and
both lifespan coordinates when the original lowest layer is positive.
The root constructor is preserved, not numerically reinterpreted. -/
theorem definition73LocalClockRebase_restore_layers (data : MoleculeData)
    (lowestPositive : 1 ≤ data.layers.bounds.ellLo) :
    (∀ atom : data.incidence.Atom,
      (data.definition73LocalClockRebase.layers.atomLayer atom).1 +
          (data.layers.bounds.ellLo - 1) = (data.layers.atomLayer atom).1) ∧
    (∀ line : data.incidence.Line,
      (data.definition73LocalClockRebase.layers.startLayer line).1 +
          (data.layers.bounds.ellLo - 1) = (data.layers.startLayer line).1) ∧
    (∀ line : data.incidence.Line,
      (FinishLayer.exactCode (data.definition73LocalClockRebase.layers.finishLayer line)).map
          (fun layer => layer + (data.layers.bounds.ellLo - 1)) =
        FinishLayer.exactCode (data.layers.finishLayer line)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro atom
    rw [definition73LocalClockRebase_atomLayer]
    have lower := (data.layers.atomLayer atom).lower_le
    omega
  · intro line
    rw [definition73LocalClockRebase_startLayer]
    have lower := (data.layers.startLayer line).lower_le
    omega
  · intro line
    rw [definition73LocalClockRebase_finishLayer]
    cases finish : data.layers.finishLayer line with
    | physical layer =>
        change some (layer.1 - data.layers.bounds.ellLo + 1 +
          (data.layers.bounds.ellLo - 1)) = some layer.1
        apply congrArg some
        have lower := layer.lower_le
        omega
    | rootSentinel => rfl

/-- All original well-formedness fields survive the exact layer rebase.
Initial links use the already proved source `lo=1` consequence; no new
link, path, lifespan or atom-free-line assumption is introduced. -/
theorem definition73LocalClockRebase_wellFormed (data : MoleculeData)
    (hWF : data.WellFormed) : data.definition73LocalClockRebase.WellFormed := by
  refine
    { linePathWellFormed := hWF.linePathWellFormed
      atomsHaveTwoTopPorts := hWF.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := hWF.atomsHaveTwoBottomPorts
      parentAcyclic := hWF.parentAcyclic
      layerWellFormed := ?_
      initialLinkWellFormed := ?_ }
  · constructor
    · intro parent child relation
      have ordered := hWF.parentLayersMonotone relation
      change (data.layers.atomLayer child).1 - data.layers.bounds.ellLo + 1 ≤
        (data.layers.atomLayer parent).1 - data.layers.bounds.ellLo + 1
      omega
    · intro atom line onLine
      have span := hWF.atomsWithinLifespans onLine
      constructor
      · change (data.layers.startLayer line).1 - data.layers.bounds.ellLo + 1 ≤
          (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1
        omega
      · change (localClockRebaseFinishLayer (data.layers.finishLayer line)).Contains
          (localClockRebaseAtomLayer (data.layers.atomLayer atom))
        cases finish : data.layers.finishLayer line with
        | physical layer =>
            have covered : (data.layers.atomLayer atom).1 ≤ layer.1 := by
              simpa only [finish, FinishLayer.Contains] using span.2
            change (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 ≤
              layer.1 - data.layers.bounds.ellLo + 1
            omega
        | rootSentinel => trivial
  · refine
      { linkEnds_injective := hWF.linkEnds_injective
        ellLo_eq_one := fun _ => rfl
        endpoints_start_at_one := ?_ }
    intro link endEdge incident
    have sourceLowest := hWF.ellLo_eq_one_of_link link
    have sourceStart := hWF.linkStartsAtOne link endEdge incident
    change (data.layers.startLayer (data.incidence.lineOfEdge endEdge.1)).1 = 1 at sourceStart
    change (data.layers.startLayer (data.incidence.lineOfEdge endEdge.1)).1 -
      data.layers.bounds.ellLo + 1 = 1
    omega

end Boltzmann.Molecule.MoleculeData
