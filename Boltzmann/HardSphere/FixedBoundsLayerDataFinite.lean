module

public import Boltzmann.HardSphere.Remark513Equation532BoundedSingleLayerNormalizedFiniteCode

/-!
# Layer data over fixed layer bounds is finite

The bounded finite-code pipeline proves single-layer `LayerData` finite over a
fixed raw incidence carrier, and the Definition-5.7 classes it serves are
single-layer.  The Definition-3.20 `F` families are not: they run over the
whole interval from layer `1` to layer `ell`.

Nothing about single layers is needed.  Once the two numerical bounds are
pinned, the layer carrier and the finish carrier are finite, and `LayerData`
is exactly three functions into them.  This module records the general
statement.

It does not prove any Definition-3.20 root fibre finite.  That still needs
bounds for the five raw counts of a Definition-3.20 representative, which are
not available here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Layer data over one fixed raw incidence carrier with one fixed layer
interval. -/
abbrev LayerDataWithBounds (raw : RawIncidence) (bounds : LayerBounds) :=
  {layers : LayerData raw // layers.bounds = bounds}

/-- The finish carrier of a fixed layer interval is finite. -/
instance finishLayerFinite (bounds : LayerBounds) :
    Finite (FinishLayer bounds) := by
  classical
  refine Finite.of_injective
    (fun finish : FinishLayer bounds =>
      match finish with
      | .physical layer => (some layer : Option (AtomLayer bounds))
      | .rootSentinel => none) ?_
  intro first second equal
  cases first with
  | physical firstLayer =>
      cases second with
      | physical secondLayer =>
          simpa using congrArg (fun code => code) equal
      | rootSentinel => simp at equal
  | rootSentinel =>
      cases second with
      | physical secondLayer => simp at equal
      | rootSentinel => rfl

/-- **Layer data over a fixed raw incidence carrier and a fixed layer
interval is exactly three functions.**

The single-layer hypothesis used by the bounded finite-code pipeline is not
needed: pinning the interval is enough. -/
def layerDataWithBoundsEquiv (raw : RawIncidence) (bounds : LayerBounds) :
    LayerDataWithBounds raw bounds ≃
      (raw.Atom → AtomLayer bounds) × (raw.Line → AtomLayer bounds) ×
        (raw.Line → FinishLayer bounds) where
  toFun layers :=
    layers.2 ▸ (layers.1.atomLayer, layers.1.startLayer, layers.1.finishLayer)
  invFun code := ⟨⟨bounds, code.1, code.2.1, code.2.2⟩, rfl⟩
  left_inv := by rintro ⟨⟨b, a, s, f⟩, rfl⟩; rfl
  right_inv := by rintro ⟨a, s, f⟩; rfl

/-- **Layer data over a fixed raw incidence carrier and a fixed layer
interval is finite.** -/
theorem layerDataWithBounds_finite (raw : RawIncidence)
    (bounds : LayerBounds) : Finite (LayerDataWithBounds raw bounds) := by
  classical
  letI : Fintype raw.Atom := Fintype.ofFinite _
  letI : Fintype raw.Line := Fintype.ofFinite _
  exact Finite.of_equiv _ (layerDataWithBoundsEquiv raw bounds).symm

end Boltzmann.HardSphere
