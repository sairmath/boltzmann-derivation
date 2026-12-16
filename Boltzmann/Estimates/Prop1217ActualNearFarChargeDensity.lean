module

public import Boltzmann.Estimates.Prop1217ActualReachedChargeDensity
public import Boltzmann.Estimates.Prop1217ActualHalfNoneNearCount
public import Boltzmann.Estimates.Prop1217ActualFreeEffectiveFarPayment
public import Boltzmann.Estimates.Prop1217EndpointPairChargeCount

/-!
# Actual source charges are paid by the counted near and far OWN families

Construct the original injective support charges from the SAME actual
source. Each reached charge constructs its canonical native OWN identity,
and exact physical distance places it either in the supported near family
or the strict-far family. First-endpoint injectivity bounds each OWN fiber
by two. Keep the original next-avoidance and four-recollision losses explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- Derive the actual near/far source density; no endpoint map, count,
phase alignment, native intactness or final gain is supplied as a premise. -/
theorem q1217_actual_near_far_charge_density
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let near := q1217ActualSupportedNearEdges N lowest A closed candidate entry D
    let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let nextAvoidance := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    (q1217HalfNoneRetained sel).card ≤ 2 * (near.card + far.card) + 2 * nextAvoidance + 4 * total ∧
      (lower.rhoThird : ℝ) / 2 ≤ 2 * ((near.card : ℝ) + far.card) + 2 * nextAvoidance + 4 * total := by
  intro lowest Y A closed free atoms nativeY view entry near far nextAvoidance total
  obtain ⟨first, second, injective, actual, nonempty, count, density⟩ :=
    q1217_actual_reached_charge_density M N member trace chosenLayers budget R empty cap ordered
      sel lower absent five candidate
  let chosen := q1217HalfLinkedRetained sel
  let reached : Finset {p // p ∈ chosen} := Finset.univ.filter fun p =>
    N.data.incidence.LineIntersectsAtomSet A (N.data.incidence.lineOfEdge (second p).val)
  let embed := q1217ActualReachedBottomEmbedding N.data N.wellFormed A closed
  let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
  have witnesses (p : {p // p ∈ reached}) :
      ∃ edge : q1217ActualFreeEffectiveEdge N lowest A candidate,
        initialLinkReplacementBottomEndpoints N lowest candidate edge.val = Sym2.mk (first p.val) (second p.val) ∧
        edge ∈ near ∪ far := by
    have retained : p.val.val ∈ q1217HalfNoneRetained sel := (Finset.mem_filter.mp p.val.property).1
    have secondReached := (Finset.mem_filter.mp p.property).2
    let firstReached := q1217_half_supported_line_reaches_band R sel p.val.val retained _ (actual p.val).2.2.2
    let firstNative := embed ⟨first p.val, firstReached⟩
    let secondNative := embed ⟨second p.val, secondReached⟩
    obtain ⟨different, firstNonempty, secondNonempty, intact, _distance, edge, originalPair, nativePair⟩ :=
      q1217_actual_reached_support_pair_geometry N lowest R empty ordered sel candidate p.val.val retained
        (first p.val) (second p.val) (actual p.val).1 (nonempty p.val secondReached)
        (Ne.symm (actual p.val).2.1) (actual p.val).2.2.1 (actual p.val).2.2.2 secondReached D
    refine ⟨edge, originalPair, ?_⟩
    by_cases close : dist (nativeD.x firstNative.val) (nativeD.x secondNative.val) ≤ nativeD.epsOneMinusUpsilon
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstNative, secondNative,
        different, firstNonempty, secondNonempty, intact, nativePair, close⟩
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [nativePair]
      exact lt_of_not_ge close
  choose assigned ends covered using witnesses
  have charges := q1217_endpoint_pair_charge_count
    (fun p : {p // p ∈ reached} => first p.val) (injective.comp Subtype.val_injective)
    (fun edge : q1217ActualFreeEffectiveEdge N lowest A candidate =>
      initialLinkReplacementBottomEndpoints N lowest candidate edge.val)
    assigned (near ∪ far) covered (fun p => by rw [ends p]; exact Sym2.mem_mk_left _ _)
  have pairCount : reached.card ≤ 2 * (near.card + far.card) := by
    have bound := charges.trans (Nat.mul_le_mul_left 2 (Finset.card_union_le near far))
    simpa only [Fintype.card_coe] using bound
  have realCount : (reached.card : ℝ) ≤ 2 * ((near.card : ℝ) + far.card) := by
    exact_mod_cast pairCount
  constructor
  · change (q1217HalfNoneRetained sel).card ≤ reached.card + 2 * nextAvoidance + 4 * total at count
    omega
  · change (lower.rhoThird : ℝ) / 2 ≤ (reached.card : ℝ) + 2 * nextAvoidance + 4 * total at density
    linarith

end Boltzmann.HardSphere
