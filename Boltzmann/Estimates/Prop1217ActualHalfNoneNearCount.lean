module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneCloseTally
public import Boltzmann.Estimates.Prop1217ActualEffectiveGoodCount

/-!
# The original source constructs a counted near-pair tally

Select precisely the reached OWN identities with a nonempty supported
first endpoint intact at the prescribed entry and a near physical pair.
The actual source constructs one complete tally serving this whole finite
family. Its true elementary-piece capacity proves the good-count bound;
its Four budget remains the original outside and upper component count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Supported near OWN identities on the unchanged actual native data.
Only the first endpoint is required intact at the specified entry. -/
noncomputable def q1217ActualSupportedNearEdges (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (entry : Finset (generalCutOutputData M.data M.wellFormed A true).incidence.Atom)
    {d : ℕ} (D : M.data.incidence.SplittingData d) :
    Finset (q1217ActualFreeEffectiveEdge M lowest A candidate) :=
  Finset.univ.filter fun edge =>
    let native := (generalCutOutputData M.data M.wellFormed A true).incidence
    let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
    ∃ first second : native.BottomEnd, first ≠ second ∧
      native.edgeForm first.val ≠ .emptyEnd ∧ native.edgeForm second.val ≠ .emptyEnd ∧
      native.SegmentIntact entry first.val ∧
      q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge = Sym2.mk first second ∧
      dist (nativeD.x first.val) (nativeD.x second.val) ≤ nativeD.epsOneMinusUpsilon

/-- Source data construct the actual whole tally and its counted near
family. Both the good-step witnesses and their finite fibers are proved. -/
theorem q1217_actual_half_none_near_count
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU))
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)))
    {d : ℕ} (D : source.data.incidence.SplittingData d)
    (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (reductionOne : ∀ H : Finset source.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset source.data.incidence.Atom, B ⊆ H →
        source.data.incidence.PieceIsThirtyThreeA H B → source.data.incidence.IsGoodPiece H B D) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
      source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
        8 * T.goodCount (q1217_actual_tally_splittingData nativeD T) := by
  intro Y A closed free atoms nativeY view entry nativeD
  obtain ⟨P, tail, middle, _start, _keep, _four, _terminal, _prefixBudget, _noB, _no44,
    _tailBudget, fullStart, _fullSteps, _exactCost, fullBudget, good⟩ :=
    q1217_actual_half_none_complete_close_tally source lowest regular noTwo full R empty ordered
      sel forestUpper D presentations contact reductionOne
  let T := P.appendTally tail middle
  refine ⟨T, fullStart, fullBudget, ?_⟩
  apply q1217_actual_effective_good_count source lowest A closed candidate nativeD T
  intro edge
  obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair, close⟩ :=
    (Finset.mem_filter.mp edge.property).2
  obtain ⟨sa, member, actualGood, n, hit⟩ :=
    good first second distinct firstNonempty secondNonempty intact close
  obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
  refine ⟨sa, member, actualGood, ?_⟩
  rw [pair]
  rcases Finset.mem_union.mp onSegments with onFirst | onSecond
  · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
  · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩

end Boltzmann.HardSphere
