module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneUniformShapeClose
public import Boltzmann.Estimates.Prop1217ActualHalfNoneNearCount

/-!
# Uniform actual near counts retain the SAME permitted shapes

The constructive prefix and tail supply one actual cutting before every
physical state and OWN candidate. Carry its proved two/three/four/pair-A
shapes together with the original Four budget and near-count estimate;
no independent tally is selected to obtain the shape contract.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- One actual source cutting, independent of the candidate and physical
configuration, supplies all original Four budgets and near-count bounds. -/
theorem q1217_actual_half_none_uniform_shape_near_count
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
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
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)))
    (d : ℕ) (D : source.data.incidence.SplittingData d)
    (presentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (_reductionOne : ∀ H : Finset source.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset source.data.incidence.Atom, B ⊆ H →
        source.data.incidence.PieceIsThirtyThreeA H B → source.data.incidence.IsGoodPiece H B D),
      let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
      (q1217ActualSupportedNearEdges source lowest A closed candidate entry D).card ≤
        8 * T.goodCount (q1217_actual_tally_splittingData nativeD T) := by
  intro Y A closed free atoms nativeY view entry
  obtain ⟨P, tail, middle, _start, _keep, _four, _terminal, _prefixBudget, _noB, _no44,
    _tailBudget, fullStart, _fullSteps, _exactCost, fullBudget, shapes, good⟩ :=
    q1217_actual_half_none_uniform_shape_close_tally source lowest regular noTwo full R empty ordered
      sel forestUpper
  let T := P.appendTally tail middle
  refine ⟨T, fullStart, fullBudget, shapes, ?_⟩
  intro candidate d D presentations contact reductionOne nativeD
  apply q1217_actual_effective_good_count source lowest A closed candidate nativeD T
  intro edge
  obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair, close⟩ :=
    (Finset.mem_filter.mp edge.property).2
  obtain ⟨sa, member, actualGood, n, hit⟩ :=
    good d D presentations contact reductionOne first second distinct firstNonempty secondNonempty intact close
  obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
  refine ⟨sa, member, actualGood, ?_⟩
  rw [pair]
  rcases Finset.mem_union.mp onSegments with onFirst | onSecond
  · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
  · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩

end Boltzmann.HardSphere
