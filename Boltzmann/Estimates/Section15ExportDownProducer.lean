module

public import Boltzmann.Estimates.Section15QuantitativeTreeDownProducer
public import Boltzmann.Estimates.Section15ExportDownSeparated
public import Boltzmann.Estimates.Section92ActualOBornEmptyEnds

/-!
# Section 15 DOWN exports: the DOWN branch output with the per-leaf facts

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, Case 2 ("first cut `Mℓ` as free, then cut it using
Proposition 15.1, then cut `M<ℓ` using DOWN"), with Proposition 15.1 and (15.1)
(printed p. 177), Proposition 15.10(2) (printed p. 185: "all {33B} molecules are
good") and the lower gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

The generic DOWN producer `DownProducer` builds its word from the trees chosen
in Proposition 15.1's conclusion `Section15NativeCellGain`. Its twin
`DownExport` builds the SAME word from the trees chosen in the stronger
conclusion `Section15NativeCellGainStrong` (a choice from the strong conclusion
is needed: the forgotten conclusion is a different proposition, whose chosen
tree need not be strong). The proofs of the legality, leaf count,
classification, once-gain ledger and (15.5) are those of `DownProducer`. Two
facts are added on every leaf:

* `separated`: every `{33B}` component of the final molecule is separated
  (`SeparatedAt`) at every point of the leaf's support restriction: the legacy
  top block by `legacyLeaves_separated`, and the DOWN pieces `{2}`, `{3}`,
  `{4}`, `{33A}` have no `{33B}` component;
* `traces`: no deletion prefix splices an empty end; the word deletes nothing.

Nonclaims: the strong native conclusion is a premise here; the actual DOWN
branch is assembled in `Section15ExportDownStatement`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

noncomputable section
attribute [local instance] Classical.propDecidable

namespace DownExport

variable {S : InitialGainMolecule} {d : ℕ} {epsilon : ℝ} {N : MoleculeData}
  (base : BaseCorrespondence N S.molecule.data.incidence (TopMolecule.topAtoms S.molecule.data))
  (hN : N.WellFormed) (hC : N.IsCMolecule) (hfull : S.molecule.data.IsFull)
  (o : N.incidence.BondOrientationWellFormed)
  (hgain : ∀ P : N.incidence.Section15CombinedProfile o,
    Section15NativeCellGainStrong N d epsilon (coreSupport o epsilon P))

/-- The inventory of Proposition 15.1 on one profile cell, chosen with the
full (9.23) gaps. -/
def gainInventory (P : N.incidence.Section15CombinedProfile o) :
    Section15QualifiedNativeInventory N d :=
  Classical.choose (hgain P)

/-- The native cutting tree of Proposition 15.1 on one profile cell, chosen with
the full (9.23) gaps. -/
def gainTree (P : N.incidence.Section15CombinedProfile o) :
    Section15NativeCutTree N.incidence d ⟨N, id⟩ :=
  Classical.choose (Classical.choose_spec (hgain P))

/-- **The DOWN word of the class**, with the strong native tree of each profile. -/
abbrev word (run : S.molecule.data.incidence.proposition1217Run) : Word S d :=
  DownWord.downWord base hN hC (coreProfile base hfull o epsilon)
    (measurableSet_coreProfile_fiber base hfull o epsilon) (gainTree o hgain) run

variable (run : S.molecule.data.incidence.proposition1217Run)
  (hT : (TopMolecule.topAtoms S.molecule.data).Nonempty)
  (hNne : (Finset.univ : Finset N.incidence.Atom) ≠ ∅)
  (hstart : run.start = S.molecule.data.belowTopAtoms) (hremaining : run.remaining = ∅)

/-- The support restriction of a leaf of profile `P` is read into the native
support of `P`. -/
theorem support_read {family : Family} (input : QualifiedSourceInput S family d epsilon)
    (leaf : Leaf (word base hN hC hfull o hgain run)) (P : N.incidence.Section15CombinedProfile o)
    (hcell : ∀ x ∈ OperationTree.P818.Branch.cells leaf.2,
      coreProfile base hfull o epsilon x = P) :
    ∀ z ∈ (goodnessContext input (word base hN hC hfull o hgain run) leaf).restriction,
      base.reader z ∈ coreSupport o epsilon P := by
  intro z hz
  obtain ⟨x, hxs, hxc, rfl⟩ := DownWord.downWord_mem_restriction base hN hC _ _ _ run input leaf hz
  have h := coreReader_mem_coreSupport base hfull o epsilon input hxs
  rw [hcell x hxc] at h
  exact h

include hT hNne hstart hremaining

/-- **Every leaf is classified** (corrected Definition 9.4). -/
theorem classified {family : Family} (input : QualifiedSourceInput S family d epsilon)
    (hlinks : IsEmpty N.incidence.Link)
    (hshift : ∃ c : ℕ, ∀ a,
      (S.molecule.data.layers.atomLayer (base.atomOf a)).1 = (N.layers.atomLayer a).1 + c)
    (hshapes : ∀ X ∈ stepPieces S.molecule.data.incidence run.steps, AllowedShape X)
    (leaf : Leaf (word base hN hC hfull o hgain run)) :
    Classified input (word base hN hC hfull o hgain run) leaf := by
  obtain ⟨P, hout, hcell⟩ :=
    DownWord.downWord_leaf_output base hN hC _ _ _ run hT hNne hstart hremaining leaf
  obtain ⟨hleaves, hnoEmpty, hclass, -, -⟩ := Classical.choose_spec (Classical.choose_spec (hgain P))
  have hout' : Proposition97Blueprint.outputMolecule (word base hN hC hfull o hgain run) leaf =
      DownWord.topLeaves base hN hC (gainTree o hgain P) ++
        stepPieces S.molecule.data.incidence run.steps := hout
  rw [qualified_classified_iff_listClassified, hout']
  exact listClassified_append _ _
    (legacyLeaves_listClassified base hN hC S.molecule.wellFormed input.full (gainTree o hgain P)
      (gainInventory o hgain P) hleaves hnoEmpty _ _ (coreSupport o epsilon P)
      (support_read base hN hC hfull o hgain run input leaf P hcell) hlinks hshift hclass)
    hshapes

/-- **(15.5) on every leaf.** -/
theorem estimate {family : Family} (input : QualifiedSourceInput S family d epsilon)
    (hlinks : IsEmpty N.incidence.Link)
    (hshift : ∃ c : ℕ, ∀ a,
      (S.molecule.data.layers.atomLayer (base.atomOf a)).1 = (N.layers.atomLayer a).1 + c)
    (hfour : GoodnessContext.fourCount (stepPieces S.molecule.data.incidence run.steps) =
      run.fourCount)
    (hcount : run.fourCount + GoodnessContext.emptyEndCount S.molecule.data.incidence +
      S.molecule.data.rootLinesMeetingTop.card ≤ S.molecule.data.layers.rootLineNumber)
    (leaf : Leaf (word base hN hC hfull o hgain run)) :
    RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa S : ℝ) ≤
      ledger input (word base hN hC hfull o hgain run) leaf := by
  obtain ⟨P, hout, hcell⟩ :=
    DownWord.downWord_leaf_output base hN hC _ _ _ run hT hNne hstart hremaining leaf
  obtain ⟨hleaves, hnoEmpty, -, hineq, -⟩ := Classical.choose_spec (Classical.choose_spec (hgain P))
  have hout' : Proposition97Blueprint.outputMolecule (word base hN hC hfull o hgain run) leaf =
      DownWord.topLeaves base hN hC (gainTree o hgain P) ++
        stepPieces S.molecule.data.incidence run.steps := hout
  have hgood : section15QualifiedNativeGoodCount epsilon (coreSupport o epsilon P)
      (gainInventory o hgain P) ≤ goodCount input (word base hN hC hfull o hgain run) leaf := by
    rw [qualified_goodCount_eq, hout']
    calc section15QualifiedNativeGoodCount epsilon (coreSupport o epsilon P)
          (gainInventory o hgain P)
        ≤ goodPositionCount (inheritedGain (word base hN hC hfull o hgain run) leaf)
            (goodnessContext input (word base hN hC hfull o hgain run) leaf)
            (DownWord.topLeaves base hN hC (gainTree o hgain P)) :=
          nativeGoodCount_le base hN hC S.molecule.wellFormed input.full (gainTree o hgain P)
            (gainInventory o hgain P) hleaves hnoEmpty _ _ (coreSupport o epsilon P)
            (support_read base hN hC hfull o hgain run input leaf P hcell) hlinks hshift
      _ ≤ _ := goodPositionCount_le_append _ _ _ _
      _ ≤ _ := Nat.le_add_right _ _
  have hbad : badCount (word base hN hC hfull o hgain run) leaf ≤
      section15QualifiedNativeBadCount (gainInventory o hgain P) + run.fourCount +
        GoodnessContext.emptyEndCount S.molecule.data.incidence := by
    change @GoodnessContext.fourCount S.molecule.data.incidence
        (Proposition97Blueprint.outputMolecule (word base hN hC hfull o hgain run) leaf) +
      GoodnessContext.emptyEndCount S.molecule.data.incidence ≤ _
    rw [hout', fourCount_append, hfour]
    have hnative := fourCount_le_nativeBadCount base hN hC S.molecule.wellFormed input.full
      (gainTree o hgain P) (gainInventory o hgain P) hleaves
    exact Nat.add_le_add_right (Nat.add_le_add_right hnative _) _
  have key := down_ledger_arith (upsilon := RawIncidence.upsilon d)
    (by have := input.dimension; omega) (RawIncidence.upsilon_pos d).le hgood hbad hcount hineq
  rw [truncationTopKappa_eq]
  unfold ledger
  rw [rootCard_eq_rootLineNumber]
  exact key

/-- **The full (9.23) gaps on every leaf**: every `{33B}` component of the final
molecule of a leaf is separated at every point of the leaf's support
restriction. The legacy top block is separated by `legacyLeaves_separated`; the
DOWN pieces have no `{33B}` component. -/
theorem separated {family : Family} (input : QualifiedSourceInput S family d epsilon)
    (hshapes : ∀ X ∈ stepPieces S.molecule.data.incidence run.steps, AllowedShape X)
    (leaf : Leaf (word base hN hC hfull o hgain run)) :
    ∀ state ∈ (goodnessContext input (word base hN hC hfull o hgain run) leaf).restriction,
      ∀ X ∈ outputMolecule (word base hN hC hfull o hgain run) leaf, X.IsThirtyThreeB →
        ∀ x y, X.atoms = {x, y} →
          SeparatedAt ((word base hN hC hfull o hgain run).target leaf.1).incidence d epsilon
            x y state := by
  obtain ⟨P, hout, hcell⟩ :=
    DownWord.downWord_leaf_output base hN hC _ _ _ run hT hNne hstart hremaining leaf
  obtain ⟨-, -, -, -, hstrong⟩ := Classical.choose_spec (Classical.choose_spec (hgain P))
  have hout' : Proposition97Blueprint.outputMolecule (word base hN hC hfull o hgain run) leaf =
      DownWord.topLeaves base hN hC (gainTree o hgain P) ++
        stepPieces S.molecule.data.incidence run.steps := hout
  intro state hstate X hX shape x y carrier
  have hX' : X ∈ DownWord.topLeaves base hN hC (gainTree o hgain P) ++
      stepPieces S.molecule.data.incidence run.steps := by
    rw [← hout']
    exact hX
  rcases List.mem_append.mp hX' with top | down
  · exact legacyLeaves_separated base hN hC S.molecule.wellFormed hfull (gainTree o hgain P)
      (coreSupport o epsilon P) hstrong _
      (support_read base hN hC hfull o hgain run input leaf P hcell) X top shape x y carrier
      state hstate
  · exact (allowedShape_not_thirtyThreeB (hshapes X down) shape).elim

omit hT hNne hstart hremaining in
/-- No deletion prefix of the DOWN word splices an empty end: the word deletes
nothing. -/
theorem traces (leaf : Leaf (word base hN hC hfull o hgain run)) :
    ((word base hN hC hfull o hgain run).trace leaf.1).SplicesNoEmptyEnd :=
  ODeletionPrefix.splicesNoEmptyEnd_done S.molecule.data S.molecule.wellFormed

omit hT hNne hstart hremaining in
/-- **The leaf count**: one leaf per profile, at most `(2^82)^{|S|}`. -/
theorem leafCount (constants : Constants) (caseBaseLarge : (2 : ℝ) ^ 82 ≤ constants.caseBase)
    (logOne : 1 ≤ |Real.log epsilon|) :
    LeafCountBound constants epsilon (word base hN hC hfull o hgain run) := by
  unfold LeafCountBound
  rw [DownWord.downWord_card_leaf]
  have hprof : Fintype.card (N.incidence.Section15CombinedProfile o) ≤
      (2 ^ 82 : ℕ) ^ Fintype.card N.incidence.Atom :=
    N.incidence.section15CombinedProfile_card_le o hN.atomsHaveTwoTopPorts
      hN.atomsHaveTwoBottomPorts
  have hatoms : Fintype.card N.incidence.Atom ≤ S.molecule.data.incidence.atomCount := by
    have h := Fintype.card_le_of_injective base.atomOf base.atomOf_injective
    simp only [Identity.card] at h ⊢
    exact h
  have hcast : (Fintype.card (N.incidence.Section15CombinedProfile o) : ℝ) ≤
      constants.caseBase ^ S.molecule.data.incidence.atomCount := by
    calc (Fintype.card (N.incidence.Section15CombinedProfile o) : ℝ)
        ≤ (((2 ^ 82 : ℕ) ^ Fintype.card N.incidence.Atom : ℕ) : ℝ) := by exact_mod_cast hprof
      _ = ((2 : ℝ) ^ 82) ^ Fintype.card N.incidence.Atom := by push_cast; ring
      _ ≤ ((2 : ℝ) ^ 82) ^ S.molecule.data.incidence.atomCount :=
          pow_le_pow_right₀ (by norm_num) hatoms
      _ ≤ constants.caseBase ^ S.molecule.data.incidence.atomCount :=
          pow_le_pow_left₀ (by positivity) caseBaseLarge _
  have hrpow : 1 ≤ Real.rpow |Real.log epsilon|
      (constants.cStar * (1 + (truncationLowerRho S : ℝ) + (truncationTopKappa S : ℝ))) :=
    Real.one_le_rpow logOne (mul_nonneg (le_trans zero_le_one constants.cStar_one)
      (by positivity))
  have hbase : 0 ≤ constants.caseBase ^ S.molecule.data.incidence.atomCount :=
    pow_nonneg (le_trans zero_le_one constants.caseBase_one) _
  calc (Fintype.card (N.incidence.Section15CombinedProfile o) : ℝ)
      ≤ constants.caseBase ^ S.molecule.data.incidence.atomCount := hcast
    _ = constants.caseBase ^ S.molecule.data.incidence.atomCount * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hrpow hbase

omit hT hNne hstart hremaining in
/-- **The DOWN branch output** of the generic producer. -/
def branchOutput (constants : Constants) {family : Family}
    (input : QualifiedSourceInput S family d epsilon)
    (hT : (TopMolecule.topAtoms S.molecule.data).Nonempty)
    (hNne : (Finset.univ : Finset N.incidence.Atom) ≠ ∅)
    (hstart : run.start = S.molecule.data.belowTopAtoms) (hremaining : run.remaining = ∅)
    (hlinks : IsEmpty N.incidence.Link)
    (hshift : ∃ c : ℕ, ∀ a,
      (S.molecule.data.layers.atomLayer (base.atomOf a)).1 = (N.layers.atomLayer a).1 + c)
    (hshapes : ∀ X ∈ stepPieces S.molecule.data.incidence run.steps, AllowedShape X)
    (hfour : GoodnessContext.fourCount (stepPieces S.molecule.data.incidence run.steps) =
      run.fourCount)
    (hcount : run.fourCount + GoodnessContext.emptyEndCount S.molecule.data.incidence +
      S.molecule.data.rootLinesMeetingTop.card ≤ S.molecule.data.layers.rootLineNumber)
    (caseBaseLarge : (2 : ℝ) ^ 82 ≤ constants.caseBase) (logOne : 1 ≤ |Real.log epsilon|) :
    BranchOutput constants input
      (RawIncidence.upsilon d / 2 + ((d : ℝ) - 1) * (truncationTopKappa S : ℝ)) where
  word := word base hN hC hfull o hgain run
  legal := DownWord.downWord_legal base hN hC _ _ _ run hT hNne hstart hremaining
  leafCount := leafCount base hN hC hfull o hgain run constants caseBaseLarge logOne
  classified := classified base hN hC hfull o hgain run hT hNne hstart hremaining input hlinks
    hshift hshapes
  paidOnce := DownWord.downWord_paidOnce base hN hC _ _ _ run input hT hNne hstart hremaining
  estimate := estimate base hN hC hfull o hgain run hT hNne hstart hremaining input hlinks hshift
    hfour hcount

end DownExport

end
end Boltzmann.Estimates.Section15QuantitativeTree
