module

public import Boltzmann.Estimates.Section15QuantitativeTreeDownWord
public import Boltzmann.Estimates.Section15QuantitativeTreeTopCore
public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalClauses
public import Boltzmann.Molecule.Cutting.Section15WordNativeSource
public import Boltzmann.HardSphere.Section15QuantitativeBFKWindow
public import Boltzmann.Molecule.Cutting.Section15QuantitativeGamma

/-!
# Section 15 trees: the DOWN branch producer

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, Case 2:

> "Alternatively, we can also perform the following cutting sequence: first
> cut `Mℓ` as free, then cut it using Proposition 15.1, then cut `M<ℓ` using
> DOWN. By Proposition 15.1 we know (15.1) holds for the components coming
> from `Mℓ` ... By Proposition 12.2, we know that the number of bad molecules
> produced in cutting `M<ℓ` using DOWN, is at most `s − κ` ... (15.5)"

with Proposition 15.1 and (15.1) on printed page 177.

**Generic producer** (`DownProducer`).  For a class molecule `S`, a native
C-molecule `N` with a base correspondence onto the top layer of `S`, no
initial link and a constant layer shift, Proposition 15.1 on every combined
profile cell of `N` (`hgain`, with the native support `coreSupport`), and a
complete DOWN run on `M<ℓ` with its (PL) count, the word `DownWord.downWord`
(profile split, then `Mℓ` cut as free, the legacy cuts of the native tree of
the profile, then DOWN) gives on every leaf:

* `Classified`: the native block by `legacyLeaves_listClassified`, the DOWN
  pieces by their shapes `{2}`, `{3}`, `{4}`, `{33A}`;
* the ledger bound `υ/2 + (d − 1)κ ≤ (υ/2)·#good + (d − 1)(s − #bad)`
  ((15.5)): `#good ≥` the native good count, `#bad ≤` native bad
  `+ #{4}_DOWN + #ee`, `#{4}_DOWN + #ee + κ ≤ s`, and (15.1)
  `υ/2 ≤ (υ/2)·good − d·bad`;
* the leaf count `#profiles ≤ (2^82)^{|N|} ≤ C^{|S|} |log ε|^{C*(1+ρ'+κ)}`
  when `2^82 ≤ C` and `|log ε| ≥ 1`.

**The actual DOWN branch** (`downBranchProducer_of_constants`): for the
actual class `M` with its literal qualifications, `S = M° = removal M`, `N`
the E-word core of `TopCoreProvenance M` (FRONT), the base `coreBase`, the
DOWN run of `M°` (its clauses by ac86's `removal_truncationCountClauses`),
and Proposition 15.1 itself, `section15WordComponent_native_gain`, applied on
each profile cell with the rank window `Γ < ρ(Mℓ) ≤ 2Γ` (the class's
recollision branch and its top clause) and `Γ ≥ section15GammaThreshold d`.
This is exactly `DownBranchProducer d Γ L constants ε₀` of the committed
interface, for every `L` and `ε₀`, under `2^82 ≤ constants.caseBase` only.

Nonclaims: nothing about the artificial-root branch, the selection, the
Section 9.2 rate or Proposition 6.3 is asserted; the provenance is a premise
of `DownBranchProducer` and is not constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## The arithmetic of (15.5) -/

/-- **(15.5) from the counts.**  With `good ≥ nativeGood`,
`bad ≤ nativeBad + four + empty`, `four + empty + κ ≤ s` and (15.1)
`υ/2 ≤ (υ/2)·nativeGood − d·nativeBad`, the ledger is at least
`υ/2 + (d − 1)κ`. -/
theorem down_ledger_arith {upsilon : ℝ} {d good nativeGood nativeBad four empty kappa s bad : ℕ}
    (hd : 1 ≤ d) (hupsilon : 0 ≤ upsilon) (hgood : nativeGood ≤ good)
    (hbad : bad ≤ nativeBad + four + empty) (hdown : four + empty + kappa ≤ s)
    (hgain : upsilon / 2 ≤ upsilon / 2 * (nativeGood : ℝ) - (d : ℝ) * (nativeBad : ℝ)) :
    upsilon / 2 + ((d : ℝ) - 1) * (kappa : ℝ) ≤
      upsilon / 2 * (good : ℝ) + ((d : ℝ) - 1) * ((s : ℝ) - (bad : ℝ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hgood' : (nativeGood : ℝ) ≤ good := by exact_mod_cast hgood
  have hbad' : (bad : ℝ) ≤ nativeBad + four + empty := by exact_mod_cast hbad
  have hdown' : (four : ℝ) + empty + kappa ≤ s := by exact_mod_cast hdown
  have hnb : (0 : ℝ) ≤ nativeBad := Nat.cast_nonneg _
  have h1 : upsilon / 2 * (nativeGood : ℝ) ≤ upsilon / 2 * good :=
    mul_le_mul_of_nonneg_left hgood' (by linarith)
  have h2 : ((d : ℝ) - 1) * ((kappa : ℝ) - nativeBad) ≤ ((d : ℝ) - 1) * ((s : ℝ) - bad) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-! ## Classification of a concatenation -/

/-- A classified block followed by components of allowed shapes is
classified. -/
theorem listClassified_append {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) {first second : data.incidence.CutMolecule}
    (hfirst : ListClassified gain ctx first) (hsecond : ∀ X ∈ second, AllowedShape X) :
    ListClassified gain ctx (first ++ second) := by
  intro i X hX
  by_cases hi : i < first.length
  · rw [List.getElem?_append_left hi] at hX
    rw [List.take_append_of_le_length hi.le]
    exact hfirst i X hX
  · have hmem : X ∈ second := by
      rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hX
      exact List.mem_of_getElem? hX
    exact goodNormalBad_of_allowedShape gain ctx _ (hsecond X hmem)

/-! ## Root number and `κ` -/

/-- GAIN's root number is the number of root lines. -/
theorem rootCard_eq_rootLineNumber (S : InitialGainMolecule) :
    rootCard S = S.molecule.data.layers.rootLineNumber := by
  show (S.molecule.data.layers.linesCrossingAt S.molecule.data.layers.bounds.top).card =
    S.molecule.data.layers.rootLines.card
  rw [LayerData.linesCrossingAt_top_eq_rootLines]

/-- The page-178 `κ` is the number of root lines meeting the top layer. -/
theorem truncationTopKappa_eq (S : InitialGainMolecule) :
    truncationTopKappa S = S.molecule.data.rootLinesMeetingTop.card := by
  unfold truncationTopKappa MoleculeData.rootLinesMeetingTop
  congr 1

/-! ## The generic producer -/

namespace DownProducer

variable {S : InitialGainMolecule} {d : ℕ} {epsilon : ℝ} {N : MoleculeData}
  (base : BaseCorrespondence N S.molecule.data.incidence (TopMolecule.topAtoms S.molecule.data))
  (hN : N.WellFormed) (hC : N.IsCMolecule) (hfull : S.molecule.data.IsFull)
  (o : N.incidence.BondOrientationWellFormed)
  (hgain : ∀ P : N.incidence.Section15CombinedProfile o,
    Section15NativeCellGain N d epsilon (coreSupport o epsilon P))

/-- The inventory of Proposition 15.1 on one profile cell. -/
def gainInventory (P : N.incidence.Section15CombinedProfile o) :
    Section15QualifiedNativeInventory N d :=
  Classical.choose (hgain P)

/-- The native cutting tree of Proposition 15.1 on one profile cell. -/
def gainTree (P : N.incidence.Section15CombinedProfile o) :
    Section15NativeCutTree N.incidence d ⟨N, id⟩ :=
  Classical.choose (Classical.choose_spec (hgain P))

/-- **The DOWN word of the class**, with the native tree of each profile. -/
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
  obtain ⟨hleaves, hnoEmpty, hclass, -⟩ := Classical.choose_spec (Classical.choose_spec (hgain P))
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
  obtain ⟨hleaves, hnoEmpty, -, hineq⟩ := Classical.choose_spec (Classical.choose_spec (hgain P))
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

end DownProducer

/-! ## The actual DOWN branch -/

/-- The class is full when the class without its isolated roots is: the
removed lines carry no port, so no fixed end. -/
theorem source_isFull_of_removal (source : InitialGainMolecule)
    (full : (removal source).molecule.data.IsFull) : source.molecule.data.IsFull := by
  change source.molecule.data.incidence.IsFull
  rw [RawIncidence.isFull_iff_no_fixedEnd]
  intro edge hfixed
  by_cases hiso : IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge)
  · have hcard := source.molecule.wellFormed.linePathWellFormed.nonemptyEndArity edge .fixed hfixed
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
    have hpe := (source.molecule.data.incidence.mem_portsOfEdge edge p).mp hp
    apply IsIsolatedTopRootLine.not_of_atomOnLine (atomOnLine_portEdge p)
    rw [hpe]
    exact hiso
  · obtain ⟨kept, rfl⟩ := removalEdgeOf_surjective source edge hiso
    exact (RawIncidence.isFull_iff_no_fixedEnd _).mp full kept hfixed

namespace TopCoreProvenance

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
  (prov : TopCoreProvenance source d epsilon)

/-- **The recollision number of the core is that of `Mℓ`**: through the core
match and `N₂`. -/
theorem core_recollisionNumber (o : prov.core.incidence.BondOrientationWellFormed) :
    prov.core.incidence.recollisionNumber o Finset.univ =
      source.molecule.data.incidence.recollisionNumber source.molecule.wellFormed.bondOrientation
        (TopMolecule.topAtoms source.molecule.data) :=
  (prov.coreMatch.recollisionNumber_univ o
    (TopMolecule.topMolecule_wellFormed source.molecule.data
      source.molecule.wellFormed).bondOrientation).symm.trans
    (TopMolecule.recollisionNumber_eq source.molecule.data source.molecule.wellFormed _ _)

end TopCoreProvenance

/-- **The DOWN branch producer** (page 178, Case 2, (15.5)): exactly
`DownBranchProducer` of the committed interface, for every `L` and `ε₀`,
when `Γ` is above the Proposition 15.1 threshold `section15GammaThreshold d`
and the case base is at least `2^82`.  Both relations are fixed before `ε`. -/
theorem downBranchProducer_of_constants (d Gamma L : ℕ) (constants : Constants)
    (epsilonZero : ℝ) (gammaLarge : section15GammaThreshold d ≤ Gamma)
    (caseBaseLarge : (2 : ℝ) ^ 82 ≤ constants.caseBase) :
    DownBranchProducer d Gamma L constants epsilonZero := by
  intro parameters _ _ sameGamma _ ell source qualified large links provenance input _
  obtain ⟨prov⟩ := provenance
  have hfullS : source.molecule.data.IsFull := source_isFull_of_removal source input.full
  have hCS : source.molecule.data.incidence.IsCAtomSet
      (TopMolecule.topAtoms source.molecule.data) := qualified.1.top.2.1
  have hN := prov.core_wellFormed
  have hC := prov.core_isCMolecule hCS
  -- the rank window of Proposition 15.1
  have hrank : (Gamma : ℤ) < prov.core.incidence.recollisionNumber hN.bondOrientation
        Finset.univ ∧
      prov.core.incidence.recollisionNumber hN.bondOrientation Finset.univ ≤ 2 * (Gamma : ℤ) := by
    rw [prov.core_recollisionNumber hN.bondOrientation, ← sameGamma]
    refine ⟨large, ?_⟩
    have htop := qualified.1.top.2.2.2.1
    push_cast at htop
    exact htop
  have hgain : ∀ P : prov.core.incidence.Section15CombinedProfile hN.bondOrientation,
      Section15NativeCellGain prov.core d parameters.epsilon
        (coreSupport hN.bondOrientation parameters.epsilon P) := fun P =>
    Section15.section15WordComponent_native_gain prov.certificate prov.regular prov.ell
      prov.ellPositive prov.tau prov.queryBound prov.noTerminal
      Section15.subintervalSubsystemBFKInput prov.component P _
      (coreSupport_subset hN.bondOrientation parameters.epsilon P)
      (coreSupport_ordered hN.bondOrientation parameters.epsilon P) Gamma
      (section15_gammaLarge_of_threshold_le gammaLarge) hrank
  -- the core and the top layer of `M°` have atoms
  have hNne : (Finset.univ : Finset prov.core.incidence.Atom) ≠ ∅ := by
    intro hempty
    have hzero : prov.core.incidence.recollisionNumber hN.bondOrientation Finset.univ = 0 := by
      rw [hempty]
      simp [RawIncidence.recollisionNumber, RawIncidence.bondNumberWithin,
        RawIncidence.bondsWithin, RawIncidence.toy_bondComponentNumber_empty]
    have hpos := hrank.1
    rw [hzero] at hpos
    omega
  have hT : (TopMolecule.topAtoms (removal source).molecule.data).Nonempty := by
    obtain ⟨a, _⟩ := Finset.nonempty_iff_ne_empty.mpr hNne
    exact ⟨_, (prov.coreBase hfullS hCS).atomOf_mem a⟩
  -- DOWN on `M<ℓ` of `M°`
  have clauses := removal_truncationCountClauses source (parameters.fParameters ell)
    qualified.1 (Or.inr large)
  obtain ⟨run, hstart, hremaining, hcount, -, hshapes, hfour⟩ :=
    DownBranch.belowTop_legacyRun_count (removal source).molecule.data
      (removal source).molecule.wellFormed input.full (removal_noTwoOvSegments source links.1) Unit
      (parameters.fParameters ell) (fun layer below => clauses.lowerB layer (clauses.highest ▸ below))
      clauses.lifespans clauses.top
  have logOne : 1 ≤ |Real.log parameters.epsilon| :=
    le_trans (by exact_mod_cast parameters.A_positive parameters.L le_rfl)
      parameters.A_terminal_cast_le_log
  exact ⟨DownProducer.branchOutput (prov.coreBase hfullS hCS) hN hC input.full hN.bondOrientation
    hgain run constants input hT hNne hstart hremaining prov.core_noLinks
    (prov.coreBase_layerShift hfullS hCS) hshapes hfour hcount caseBaseLarge logOne⟩

end
end Boltzmann.Estimates.Section15QuantitativeTree
