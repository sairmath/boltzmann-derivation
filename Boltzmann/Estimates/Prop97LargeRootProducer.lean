module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97LargeRootWord

/-!
# Proposition 12.3: the large-root producer on qualified actual sources

Locked source: arXiv:2408.07818v3, Proposition 12.3 and its proof (printed
pages 129–131), Proposition 9.7 with estimate (9.51) and its `F^err` variant
"with an extra term `−C*|H|` on the right hand side" (printed pages 84–85),
the `F^err` finale of Section 13 (printed page 169: "we can cut `M` using UP
which leads to `#good ≥ 0` and `#bad ≤ |H|` ... (9.51) is true if
`ρ ≲ C*|H|`"), Remark 10.2 (printed page 96) and the author's initial-gain
correction (`tmp/C1729_AUTHOR_INITIAL_GAIN_CORRECTION.md`).

The contract is GAIN's qualified interface `Prop97QualifiedInterface`
(main, read-only snapshot): a qualified member is a bounded member with
`NoTwoOvSegments` (Proposition 10.4(2)) and, for the regular family,
`AtMostTwoLinksPerEnd` (Proposition 10.4(8)) on the source's own links. These
two qualification clauses are exactly the two explicit structural premises of
`Prop97LargeRootGoods`; no other premise is added.

On every leaf of the large-root word (`Prop97LargeRootWord`), with the
qualified support and the same `target.links`:

* regular family: `badCount ≤ rootCard` and
  `rootCard ≤ 17·(goodCount + (rootCard − badCount))`, hence (9.51) when
  `cTwelve⁻¹ρ ≤ rootCard` and `34·3^{d+1}·cTwelve ≤ cThirteen` (with
  `υ = 3^{−d−1}` and `d ≥ 2`);
* error family: `badCount ≤ rootCard`, hence (9.51) with `−cStar·rootCard`
  when `cTwelve⁻¹ρ ≤ rootCard` and `cTwelve ≤ cStar·cThirteen`, which follows
  from the previous inequality since `cStar ≥ 1`;
* the number of leaves is `2^{#cyclic components} ≤ 2^{|M|} ≤ caseBase^{|M|}`,
  at most the printed budget when `caseBase ≥ 2` and `|log ε| ≥ 1`.

For `Proposition325Parameters`, `|log ε| ≥ 1` is read from the record
(`A_positive` and `A_terminal_spec`), so `ActualLargeRootProducer` holds for
every `epsilonZero`. For arbitrary `Definition320Parameters` and `ε` it is an
explicit hypothesis of the conditional producers. The explicit-root output
differs only by the root count, which `q97_qualified_rootCard_eq` identifies
with `rootCard`.

Nonclaims: the links context of the input (relaxed regular factors or the
error family's admissible factor), the PLUS magnitude, `τ` and the caps are
not used by this combinatorial producer; no integral, rate or small-root case
is asserted, and this is not Proposition 9.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97LargeRoot

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Numerics -/

theorem largeRoot_upsilon_eq (d : ℕ) : upsilon d = ((3 : ℝ) ^ (d + 1))⁻¹ := by
  unfold upsilon
  rw [show (-(d : ℤ) - 1) = -((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- With `cStar ≥ 1`, the regular-family inequality between the constants
implies the error-family one. -/
theorem largeRoot_cTwelve_le_cStar_mul_cThirteen {d : ℕ} {cTwelve cThirteen cStar : ℝ}
    (h12 : 0 < cTwelve) (hstar : 1 ≤ cStar)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * cTwelve ≤ cThirteen) :
    cTwelve ≤ cStar * cThirteen := by
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
  have h13 : 0 < cThirteen := lt_of_lt_of_le (mul_pos (by positivity) h12) hthirteen
  have hA : cTwelve ≤ 34 * (3 : ℝ) ^ (d + 1) * cTwelve := by nlinarith
  have hB : cThirteen ≤ cStar * cThirteen := by nlinarith
  linarith

/-- **(9.51) for the regular family from the corrected count.** -/
theorem largeRoot_nineFiftyOne_regular_of_count {d : ℕ} (hd : 2 ≤ d) {cTwelve cThirteen : ℝ}
    (h12 : 0 < cTwelve) (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * cTwelve ≤ cThirteen)
    {rho g b H : ℕ} (hlarge : cTwelve⁻¹ * (rho : ℝ) ≤ (H : ℝ)) (hb : b ≤ H)
    (hcount : H ≤ 17 * (g + (H - b))) :
    cThirteen⁻¹ * (rho : ℝ) - 0 ≤
      (upsilon d / 2) * (g : ℝ) + ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) := by
  have hTpos : (0 : ℝ) < (3 : ℝ) ^ (d + 1) := by positivity
  have hu : upsilon d = ((3 : ℝ) ^ (d + 1))⁻¹ := largeRoot_upsilon_eq d
  have hupos : 0 < upsilon d := upsilon_pos d
  have hule : upsilon d ≤ 1 := by
    rw [hu]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hν : ((H - b : ℕ) : ℝ) = (H : ℝ) - (b : ℝ) := Nat.cast_sub hb
  have hνpos : (0 : ℝ) ≤ (H : ℝ) - (b : ℝ) := by
    rw [← hν]
    exact Nat.cast_nonneg _
  have hcountR : (H : ℝ) ≤ 17 * ((g : ℝ) + ((H : ℝ) - (b : ℝ))) := by
    rw [← hν]
    exact_mod_cast hcount
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrhopos : (0 : ℝ) ≤ (rho : ℝ) := Nat.cast_nonneg rho
  have hu34 : (0 : ℝ) ≤ upsilon d / 34 := div_nonneg hupos.le (by norm_num)
  -- `cThirteen⁻¹ ≤ (34·3^{d+1}·cTwelve)⁻¹ = (υ/34)·cTwelve⁻¹`
  have hden : 0 < 34 * (3 : ℝ) ^ (d + 1) * cTwelve := mul_pos (mul_pos (by norm_num) hTpos) h12
  have hinv : cThirteen⁻¹ ≤ (34 * (3 : ℝ) ^ (d + 1) * cTwelve)⁻¹ := inv_anti₀ hden hthirteen
  have hsplit : (34 * (3 : ℝ) ^ (d + 1) * cTwelve)⁻¹ = (upsilon d / 34) * cTwelve⁻¹ := by
    rw [hu]
    ring
  have step1 : cThirteen⁻¹ * (rho : ℝ) ≤ (upsilon d / 34) * (cTwelve⁻¹ * (rho : ℝ)) := by
    calc cThirteen⁻¹ * (rho : ℝ) ≤ (34 * (3 : ℝ) ^ (d + 1) * cTwelve)⁻¹ * (rho : ℝ) :=
          mul_le_mul_of_nonneg_right hinv hrhopos
      _ = (upsilon d / 34) * (cTwelve⁻¹ * (rho : ℝ)) := by rw [hsplit]; ring
  have step2 : (upsilon d / 34) * (cTwelve⁻¹ * (rho : ℝ)) ≤ (upsilon d / 34) * (H : ℝ) :=
    mul_le_mul_of_nonneg_left hlarge hu34
  have step3 : (upsilon d / 34) * (H : ℝ) ≤
      (upsilon d / 34) * (17 * ((g : ℝ) + ((H : ℝ) - (b : ℝ)))) :=
    mul_le_mul_of_nonneg_left hcountR hu34
  have step4 : (upsilon d / 2) * ((H : ℝ) - (b : ℝ)) ≤ ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hνpos
  linarith

/-- **(9.51) with `−cStar·|H|` for the error family from `ν ≥ 0`.** -/
theorem largeRoot_nineFiftyOne_error_of_count {d : ℕ} (hd : 2 ≤ d)
    {cTwelve cThirteen cStar : ℝ} (h12 : 0 < cTwelve) (h13 : 0 < cThirteen)
    (hstar : cTwelve ≤ cStar * cThirteen) {rho g b H : ℕ}
    (hlarge : cTwelve⁻¹ * (rho : ℝ) ≤ (H : ℝ)) (hb : b ≤ H) :
    cThirteen⁻¹ * (rho : ℝ) - cStar * (H : ℝ) ≤
      (upsilon d / 2) * (g : ℝ) + ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) := by
  have hupos : 0 < upsilon d := upsilon_pos d
  have hbR : (b : ℝ) ≤ (H : ℝ) := by exact_mod_cast hb
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hgpos : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have hHpos : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hrho : (rho : ℝ) ≤ cTwelve * (H : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlarge h12.le
    rwa [← mul_assoc, mul_inv_cancel₀ h12.ne', one_mul] at h
  have hlhs : cThirteen⁻¹ * (rho : ℝ) ≤ cStar * (H : ℝ) := by
    calc cThirteen⁻¹ * (rho : ℝ) ≤ cThirteen⁻¹ * (cTwelve * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hrho (inv_nonneg.mpr h13.le)
      _ ≤ cThirteen⁻¹ * ((cStar * cThirteen) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstar hHpos)
            (inv_nonneg.mpr h13.le)
      _ = cStar * (H : ℝ) := by
          rw [show cThirteen⁻¹ * ((cStar * cThirteen) * (H : ℝ)) =
              cStar * (H : ℝ) * (cThirteen⁻¹ * cThirteen) by ring,
            inv_mul_cancel₀ h13.ne', mul_one]
  have hrhs : 0 ≤ (upsilon d / 2) * (g : ℝ) + ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) := by
    have h1 : 0 ≤ (upsilon d / 2) * (g : ℝ) := mul_nonneg (by positivity) hgpos
    have h2 : 0 ≤ ((d : ℝ) - 1) * ((H : ℝ) - (b : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- **The leaf budget.** `2^Y ≤ 2^m ≤ caseBase^m ≤ caseBase^m·|log ε|^{cStar·ρ}`
when `caseBase ≥ 2`, `Y ≤ m` and `|log ε| ≥ 1`. -/
theorem largeRoot_leafCount_real {caseBase cStar : ℝ} (hbase : 2 ≤ caseBase)
    (hstar : 0 ≤ cStar) {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|) {card Y m : ℕ}
    (hcard : card ≤ 2 ^ Y) (hY : Y ≤ m) (rho : ℕ) :
    (card : ℝ) ≤ caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) := by
  have h1 : (card : ℝ) ≤ (2 : ℝ) ^ Y := by exact_mod_cast hcard
  have h2 : (2 : ℝ) ^ Y ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hY
  have h3 : (2 : ℝ) ^ m ≤ caseBase ^ m := pow_le_pow_left₀ (by norm_num) hbase m
  have h4 : caseBase ^ m ≤ caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) :=
    le_mul_of_one_le_right (pow_nonneg (by linarith) m)
      (Real.one_le_rpow hlog (mul_nonneg hstar (Nat.cast_nonneg rho)))
  linarith

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-! ## The leaf's restriction for a qualified input -/

/-- A point of the qualified leaf restriction is the chart image of a point of
the qualified support in the leaf's cell. -/
theorem qualified_mem_restriction (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P))
    {z : Definition94Variables d source.molecule.data.incidence}
    (hz : z ∈ (Proposition97Qualified.goodnessContext input
      (largeRootWord (d := d) input.full epsilon P) leaf).restriction) :
    ∃ x, x ∈ input.support ∧ x ∈ OperationTree.P818.Branch.cells leaf.2 ∧
      z = largeRootChart input.full x := by
  obtain ⟨y, ⟨x, ⟨hxs, hxc⟩, rfl⟩, rfl⟩ := hz
  refine ⟨x, hxs, ?_, ?_⟩
  · have hcell := hxc.2
    rw [Set.mem_preimage, largeRootWord_stageMap] at hcell
    exact hcell
  · rw [largeRootWord_stageMap]
    rfl

/-- **Remark 8.17 on the qualified leaf**, from the regular-contact clause of
the qualified support. -/
theorem qualified_segmentConstant (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    SegmentConstant source.molecule.data.incidence
      (Proposition97Qualified.goodnessContext input
        (largeRootWord (d := d) input.full epsilon P) leaf).restriction := by
  intro z hz e f same
  obtain ⟨x, hxs, -, rfl⟩ := qualified_mem_restriction input P leaf hz
  exact source.molecule.wellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    input.presentations epsilon _ hxs.2 same

/-- Every listed dichotomy is decided on the qualified leaf. -/
theorem qualified_decided (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    ∀ pr ∈ P.pairs,
      (Proposition97Qualified.goodnessContext input
          (largeRootWord (d := d) input.full epsilon P) leaf).PositionsNear pr.1 pr.2 ∨
        (Proposition97Qualified.goodnessContext input
          (largeRootWord (d := d) input.full epsilon P) leaf).PositionsFar pr.1 pr.2 := by
  intro pr hpr
  obtain ⟨j, hj⟩ := largeRootSplitTree_cells d source.molecule.data.incidence epsilon
    (largeRootChart input.full) P.pairs
    (OperationTree.ofCuts source.molecule.data.incidence _
      (source.molecule.data.incidence.upRunCuts P.run.steps) 0) leaf.2 pr hpr
  obtain ⟨j, bound⟩ := j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · left
    intro z hz
    obtain ⟨x, -, hxc, rfl⟩ := qualified_mem_restriction input P leaf hz
    exact hj hxc
  · right
    intro z hz
    obtain ⟨x, -, hxc, rfl⟩ := qualified_mem_restriction input P leaf hz
    exact le_of_lt (hj hxc)

/-! ## The qualified counts on a leaf -/

/-- The qualified output molecule is the list of UP pieces. -/
theorem qualified_outputMolecule (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) hfull epsilon P)) :
    Proposition97Qualified.outputMolecule (largeRootWord (d := d) hfull epsilon P) leaf =
      source.molecule.data.incidence.upRunPieces P.run.steps :=
  largeRootWord_outputMolecule hfull P leaf

/-- The qualified inherited gain set is the source's own. -/
theorem qualified_inheritedGain (hfull : source.molecule.data.IsFull)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) hfull epsilon P)) :
    Proposition97Qualified.inheritedGain (largeRootWord (d := d) hfull epsilon P) leaf =
      source.gain :=
  largeRootWord_inheritedGain hfull P leaf

theorem qualified_goodComponentCount (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Proposition97Qualified.goodComponentCount input
        (largeRootWord (d := d) input.full epsilon P) leaf =
      (source.molecule.data.largeRootGoodIndices source.gain
        (Proposition97Qualified.goodnessContext input
          (largeRootWord (d := d) input.full epsilon P) leaf)
        (source.molecule.data.incidence.upRunPieces P.run.steps)).card := by
  classical
  unfold Proposition97Qualified.goodComponentCount
  rw [qualified_outputMolecule input.full P leaf, qualified_inheritedGain input.full P leaf]
  unfold MoleculeData.largeRootGoodIndices
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]
  congr 1
  exact List.filter_congr fun i _ => decide_eq_decide.mpr Iff.rfl

theorem qualified_goodEmptyCount (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Proposition97Qualified.goodEmptyCount input
        (largeRootWord (d := d) input.full epsilon P) leaf =
      (source.molecule.data.incidence.edgeFinset.filter
        (InitialGainGoodness.Component.IsGoodEmptyEnd source.gain
          (Proposition97Qualified.goodnessContext input
            (largeRootWord (d := d) input.full epsilon P) leaf))).card := by
  unfold Proposition97Qualified.goodEmptyCount
  rw [qualified_inheritedGain input.full P leaf]
  rfl

/-- **Classification on every qualified leaf** (corrected Definition 9.4).
`NoTwoOvSegments` is the qualification clause. -/
theorem qualified_classified (input : QualifiedSourceInput source family d epsilon)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Proposition97Qualified.Classified input (largeRootWord (d := d) input.full epsilon P) leaf := by
  intro i X hX
  rw [qualified_outputMolecule input.full P leaf] at hX ⊢
  rw [qualified_inheritedGain input.full P leaf]
  exact InitialGainGoodness.Component.largeRoot_classified_upRunPieces
    source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.parentAcyclic
    (source.molecule.data.incidence.isRegular_of_isFull input.full)
    source.molecule.wellFormed.atomsHaveTwoTopPorts source.molecule.wellFormed.atomsHaveTwoBottomPorts
    noTwo (source.molecule.data.incidence.largeRoot_noCTopFixedEnd_of_isFull input.full)
    P.run.run source.gain _ i X hX

/-- The original-input carrier used to call GAIN's once-gain ledger. Its link
factor is never read by `GainPaidOnce`, whose statement involves only the
word, the leaf, `d` and `ε`. -/
def qualifiedLedgerInput (input : QualifiedSourceInput source family d epsilon) :
    Proposition97Blueprint.SourceInput source d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := AdmissibleInitialLinkFactor.ofBoundary source.molecule.wellFormed input.labels
    epsilon fun _ => InitialLinkBoundaryConvention.near
  presentations := input.presentations

/-- **The once-only gain ledger on every qualified leaf**, from GAIN's
`gainPaidOnce_of_legal`. -/
theorem qualified_gainPaidOnce (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Proposition97Qualified.GainPaidOnce (epsilon := epsilon)
      (largeRootWord (d := d) input.full epsilon P) leaf :=
  Proposition97Blueprint.gainPaidOnce_of_legal (qualifiedLedgerInput input) _ leaf
    (largeRootWord_legal input.full P leaf)

/-- **Proposition 12.3 on every qualified leaf, regular class.** -/
theorem qualified_regular_count (source : InitialGainMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters) {family : Family} {d : ℕ}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (eight : source.molecule.data.AtMostTwoLinksPerEnd)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Proposition97Qualified.badCount (largeRootWord (d := d) input.full epsilon P) leaf ≤
        Proposition97Qualified.rootCard source ∧
      Proposition97Qualified.rootCard source ≤
        17 * (Proposition97Qualified.goodCount input
            (largeRootWord (d := d) input.full epsilon P) leaf +
          (Proposition97Qualified.rootCard source -
            Proposition97Qualified.badCount (largeRootWord (d := d) input.full epsilon P) leaf)) := by
  have hloop := source.molecule.data.largeRoot_linksLoopless_of_forest source.molecule.wellFormed
    member.2.2.2.2.2.1.2
  have h109g := source.largeRoot_nineTop_of_exactF member
  obtain ⟨h1, h2⟩ := source.molecule.data.largeRoot_count source.molecule.wellFormed
    member.2.2.2.2.1 member.2.2.1 input.full noTwo eight hloop source.gain h109g P
    (Proposition97Qualified.goodnessContext input (largeRootWord (d := d) input.full epsilon P) leaf)
    rfl (qualified_segmentConstant input P leaf) (qualified_decided input P leaf)
  have eb : Proposition97Qualified.badCount (largeRootWord (d := d) input.full epsilon P) leaf =
      GoodnessContext.fourCount (source.molecule.data.incidence.upRunPieces P.run.steps) +
        GoodnessContext.emptyEndCount source.molecule.data.incidence :=
    largeRootWord_badCount input.full P leaf
  have er : Proposition97Qualified.rootCard source = source.molecule.data.layers.rootLineNumber :=
    largeRoot_rootCard_eq source
  rw [eb, er]
  unfold Proposition97Qualified.goodCount
  rw [qualified_goodComponentCount, qualified_goodEmptyCount]
  exact ⟨h1, h2⟩

/-- **Part 1 of Proposition 12.3 on every qualified leaf, error class.** -/
theorem qualified_error_count (source : InitialGainMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFErrorRepresentative parameters) {family : Family} {d : ℕ}
    {epsilon : ℝ} (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed)
    (leaf : Leaf (largeRootWord (d := d) input.full epsilon P)) :
    Proposition97Qualified.badCount (largeRootWord (d := d) input.full epsilon P) leaf ≤
      Proposition97Qualified.rootCard source := by
  have eb : Proposition97Qualified.badCount (largeRootWord (d := d) input.full epsilon P) leaf =
      GoodnessContext.fourCount (source.molecule.data.incidence.upRunPieces P.run.steps) +
        GoodnessContext.emptyEndCount source.molecule.data.incidence :=
    largeRootWord_badCount input.full P leaf
  have er : Proposition97Qualified.rootCard source = source.molecule.data.layers.rootLineNumber :=
    largeRoot_rootCard_eq source
  rw [eb, er]
  exact source.molecule.data.largeRoot_four_add_emptyEnd_le source.molecule.wellFormed
    member.2.2.2.2.2.1 member.2.2.1 input.full P.run

/-! ## The outputs -/

/-- The leaf budget of the large-root word. -/
theorem qualified_leafCount (constants : Constants) (hbase : 2 ≤ constants.caseBase)
    (hlog : 1 ≤ |Real.log epsilon|) (input : QualifiedSourceInput source family d epsilon)
    (P : source.molecule.data.LargeRootPlan source.molecule.wellFormed.linePathWellFormed) :
    (Fintype.card (Leaf (largeRootWord (d := d) input.full epsilon P)) : ℝ) ≤
      constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ)) :=
  largeRoot_leafCount_real hbase (le_trans zero_le_one constants.cStar_one) hlog
    (largeRootWord_card_leaf input.full P).le
    (source.molecule.data.largeRootPlan_pairs_length_le_atomCount P) _

/-- **The large-root output on a qualified source** for arbitrary class
parameters. The constants satisfy `caseBase ≥ 2` and
`34·3^{d+1}·cTwelve ≤ cThirteen`; `|log ε| ≥ 1` is an explicit hypothesis. -/
theorem largeRoot_output (constants : CombinationConstants) {d : ℕ}
    (hbase : 2 ≤ constants.caseBase)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {source : InitialGainMolecule} (member : QualifiedMember parameters family source)
    (hlarge : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ))
    {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|)
    (input : QualifiedSourceInput source family d epsilon) :
    Nonempty (Output constants.toConstants input) := by
  obtain ⟨bounded, qual⟩ := member
  obtain ⟨P⟩ := source.molecule.data.largeRootPlan_nonempty source.molecule.wellFormed input.full
    qual.noTwoOvSegments
  cases family with
  | regular =>
      have hF : source.ExactIsFRepresentative parameters := bounded
      have hlinks : RegularLinkQualification source := qual.regularLinks
      exact ⟨{
        word := largeRootWord (d := d) input.full epsilon P
        legal := fun leaf => largeRootWord_legal input.full P leaf
        leafCount := qualified_leafCount constants.toConstants hbase hlog input P
        classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
        paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
        estimate := fun leaf => by
          obtain ⟨hb, hcount⟩ := qualified_regular_count source hF input qual.noTwoOvSegments
            hlinks.atMostTwo P leaf
          exact largeRoot_nineFiftyOne_regular_of_count input.dimension constants.cTwelve_pos
            hthirteen hlarge hb hcount }⟩
  | error =>
      have hE : source.ExactIsFErrorRepresentative parameters := bounded.1
      have hstar := largeRoot_cTwelve_le_cStar_mul_cThirteen constants.cTwelve_pos
        constants.cStar_one hthirteen
      exact ⟨{
        word := largeRootWord (d := d) input.full epsilon P
        legal := fun leaf => largeRootWord_legal input.full P leaf
        leafCount := qualified_leafCount constants.toConstants hbase hlog input P
        classified := fun leaf => qualified_classified input qual.noTwoOvSegments P leaf
        paidOnce := fun leaf => qualified_gainPaidOnce input P leaf
        estimate := fun leaf => by
          have hb := qualified_error_count source hE input P leaf
          exact largeRoot_nineFiftyOne_error_of_count input.dimension constants.cTwelve_pos
            constants.cThirteen_pos hstar hlarge hb }⟩

/-! ## The producers -/

/-- **The large-root part of `ConditionalClassProducer`**, for arbitrary class
parameters, under `caseBase ≥ 2`, `34·3^{d+1}·cTwelve ≤ cThirteen` and
`|log ε| ≥ 1`. -/
theorem largeRoot_conditionalClassProducer (constants : CombinationConstants) {d : ℕ}
    (hbase : 2 ≤ constants.caseBase)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (parameters : MoleculeData.Definition320Parameters) {epsilon : ℝ}
    (hlog : 1 ≤ |Real.log epsilon|) :
    ∀ family : Family, ∀ source : InitialGainMolecule,
      QualifiedMember parameters family source →
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ) →
          ∀ input : QualifiedSourceInput source family d epsilon,
            Nonempty (Output constants.toConstants input) :=
  fun _ _ member hlarge input =>
    largeRoot_output constants hbase hthirteen member hlarge hlog input

/-- **`ActualLargeRootProducer` (corrected Proposition 12.3)** for every
`epsilonZero`, under `caseBase ≥ 2` and `34·3^{d+1}·cTwelve ≤ cThirteen`.
`|log ε| ≥ 1` is read from the actual parameter record. -/
theorem largeRoot_actualLargeRootProducer (d L Gamma : ℕ) (constants : CombinationConstants)
    (hbase : 2 ≤ constants.caseBase)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (epsilonZero : ℝ) :
    Proposition97Qualified.ActualLargeRootProducer d L Gamma constants epsilonZero := by
  intro parameters _ _ _ _ ell family source member hlarge input _
  have hA : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  have hlog : 1 ≤ |Real.log parameters.epsilon| :=
    le_trans hA parameters.A_terminal_cast_le_log
  exact largeRoot_output constants hbase hthirteen member hlarge hlog input

/-- **The explicit-root large-root producer.** `OutputAtRoots` differs from
`Output` only by the root count, which equals `rootCard` for every explicit
root set of the same source (`q97_qualified_rootCard_eq`). -/
theorem largeRoot_conditionalRootSetClassProducer (constants : CombinationConstants) {d : ℕ}
    (hbase : 2 ≤ constants.caseBase)
    (hthirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (parameters : MoleculeData.Definition320Parameters) {epsilon : ℝ}
    (hlog : 1 ≤ |Real.log epsilon|) :
    ∀ family : Family, ∀ source : InitialGainMolecule,
      QualifiedMember parameters family source → ∀ roots : ExplicitRoots source,
        constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (roots.labels.card : ℝ) →
          ∀ input : QualifiedSourceInput source family d epsilon,
            Nonempty (OutputAtRoots constants.toConstants roots input) := by
  intro family source member roots hlarge input
  have hroot := q97_qualified_rootCard_eq roots
  have hlarge' : constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) ≤ (rootCard source : ℝ) := by
    rw [hroot]
    exact hlarge
  obtain ⟨out⟩ := largeRoot_output constants hbase hthirteen member hlarge' hlog input
  have hloss : errorLossAtRoots constants.toConstants family roots =
      errorLoss constants.toConstants family source := by
    cases family <;> simp [errorLossAtRoots, errorLoss, hroot]
  refine ⟨{
    word := out.word
    legal := out.legal
    leafCount := out.leafCount
    classified := out.classified
    paidOnce := out.paidOnce
    estimate := fun leaf => ?_ }⟩
  have hest := out.estimate leaf
  unfold NineFiftyOne at hest
  unfold NineFiftyOneAtRoots
  rw [hloss, ← hroot]
  exact hest

end

end Boltzmann.HardSphere.Proposition97LargeRoot
