module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Boltzmann.Molecule.Core
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sigma

/-!
# Finite codes for bounded raw-incidence carriers

The five carriers of `RawIncidence` are already canonical tagged copies of
`Fin count`.  Fixing all five counts therefore leaves only a finite product
of finite function spaces.  Simultaneous count bounds are then handled by a
finite sigma over those fixed-count codes.

The bounded theorem is the justified replacement for the invalid inference
that a family is finite merely because every individual carrier is finite.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

private def atomKindCode : AtomKind → Fin 2
  | .C => 0
  | .O => 1

private theorem atomKindCode_injective : Function.Injective atomKindCode := by
  intro first second equal
  cases first <;> cases second <;> simp [atomKindCode] at equal ⊢

private def edgeFormCode : EdgeForm → Fin 4
  | .bond => 0
  | .nonemptyEnd .free => 1
  | .nonemptyEnd .fixed => 2
  | .emptyEnd => 3

private theorem edgeFormCode_injective : Function.Injective edgeFormCode := by
  intro first second equal
  cases first with
  | bond =>
      cases second with
      | bond => rfl
      | nonemptyEnd status => cases status <;> simp [edgeFormCode] at equal
      | emptyEnd => simp [edgeFormCode] at equal
  | nonemptyEnd firstStatus =>
      cases second with
      | bond => cases firstStatus <;> simp [edgeFormCode] at equal
      | nonemptyEnd secondStatus =>
          cases firstStatus <;> cases secondStatus <;>
            simp [edgeFormCode] at equal ⊢
      | emptyEnd => cases firstStatus <;> simp [edgeFormCode] at equal
  | emptyEnd =>
      cases second with
      | bond => simp [edgeFormCode] at equal
      | nonemptyEnd status => cases status <;> simp [edgeFormCode] at equal
      | emptyEnd => rfl

private def sideCode : Side → Fin 2
  | .bottom => 0
  | .top => 1

private theorem sideCode_injective : Function.Injective sideCode := by
  intro first second equal
  cases first <;> cases second <;> simp [sideCode] at equal ⊢

/-- The six functional fields of a raw incidence object after all five
canonical carrier counts have been fixed.  `linkCount` has no functional raw
field and is retained only as the fifth fixed count. -/
private abbrev RawIncidenceFixedCountCode
    (atomCount edgeCount portCount lineCount _linkCount : ℕ) :=
  (AtomId atomCount → AtomKind) ×
  (EdgeId edgeCount → EdgeForm) ×
  (PortId portCount → EdgeId edgeCount) ×
  (PortId portCount → AtomId atomCount) ×
  (PortId portCount → Side) ×
  (EdgeId edgeCount → LineId lineCount)

private abbrev RawIncidenceWithFixedCounts
    (atomCount edgeCount portCount lineCount linkCount : ℕ) :=
  {raw : RawIncidence //
    raw.atomCount = atomCount ∧
    raw.edgeCount = edgeCount ∧
    raw.portCount = portCount ∧
    raw.lineCount = lineCount ∧
    raw.linkCount = linkCount}

private def fixedCountsToCode
    {atomCount edgeCount portCount lineCount linkCount : ℕ} :
    RawIncidenceWithFixedCounts
        atomCount edgeCount portCount lineCount linkCount →
      RawIncidenceFixedCountCode
        atomCount edgeCount portCount lineCount linkCount := by
  rintro ⟨raw, hatom, hedge, hport, hline, hlink⟩
  subst hatom
  subst hedge
  subst hport
  subst hline
  subst hlink
  exact ⟨raw.atomKind, raw.edgeForm, raw.portEdge, raw.portAtom,
    raw.portSide, raw.lineOfEdge⟩

private def fixedCountCodeToRaw
    {atomCount edgeCount portCount lineCount linkCount : ℕ} :
    RawIncidenceFixedCountCode
        atomCount edgeCount portCount lineCount linkCount → RawIncidence
  | ⟨atomKind, edgeForm, portEdge, portAtom, portSide, lineOfEdge⟩ =>
      {
        atomCount := atomCount
        edgeCount := edgeCount
        portCount := portCount
        lineCount := lineCount
        linkCount := linkCount
        atomKind := atomKind
        edgeForm := edgeForm
        portEdge := portEdge
        portAtom := portAtom
        portSide := portSide
        lineOfEdge := lineOfEdge
      }

private theorem fixedCountCodeToRaw_toCode
    {atomCount edgeCount portCount lineCount linkCount : ℕ}
    (raw : RawIncidenceWithFixedCounts
      atomCount edgeCount portCount lineCount linkCount) :
    fixedCountCodeToRaw (fixedCountsToCode raw) = raw.1 := by
  rcases raw with ⟨raw, hatom, hedge, hport, hline, hlink⟩
  subst hatom
  subst hedge
  subst hport
  subst hline
  subst hlink
  rfl

private theorem fixedCounts_finite
    (atomCount edgeCount portCount lineCount linkCount : ℕ) :
    Finite (RawIncidenceWithFixedCounts
      atomCount edgeCount portCount lineCount linkCount) := by
  letI : Finite AtomKind :=
    Finite.of_injective atomKindCode atomKindCode_injective
  letI : Finite EdgeForm :=
    Finite.of_injective edgeFormCode edgeFormCode_injective
  letI : Finite Side :=
    Finite.of_injective sideCode sideCode_injective
  letI : Finite (RawIncidenceFixedCountCode
      atomCount edgeCount portCount lineCount linkCount) := inferInstance
  exact Finite.of_injective fixedCountsToCode (by
    intro first second equal
    apply Subtype.ext
    rw [← fixedCountCodeToRaw_toCode first,
      equal, fixedCountCodeToRaw_toCode second])

/-- Raw incidence objects with simultaneous bounds on all five canonical
carrier counts. -/
abbrev RawIncidenceWithBoundedCounts
    (atomBound edgeBound portBound lineBound linkBound : ℕ) :=
  {raw : RawIncidence //
    raw.atomCount ≤ atomBound ∧
    raw.edgeCount ≤ edgeBound ∧
    raw.portCount ≤ portBound ∧
    raw.lineCount ≤ lineBound ∧
    raw.linkCount ≤ linkBound}

/-- Simultaneously bounded canonical RawIncidence carriers form a finite
family, by a finite sigma over their five exact counts. -/
theorem rawIncidenceWithBoundedCounts_finite
    (atomBound edgeBound portBound lineBound linkBound : ℕ) :
    Finite (RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound) := by
  let Code :=
    Σ atomCount : Fin (atomBound + 1),
    Σ edgeCount : Fin (edgeBound + 1),
    Σ portCount : Fin (portBound + 1),
    Σ lineCount : Fin (lineBound + 1),
    Σ linkCount : Fin (linkBound + 1),
      RawIncidenceWithFixedCounts atomCount.1 edgeCount.1 portCount.1
        lineCount.1 linkCount.1
  letI (atomCount : Fin (atomBound + 1))
      (edgeCount : Fin (edgeBound + 1))
      (portCount : Fin (portBound + 1))
      (lineCount : Fin (lineBound + 1))
      (linkCount : Fin (linkBound + 1)) :
      Finite (RawIncidenceWithFixedCounts atomCount.1 edgeCount.1
        portCount.1 lineCount.1 linkCount.1) :=
    fixedCounts_finite _ _ _ _ _
  letI : Finite Code := inferInstance
  let encode : RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound → Code :=
    fun raw ↦
      ⟨⟨raw.1.atomCount, Nat.lt_succ_of_le raw.2.1⟩,
       ⟨⟨raw.1.edgeCount, Nat.lt_succ_of_le raw.2.2.1⟩,
        ⟨⟨raw.1.portCount, Nat.lt_succ_of_le raw.2.2.2.1⟩,
         ⟨⟨raw.1.lineCount, Nat.lt_succ_of_le raw.2.2.2.2.1⟩,
          ⟨⟨raw.1.linkCount, Nat.lt_succ_of_le raw.2.2.2.2.2⟩,
           ⟨raw.1, rfl, rfl, rfl, rfl, rfl⟩⟩⟩⟩⟩⟩
  exact Finite.of_injective encode (by
    intro first second equal
    exact Subtype.ext (congrArg (fun code : Code ↦ code.2.2.2.2.2.1) equal))

end Boltzmann.HardSphere



namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

private theorem fixedCounts_card_le_uniform_zeroLinks
    (B : ℕ) (hB : 3 ≤ B) (a e q l : ℕ)
    (ha : a ≤ B) (he : e ≤ B) (hq : q ≤ B) (hl : l ≤ B) :
    Nat.card (RawIncidenceWithFixedCounts a e q l 0) ≤
      (B + 1) ^ (6 * B) := by
  classical
  letI : Finite AtomKind :=
    Finite.of_injective atomKindCode atomKindCode_injective
  letI : Finite EdgeForm :=
    Finite.of_injective edgeFormCode edgeFormCode_injective
  letI : Finite Side :=
    Finite.of_injective sideCode sideCode_injective
  have atomKindBound : Nat.card AtomKind ≤ B + 1 := by
    have bound := Nat.card_le_card_of_injective atomKindCode atomKindCode_injective
    have : Nat.card AtomKind ≤ 2 := by simpa using bound
    omega
  have edgeFormBound : Nat.card EdgeForm ≤ B + 1 := by
    have bound := Nat.card_le_card_of_injective edgeFormCode edgeFormCode_injective
    have : Nat.card EdgeForm ≤ 4 := by simpa using bound
    omega
  have sideBound : Nat.card Side ≤ B + 1 := by
    have bound := Nat.card_le_card_of_injective sideCode sideCode_injective
    have : Nat.card Side ≤ 2 := by simpa using bound
    omega
  have atomCard : Nat.card (AtomId a) = a := by
    rw [Nat.card_eq_fintype_card, Identity.card]
  have edgeCard : Nat.card (EdgeId e) = e := by
    rw [Nat.card_eq_fintype_card, Identity.card]
  have portCard : Nat.card (PortId q) = q := by
    rw [Nat.card_eq_fintype_card, Identity.card]
  have lineCard : Nat.card (LineId l) = l := by
    rw [Nat.card_eq_fintype_card, Identity.card]
  have powerBound (x n : ℕ) (hx : x ≤ B + 1) (hn : n ≤ B) :
      x ^ n ≤ (B + 1) ^ B :=
    (Nat.pow_le_pow_left hx n).trans
      (pow_le_pow_right' (by omega : 1 ≤ B + 1) hn)
  have first : Nat.card (AtomId a → AtomKind) ≤ (B + 1) ^ B := by
    rw [Nat.card_fun, atomCard]
    exact powerBound _ _ atomKindBound ha
  have second : Nat.card (EdgeId e → EdgeForm) ≤ (B + 1) ^ B := by
    rw [Nat.card_fun, edgeCard]
    exact powerBound _ _ edgeFormBound he
  have third : Nat.card (PortId q → EdgeId e) ≤ (B + 1) ^ B := by
    rw [Nat.card_fun, edgeCard, portCard]
    exact powerBound _ _ (by omega) hq
  have fourth : Nat.card (PortId q → AtomId a) ≤ (B + 1) ^ B := by
    rw [Nat.card_fun, atomCard, portCard]
    exact powerBound _ _ (by omega) hq
  have fifth : Nat.card (PortId q → Side) ≤ (B + 1) ^ B := by
    rw [Nat.card_fun, portCard]
    exact powerBound _ _ sideBound hq
  have sixth : Nat.card (EdgeId e → LineId l) ≤ (B + 1) ^ B := by
    rw [Nat.card_fun, lineCard, edgeCard]
    exact powerBound _ _ (by omega) he
  have encoded : Nat.card (RawIncidenceWithFixedCounts a e q l 0) ≤
      Nat.card (RawIncidenceFixedCountCode a e q l 0) :=
    Nat.card_le_card_of_injective fixedCountsToCode (by
      intro first second equal
      apply Subtype.ext
      rw [← fixedCountCodeToRaw_toCode first,
        equal, fixedCountCodeToRaw_toCode second])
  calc
    _ ≤ Nat.card (RawIncidenceFixedCountCode a e q l 0) := encoded
    _ ≤ (B + 1) ^ B * ((B + 1) ^ B * ((B + 1) ^ B *
        ((B + 1) ^ B * ((B + 1) ^ B * (B + 1) ^ B)))) := by
      simp only [RawIncidenceFixedCountCode, Nat.card_prod]
      exact Nat.mul_le_mul first (Nat.mul_le_mul second
        (Nat.mul_le_mul third (Nat.mul_le_mul fourth (Nat.mul_le_mul fifth sixth))))
    _ = (B + 1) ^ (6 * B) := by
      simp only [← pow_add]
      congr 1
      omega

/-- Uniform quantitative count for the existing raw-incidence carrier with
no initial links.  Four bounded carrier counts and the six already encoded
functional fields give the exponent `6 * B + 4`. -/
theorem rawIncidenceWithBoundedCounts_zeroLinks_card_le
    (B : ℕ) (hB : 3 ≤ B) :
    Nat.card (RawIncidenceWithBoundedCounts B B B B 0) ≤
      (B + 1) ^ (6 * B + 4) := by
  classical
  let Code :=
    Σ a : Fin (B + 1), Σ e : Fin (B + 1),
    Σ q : Fin (B + 1), Σ l : Fin (B + 1),
      RawIncidenceWithFixedCounts a.1 e.1 q.1 l.1 0
  letI (a e q l : Fin (B + 1)) :
      Finite (RawIncidenceWithFixedCounts a.1 e.1 q.1 l.1 0) :=
    fixedCounts_finite _ _ _ _ _
  letI : Finite Code := inferInstance
  let encode : RawIncidenceWithBoundedCounts B B B B 0 → Code :=
    fun raw ↦
      ⟨⟨raw.1.atomCount, Nat.lt_succ_of_le raw.2.1⟩,
       ⟨⟨raw.1.edgeCount, Nat.lt_succ_of_le raw.2.2.1⟩,
        ⟨⟨raw.1.portCount, Nat.lt_succ_of_le raw.2.2.2.1⟩,
         ⟨⟨raw.1.lineCount, Nat.lt_succ_of_le raw.2.2.2.2.1⟩,
          ⟨raw.1, rfl, rfl, rfl, rfl,
            Nat.eq_zero_of_le_zero raw.2.2.2.2.2⟩⟩⟩⟩⟩
  have injective : Function.Injective encode := by
    intro first second equal
    exact Subtype.ext (congrArg (fun code : Code ↦ code.2.2.2.2.1) equal)
  calc
    _ ≤ Nat.card Code := Nat.card_le_card_of_injective encode injective
    _ = ∑ a : Fin (B + 1), ∑ e : Fin (B + 1),
        ∑ q : Fin (B + 1), ∑ l : Fin (B + 1),
          Nat.card (RawIncidenceWithFixedCounts a.1 e.1 q.1 l.1 0) := by
      simp only [Code, Nat.card_sigma]
    _ ≤ ∑ _a : Fin (B + 1), ∑ _e : Fin (B + 1),
        ∑ _q : Fin (B + 1), ∑ _l : Fin (B + 1),
          (B + 1) ^ (6 * B) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro l _
      exact fixedCounts_card_le_uniform_zeroLinks B hB a.1 e.1 q.1 l.1
        (Nat.le_of_lt_succ a.2) (Nat.le_of_lt_succ e.2)
        (Nat.le_of_lt_succ q.2) (Nat.le_of_lt_succ l.2)
    _ = (B + 1) ^ (6 * B + 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [show 6 * B + 4 = (((6 * B + 1) + 1) + 1) + 1 by omega]
      simp only [pow_succ]
      ac_rfl

end

end Boltzmann.HardSphere
