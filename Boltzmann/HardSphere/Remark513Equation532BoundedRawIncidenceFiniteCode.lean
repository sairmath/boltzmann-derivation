import Boltzmann.Molecule.Core
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma

/-!
# Finite codes for bounded raw-incidence carriers

The five carriers of `RawIncidence` are already canonical tagged copies of
`Fin count`.  Fixing all five counts therefore leaves only a finite product
of finite function spaces.  Simultaneous count bounds are then handled by a
finite sigma over those fixed-count codes.

The bounded theorem is the justified replacement for the invalid inference
that a family is finite merely because every individual carrier is finite.
-/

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
