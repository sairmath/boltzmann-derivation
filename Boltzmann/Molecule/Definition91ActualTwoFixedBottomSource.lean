module

public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates
public import Mathlib.Data.List.OfFn

/-!
# The actual one-atom, fixed-bottom source is its original local fiber

Locked source: arXiv:2408.07818v3, Proposition 9.1(1),
equations (9.2)--(9.4) and its proof, printed pages 75--77. The literal shape
assumption says that the original fixed ends are exactly the original bottom
ends. In the one-atom well-formed case these are the two fixed bottom ends;
there can be no extra empty-edge spectator satisfying this shape.

Only the EXISTING retained-bottom kernel's complementary native volume is
collapsed: its index is empty and its volume is a unit Dirac. The original
schedule then has exactly one actual atom, whose existing state-update law
retains the original ordered pair, edge identities and signed real time.
No replacement source, contact existence, support or mass law is assumed.

The literal epsilon factor is also one, from the existing actual top-slot
equivalence and the same fixed/bottom shape. This counting argument does not
need the singleton hypothesis. All dimensions, real epsilon and C/O kinds
are retained. No weak-contact/grazing AE transfer, physical indicator,
independent copied-boundary law or general native cut composition is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoFixedBottomSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- The original retained source, at EVERY supplied fixed tuple, is the
original local phase/time law followed by its literal raw-state update. -/
theorem retainedFixedBottomKernel_eq_local_map
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (fixed_iff_bottom : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ M.IsBottomEnd edge)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let bottom : Definition73BottomEndPhaseConfiguration d M :=
      fun edge => fixed ⟨edge, (fixed_iff_bottom edge.1).mpr edge.2⟩
    let seed := definition73BottomSeed bottom
    retainedFixedBottomKernel schedule presentations epsilon fixed =
      (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
        (epsilon, (presentations atom).incomingPhasePair seed.1)).map
          (fun output => (presentations atom).updateAllEdgePhaseTimeState seed output) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let bottom : Definition73BottomEndPhaseConfiguration d M :=
    fun edge => fixed ⟨edge, (fixed_iff_bottom edge.1).mpr edge.2⟩
  let seed := definition73BottomSeed bottom
  change retainedFixedBottomKernel schedule presentations epsilon fixed =
    (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
      (epsilon, (presentations atom).incomingPhasePair seed.1)).map
        (fun output => (presentations atom).updateAllEdgePhaseTimeState seed output)
  letI : IsEmpty (ComplementBottomEdge M) := ⟨fun edge =>
    edge.2 ((fixed_iff_bottom edge.1.1).mpr edge.1.2)⟩
  let other : ComplementBottomPhase d M := fun edge => isEmptyElim edge
  have volumeOther : (volume : Measure (ComplementBottomPhase d M)) =
      Measure.dirac other := Measure.volume_pi_eq_dirac other
  have splitBottom : bottomSplit d M bottom = (fixed, other) := by
    apply Prod.ext
    · funext edge
      rfl
    · exact Subsingleton.elim _ _
  have assembled : (bottomSplit d M).symm (fixed, other) = bottom := by
    rw [← splitBottom]
    exact (bottomSplit d M).symm_apply_apply bottom
  have boundary : retainedFixedBottomKernel schedule presentations epsilon fixed =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom := by
    apply Measure.ext_of_lintegral _
    intro Q hQ
    rw [lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hQ,
      volumeOther, lintegral_dirac, assembled]
  have atoms : List.ofFn schedule.atomAt = [atom] := by
    calc
      _ = List.ofFn (fun index : Fin 1 =>
          schedule.atomAt (Fin.cast one.symm index)) :=
        List.ofFn_congr one schedule.atomAt
      _ = _ := by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rfl
  rw [boundary, schedule.definition73RawBottomBoundaryKernel_apply, atoms,
    List.map_singleton]
  change definition73ForwardKernelComposition
      [(presentations atom).definition73RawAtomStateKernel epsilon] seed = _
  simp only [definition73ForwardKernelComposition, List.foldl_cons, List.foldl_nil,
    Kernel.comp_id]
  rw [(presentations atom).definition73RawAtomStateKernel_apply,
    (presentations atom).definition73RawAtomPhaseTimeKernel_apply]

/-- SAME arbitrary measurable nonnegative original raw-state test. This
does not discard either original incoming phase or the signed output clock. -/
theorem lintegral_retainedFixedBottomKernel_eq_local
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (fixed_iff_bottom : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ M.IsBottomEnd edge)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let bottom : Definition73BottomEndPhaseConfiguration d M :=
      fun edge => fixed ⟨edge, (fixed_iff_bottom edge.1).mpr edge.2⟩
    let seed := definition73BottomSeed bottom
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ output, Q ((presentations atom).updateAllEdgePhaseTimeState seed output)
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
          (epsilon, (presentations atom).incomingPhasePair seed.1) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let bottom : Definition73BottomEndPhaseConfiguration d M :=
    fun edge => fixed ⟨edge, (fixed_iff_bottom edge.1).mpr edge.2⟩
  let seed := definition73BottomSeed bottom
  have updateMeasurable : Measurable
      (fun output : Definition73LocalPhaseTimeOutput d =>
        (presentations atom).updateAllEdgePhaseTimeState seed output) :=
    (presentations atom).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_prodMk_left (x := seed))
  rw [retainedFixedBottomKernel_eq_local_map
    schedule presentations one fixed_iff_bottom epsilon fixed]
  exact lintegral_map hQ updateMeasurable

/-- The actual nonbottom/top-slot equivalence proves the literal (7.6)
epsilon factor is one whenever the original fixed ends are exactly bottom.
No positivity or one-atom hypothesis is needed for this normalization. -/
theorem associatedEpsilonFactor_eq_one
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (fixed_iff_bottom : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ M.IsBottomEnd edge)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d M epsilon = 1 := by
  let sameEdges : Definition75IntegrationEdge M ≃ Definition73StarEdge M :=
    { toFun := fun edge => ⟨edge.1, by
        by_contra notStar
        exact edge.2 ((fixed_iff_bottom edge.1).mp
          ((M.not_mem_starEdges_iff_mem_fixedEndEdges edge.1).mp notStar))⟩
      invFun := fun edge => ⟨edge.1, by
        intro isBottom
        exact ((M.not_mem_starEdges_iff_mem_fixedEndEdges edge.1).mpr
          ((fixed_iff_bottom edge.1).mpr isBottom)) edge.2⟩
      left_inv := fun edge => by cases edge; rfl
      right_inv := fun edge => by cases edge; rfl }
  have count : M.starEdges.card = 2 * M.atomNumber := by
    calc
      _ = Fintype.card (Definition73StarEdge M) :=
        by simpa only [← Nat.card_eq_fintype_card] using
          (fintypeCard_definition73StarEdge M).symm
      _ = Fintype.card (M.Atom × Fin 2) :=
        (Fintype.card_congr
          ((definition73TopSlotsEquivIntegrationEdge hpath presentations).trans sameEdges)).symm
      _ = _ := by
        simp only [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin,
          RawIncidence.atomNumber, RawIncidence.atomFinset, Finset.card_univ]
        omega
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    count, Nat.cast_mul, Nat.cast_ofNat, sub_self, mul_zero, zpow_zero]

end

end Boltzmann.Molecule.ActualTwoFixedBottomSource
