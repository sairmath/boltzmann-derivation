module

public import Boltzmann.Molecule.Cutting.Prop1215CurrentZeroComponentTransport
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentDown

/-!
# Finite actual cleanup of zero-attachment lower components

Source: Definition 12.14(iii) and Proposition 12.15(3b), pp.145--148.
The initial local marks are transported through exact current-component
erasure, original BondEdge equalities and whole-state degree preservation.
Each selected component is removed by the existing actual DOWN producer.
The finite current-component count decreases and the actual runs concatenate.

The same upper carrier is retained. This constructs a real zero-Four run,
not a halt certificate. The actual Option 1 source supplies the initial
marks separately; its partition is restricted, never recomputed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Remove exactly zero-attachment current lower components by actual
component-local DOWN. Every final current component has an intact bond to
the same upper carrier; all surviving original forms and degrees are kept. -/
theorem q1215_currentZeroCleanup_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (marks : ∀ a ∈ U.lower,
      (M.udIntactBondsBetween hbond U.state
        (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0 →
      ∃ n ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a,
        M.degreeIn U.state n = 3) :
    ∃ R : M.proposition1217Run,
      R.start = U.state ∧ R.remaining ⊆ U.state ∧ U.upper ⊆ R.remaining ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents R.remaining (U.lower ∩ R.remaining),
        0 < (M.udIntactBondsBetween hbond R.remaining K U.upper).card) ∧
      R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ p : M.Port, M.portAtom p ∈ R.remaining → M.portForm R.remaining p = M.portForm U.state p) ∧
      (∀ n ∈ R.remaining, M.degreeIn R.remaining n = M.degreeIn U.state n) ∧
      (∀ sa ∈ R.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower,
        (M.udIntactBondsBetween hbond U.state K U.upper).card = 0 ∧ sa.2 ⊆ K) := by
  classical
  induction bound : (M.proposition1218StageTwoLowerComponents U.state U.lower).card
      using Nat.strong_induction_on generalizing U with
  | h bound ih =>
      by_cases ready : ∀ K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower,
          0 < (M.udIntactBondsBetween hbond U.state K U.upper).card
      · have lowerEq : U.lower ∩ U.state = U.lower :=
          Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U)
        refine ⟨M.p1218_emptyRun U.state, rfl, Finset.Subset.refl _,
          proposition1217_upper_subset_state U, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · simpa only [show (M.p1218_emptyRun U.state).remaining = U.state from rfl,
            lowerEq] using noBottom
        · simpa only [show (M.p1218_emptyRun U.state).remaining = U.state from rfl,
            lowerEq] using terminal
        · simpa only [show (M.p1218_emptyRun U.state).remaining = U.state from rfl,
            lowerEq] using ready
        · simp [p1218_emptyRun]
        · intro _ _; rfl
        · intro _ _; rfl
        · simp [p1218_emptyRun]
      · push Not at ready
        obtain ⟨K, memberK, notPositive⟩ := ready
        have zero : (M.udIntactBondsBetween hbond U.state K U.upper).card = 0 := by omega
        obtain ⟨a, ha, component⟩ := (p1218_mem_lowerComponents U.state U.lower K).mp memberK
        subst K
        let K := M.proposition1218StageTwoLowerComponent U.state U.lower a
        have inLower : K ⊆ U.lower := p1218_lowerComponent_subset _ _ _
        obtain ⟨P, pstart, pend, _, pcuts, pbottom, pterminal, pshapes, pfour, _⟩ :=
          proposition1218_stageTwo_component_down_exists hpath hacyclic hreg htop hbottom
            hnoTwo hno noBottom terminal ha (marks a ha zero)
        let V := U.restrictTo (U.state \ K) Finset.sdiff_subset
        have keepUpper : U.upper ⊆ V.state := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U hx,
            fun inside => Finset.disjoint_left.mp U.disjoint_parts hx (inLower inside)⟩
        have vupper : V.upper = U.upper := Finset.inter_eq_left.mpr keepUpper
        have components : M.proposition1218StageTwoLowerComponents V.state V.lower =
            (M.proposition1218StageTwoLowerComponents U.state U.lower).erase K :=
          q1215_currentLowerComponent_erase hpath hno ha
        have smaller : (M.proposition1218StageTwoLowerComponents V.state V.lower).card <
            (M.proposition1218StageTwoLowerComponents U.state U.lower).card := by
          rw [components]
          have card : ((M.proposition1218StageTwoLowerComponents U.state U.lower).erase K).card + 1 =
              (M.proposition1218StageTwoLowerComponents U.state U.lower).card :=
            Finset.card_erase_add_one memberK
          omega
        have bondEq {D : Finset M.Atom}
            (member : D ∈ M.proposition1218StageTwoLowerComponents V.state V.lower) :
            M.udIntactBondsBetween hbond V.state D V.upper =
              M.udIntactBondsBetween hbond U.state D U.upper := by
          have old := Finset.mem_erase.mp (components ▸ member)
          rw [vupper]
          exact q1215_currentZeroComponent_other_intactBonds hpath hbond zero old.2 old.1
        have outside {D : Finset M.Atom}
            (member : D ∈ M.proposition1218StageTwoLowerComponents V.state V.lower) :
            D ⊆ V.state := by
          obtain ⟨b, _, equal⟩ := (p1218_mem_lowerComponents V.state V.lower D).mp member
          rw [← equal]
          exact (p1218_lowerComponent_subset _ _ _).trans
            (proposition1217_lower_subset_state V)
        have vmarks : ∀ b ∈ V.lower,
            (M.udIntactBondsBetween hbond V.state
              (M.proposition1218StageTwoLowerComponent V.state V.lower b) V.upper).card = 0 →
            ∃ n ∈ M.proposition1218StageTwoLowerComponent V.state V.lower b,
              M.degreeIn V.state n = 3 := by
          intro b hb bzero
          let D := M.proposition1218StageTwoLowerComponent V.state V.lower b
          have dmember : D ∈ M.proposition1218StageTwoLowerComponents V.state V.lower :=
            (p1218_mem_lowerComponents _ _ _).mpr ⟨b, hb, rfl⟩
          have old := Finset.mem_erase.mp (components ▸ dmember)
          obtain ⟨c, hc, ceq⟩ := (p1218_mem_lowerComponents U.state U.lower D).mp old.2
          have czero : (M.udIntactBondsBetween hbond U.state
              (M.proposition1218StageTwoLowerComponent U.state U.lower c) U.upper).card = 0 := by
            rw [ceq, ← bondEq dmember]
            exact bzero
          obtain ⟨n, hn, degree⟩ := marks c hc czero
          have hnD : n ∈ D := ceq ▸ hn
          have kept : n ∈ U.state \ K := outside dmember hnD
          have degreeEq := q1215_currentZeroComponent_degree_outside hpath hbond zero
            (T := U.state \ K) Finset.sdiff_subset (Finset.Subset.refl _) kept
          exact ⟨n, hnD, degreeEq.trans degree⟩
        have vbottom : M.NoCBottomFixedEndIn V.state V.lower := by
          change M.NoCBottomFixedEndIn (U.state \ K) (U.lower ∩ (U.state \ K))
          exact pend ▸ pbottom
        have vterminal : ∀ n ∈ V.lower, M.degreeIn V.state n ≠ 2 := by
          change ∀ n ∈ U.lower ∩ (U.state \ K), M.degreeIn (U.state \ K) n ≠ 2
          exact pend ▸ pterminal
        obtain ⟨D, dstart, dsubset, dupper, dbottom, dterminal, dpositive, dfour,
          dshapes, dports, ddegrees, dcuts⟩ :=
          ih (M.proposition1218StageTwoLowerComponents V.state V.lower).card (by omega)
            V (p1218_noReverse_restrictTo Finset.sdiff_subset hno)
            vbottom vterminal vmarks rfl
        have compatible : D.start = P.remaining := dstart.trans pend.symm
        let R := P.appendRun D compatible
        have rest : R.remaining = D.remaining := P.appendRun_remaining D compatible
        have subset : R.remaining ⊆ V.state := rest.symm ▸ dsubset
        have lowerEq : V.lower ∩ D.remaining = U.lower ∩ D.remaining := by
          change (U.lower ∩ V.state) ∩ D.remaining = _
          ext n
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, dsubset h.2⟩, h.2⟩⟩
        refine ⟨R, pstart, subset.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rest, ← vupper]
          exact dupper
        · rw [rest, ← lowerEq]
          exact dbottom
        · rw [rest, ← lowerEq]
          exact dterminal
        · rw [rest, ← lowerEq, ← vupper]
          exact dpositive
        · change (P.appendRun D compatible).fourCount = 0
          rw [proposition1217Run.appendRun_fourCount, pfour, dfour, Nat.zero_add]
        · intro sa entry
          exact (List.mem_append.mp entry).elim (pshapes sa) (dshapes sa)
        · intro p hp
          have hpD : M.portAtom p ∈ D.remaining := rest ▸ hp
          have old := q1215_currentZeroComponent_portForm_outside hpath hbond zero
            (T := U.state \ K) Finset.sdiff_subset (Finset.Subset.refl _) (dsubset hpD)
          rw [rest]
          exact (dports p hpD).trans old
        · intro n hn
          have hnD : n ∈ D.remaining := rest ▸ hn
          have old := q1215_currentZeroComponent_degree_outside hpath hbond zero
            (T := U.state \ K) Finset.sdiff_subset (Finset.Subset.refl _) (dsubset hnD)
          rw [rest]
          exact (ddegrees n hnD).trans old
        · intro sa entry
          rcases List.mem_append.mp entry with entry | entry
          · exact ⟨K, memberK, zero, pcuts sa entry⟩
          · obtain ⟨E, emember, ezero, ecut⟩ := dcuts sa entry
            have old := Finset.mem_erase.mp (components ▸ emember)
            refine ⟨E, old.2, ?_, ecut⟩
            rw [← bondEq emember]
            exact ezero

end Boltzmann.Molecule.RawIncidence
