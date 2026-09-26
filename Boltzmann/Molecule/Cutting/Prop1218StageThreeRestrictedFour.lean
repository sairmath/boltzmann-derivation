import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutDeletion
import Boltzmann.Molecule.Cutting.Prop1218StageThreeFreeCutDown

/-!
# Stage 3: the restricted Four bound for the same native execution

Source: arXiv:2408.07818v3, Section 13.5, Stage 3. A Four step forces all
currently remaining native degrees to be four. The exact later-degree
comparison and the original SELECT part's restricted connectivity then
force its remaining carrier to be the entire part. Induction on the same
counted execution bounds its Four counter by one and identifies original
degree four throughout any part with positive count. No execution is
reselected and no global native connectivity is assumed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular

variable {M : RawIncidence}

private theorem downStep_allDegreeFour_of_pieceIsFour
    {N : RawIncidence}
    (hpath : N.LinePathWellFormed) (hacyclic : N.ParentAcyclic)
    (hreg : N.IsRegular) (htop : N.AtomsHaveTwoTopPorts)
    (hbottom : N.AtomsHaveTwoBottomPorts)
    {st st' : DownState N} {C : Finset N.Atom}
    (step : N.DownStep st C st') (inv : N.DownInvariant st)
    (mono : N.MonoDownProperty st) (four : N.PieceIsFour st.remaining C) :
    st.remaining.Nonempty ∧ N.AllDegreeFour st.remaining := by
  classical
  obtain ⟨x, singleton, pieceDegree⟩ := four
  have survives : x ∈ st.remaining :=
    N.downMem_remaining_of_mem_cut step inv (by rw [singleton]; simp)
  have degree : N.degreeIn st.remaining x = 4 := by
    rw [← pieceDegree, N.pieceDegree_eq_degreeIn hpath hreg
      (by rw [singleton]; simp)]
  refine ⟨⟨x, survives⟩, ?_⟩
  cases step with
  | @degTwo n _ _ degreeTwo =>
      exfalso
      have equal : x = n := by
        have same := singleton
        rw [Finset.singleton_inj] at same
        exact same.symm
      subst equal
      omega
  | chooseDegThree _ _ _ =>
      exact absurd singleton.symm (Finset.singleton_ne_empty x)
  | chooseAny _ _ _ _ =>
      exact absurd singleton.symm (Finset.singleton_ne_empty x)
  | @cutSingle m lowest _ =>
      have equal : x = m := by
        have same := singleton
        rw [Finset.singleton_inj] at same
        exact same.symm
      subst equal
      obtain ⟨n, anchor, focus⟩ : ∃ n : N.Atom, st.anchor = {n} ∧
          st.focus = N.ancestorsIn st.remaining n := by
        rcases inv.anchor_spec with ⟨_, emptyFocus⟩ | specified
        · exact absurd (emptyFocus ▸ lowest.1) (Finset.notMem_empty x)
        · exact specified
      by_cases anchorSurvives : n ∈ st.remaining
      · have equal : x = n := N.eq_anchor_of_isLowestIn inv anchor anchorSurvives lowest
        subst equal
        rcases inv.anchor_degree x anchor anchorSurvives with three | excludes
        · exfalso
          omega
        · intro a member
          have lower := N.two_le_degreeIn_of_monoDownProperty hpath hacyclic
            hreg htop hbottom mono member
          have upper := N.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining a
          have omitted := excludes a member
          omega
      · exfalso
        have current : x ∈ st.remaining := inv.focus_subset lowest.1
        have upper := N.downDegreeIn_le_three_of_ne_anchor hpath htop hbottom
          (focus ▸ lowest) (fun equal => anchorSurvives (by rw [← equal]; exact current))
        omega
  | @cutPair m k _ _ _ different _ _ =>
      exfalso
      have pairCard : ({m, k} : Finset N.Atom).card = 2 :=
        Finset.card_pair (Ne.symm different)
      rw [singleton] at pairCard
      simp at pairCard

private theorem currentFreeCut_four_step_original_full
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (S A : Finset M.Atom) (insideA : A ⊆ S)
    (connected : ∀ a b : M.AtomIn A, M.proposition1218SameOvComponentWithin S A a b) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let path0 : N0.LinePathWellFormed :=
      generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
    let acyclic0 : N0.ParentAcyclic :=
      generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
    let N1 := generalCutIncidence path0 acyclic0 A
    ∀ {st st' : DownState N1} {C : Finset M.Atom},
      st.remaining ⊆ A → N1.DownInvariant st → N1.MonoDownProperty st →
      N1.DownStep st C st' → N1.PieceIsFour st.remaining C →
        st.remaining = A ∧ (∀ a ∈ A, M.degreeIn S a = 4) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  have path1 := generalCutIncidence_linePathWellFormed path0 acyclic0 A
  have acyclic1 := generalCutIncidence_parentAcyclic path0 acyclic0 A
  have regular0 := generalCutIncidence_isRegular hpath hacyclic Sᶜ hreg
  have regular1 := generalCutIncidence_isRegular path0 acyclic0 A regular0
  have top0 := generalCutIncidence_atomsHaveTwoTopPorts hpath hacyclic Sᶜ htop
  have top1 := generalCutIncidence_atomsHaveTwoTopPorts path0 acyclic0 A top0
  have bottom0 := generalCutIncidence_atomsHaveTwoBottomPorts hpath hacyclic Sᶜ hbottom
  have bottom1 := generalCutIncidence_atomsHaveTwoBottomPorts path0 acyclic0 A bottom0
  change ∀ {st st' : DownState N1} {C : Finset M.Atom},
    st.remaining ⊆ A → N1.DownInvariant st → N1.MonoDownProperty st →
    N1.DownStep st C st' → N1.PieceIsFour st.remaining C →
      st.remaining = A ∧ (∀ a ∈ A, M.degreeIn S a = 4)
  intro st st' C inside inv mono step four
  obtain ⟨nonempty, allFour⟩ := downStep_allDegreeFour_of_pieceIsFour
    path1 acyclic1 regular1 top1 bottom1 step inv mono four
  let B : Finset M.Atom := st.remaining
  let T : Finset M.Atom := A \ B
  have current : A \ T = B := by
    ext a
    simp only [T, Finset.mem_sdiff]
    constructor
    · rintro ⟨inA, outside⟩
      by_contra notB
      exact outside ⟨inA, notB⟩
    · intro inB
      exact ⟨inside inB, fun removed => removed.2 inB⟩
  have originalFour : ∀ a ∈ B, M.degreeIn (S \ T) a = 4 := by
    intro a member
    have survives : a ∈ A \ T := current.symm ▸ member
    have comparison := p1218_currentFreeCut_degree_sdiff
      hpath hacyclic hreg S A T insideA Finset.sdiff_subset survives
    change N1.degreeIn (A \ T) a = M.degreeIn (S \ T) a at comparison
    have nativeEqual : N1.degreeIn (A \ T) a = N1.degreeIn B a :=
      congrArg (fun D : Finset M.Atom => N1.degreeIn D a) current
    exact comparison.symm.trans (nativeEqual.trans (allFour a member))
  have edgeClosed : ∀ {x y : M.Atom}, x ∈ B → y ∈ A →
      M.proposition1218OvAdjacentIn S x y → y ∈ B := by
    intro x y inB inA adjacent
    have port : ∃ r : M.Port,
        M.portAtom r = x ∧ y ∈ M.segmentAtoms (M.portEdge r) := by
      rcases adjacent with forward | reverse
      · obtain ⟨r, owner, _, _, member, _⟩ := M.exists_bottom_port_of_ovParentIn forward
        exact ⟨r, owner, member⟩
      · obtain ⟨r, owner, _, _, member, _⟩ := M.exists_top_port_of_ovParentIn reverse
        exact ⟨r, owner, member⟩
    obtain ⟨r, owner, onSegment⟩ := port
    have intact := M.segmentIntact_of_degreeIn_eq_four hpath htop hbottom
      (originalFour x inB) owner
    have survives : y ∈ S \ T := intact onSegment
    by_contra outside
    exact (Finset.mem_sdiff.mp survives).2 (Finset.mem_sdiff.mpr ⟨inA, outside⟩)
  have across : ∀ a b : M.AtomIn A,
      M.proposition1218SameOvComponentWithin S A a b → (a.1 ∈ B ↔ b.1 ∈ B) := by
    intro a b chain
    induction chain with
    | rel x y adjacent =>
        exact ⟨fun member => edgeClosed member y.2 adjacent,
          fun member => edgeClosed member x.2 adjacent.symm⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨x, inB⟩ := nonempty
  have equal : B = A := by
    apply Finset.Subset.antisymm inside
    intro a inA
    exact (across ⟨x, inside inB⟩ ⟨a, inA⟩
      (connected ⟨x, inside inB⟩ ⟨a, inA⟩)).mp inB
  refine ⟨equal, ?_⟩
  intro a inA
  have degree := originalFour a (equal.symm ▸ inA)
  simpa only [T, equal, Finset.sdiff_self, Finset.sdiff_empty] using degree


private theorem restricted_trace_four_bound
    {N : RawIncidence}
    (hpath : N.LinePathWellFormed) (hacyclic : N.ParentAcyclic)
    (hreg : N.IsRegular) (htop : N.AtomsHaveTwoTopPorts)
    (hbottom : N.AtomsHaveTwoBottomPorts)
    (A : Finset N.Atom) (P : Prop)
    (stepFull : ∀ {st st' : DownState N} {C : Finset N.Atom},
      st.remaining ⊆ A → N.DownInvariant st → N.MonoDownProperty st →
      N.DownStep st C st' → N.PieceIsFour st.remaining C → st.remaining = A ∧ P)
    {st fin : DownState N} {c : Nat} (trace : N.DownTrace st fin c)
    (inside : st.remaining ⊆ A) (inv : N.DownInvariant st)
    (mono : N.MonoDownProperty st) :
    c ≤ 1 ∧ (0 < c → st.remaining = A ∧ P) := by
  classical
  revert inside inv mono
  induction trace with
  | nil _ =>
      intro _ _ _
      exact ⟨by omega, by intro positive; omega⟩
  | @consFour st st' fin C c step four _ ih =>
      intro inside inv mono
      have nextInside : st'.remaining ⊆ A := (downStep_remaining_subset step).trans inside
      have nextInv : N.DownInvariant st' := step.downInvariant inv
      have nextMono : N.MonoDownProperty st' :=
        N.monoDownProperty_step hpath hacyclic hreg htop hbottom step inv mono
      have nextResult := ih nextInside nextInv nextMono
      have full : st.remaining = A ∧ P := stepFull inside inv mono step four
      obtain ⟨x, singleton, _⟩ := four
      have inCut : x ∈ C := by rw [singleton]; exact Finset.mem_singleton_self x
      have inA : x ∈ A := inside (N.downMem_remaining_of_mem_cut step inv inCut)
      have notNext : x ∉ st'.remaining := downStep_notMem_remaining_of_mem_cut step inCut
      have tailZero : c = 0 := by
        by_contra nonzero
        have nextFull : st'.remaining = A :=
          (nextResult.2 (Nat.pos_of_ne_zero nonzero)).1
        apply notNext
        rw [nextFull]
        exact inA
      exact ⟨by omega, fun _ => full⟩
  | @consOther st st' fin C c step _ _ ih =>
      intro inside inv mono
      have nextInside : st'.remaining ⊆ A := (downStep_remaining_subset step).trans inside
      have nextInv : N.DownInvariant st' := step.downInvariant inv
      have nextMono : N.MonoDownProperty st' :=
        N.monoDownProperty_step hpath hacyclic hreg htop hbottom step inv mono
      obtain ⟨bound, positive⟩ := ih nextInside nextInv nextMono
      refine ⟨bound, ?_⟩
      intro countPositive
      obtain ⟨nextFull, result⟩ := positive countPositive
      refine ⟨Finset.Subset.antisymm inside ?_, result⟩
      intro a member
      apply downStep_remaining_subset step
      rw [nextFull]
      exact member

/-- Bound the Four counter of the same supplied native execution on an
actual SELECT part. A positive counter forces original degree four on that
part, without requiring global native connectivity or a completed run. -/
theorem p1218_selectPart_native_four_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : Nat}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {A : Finset M.Atom} (part : A ∈ G) :
    let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
    let path0 : N0.LinePathWellFormed :=
      generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
    let acyclic0 : N0.ParentAcyclic :=
      generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
    let N1 := generalCutIncidence path0 acyclic0 A
    let st0 : DownState N1 := ⟨A, ∅, ∅⟩
    ∀ {fin : DownState N1} {t f p : Nat},
      N1.DownCountedRun st0 fin t f p →
        f ≤ 1 ∧ (0 < f → ∀ a ∈ A, M.degreeIn U.state a = 4) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  let st0 : DownState N1 := ⟨A, ∅, ∅⟩
  have path1 := generalCutIncidence_linePathWellFormed path0 acyclic0 A
  have acyclic1 := generalCutIncidence_parentAcyclic path0 acyclic0 A
  have regular0 := generalCutIncidence_isRegular hpath hacyclic U.stateᶜ hreg
  have regular1 := generalCutIncidence_isRegular path0 acyclic0 A regular0
  have top0 := generalCutIncidence_atomsHaveTwoTopPorts hpath hacyclic U.stateᶜ htop
  have top1 := generalCutIncidence_atomsHaveTwoTopPorts path0 acyclic0 A top0
  have bottom0 := generalCutIncidence_atomsHaveTwoBottomPorts hpath hacyclic U.stateᶜ hbottom
  have bottom1 := generalCutIncidence_atomsHaveTwoBottomPorts path0 acyclic0 A bottom0
  change ∀ {fin : DownState N1} {t f p : Nat},
    N1.DownCountedRun st0 fin t f p →
      f ≤ 1 ∧ (0 < f → ∀ a ∈ A, M.degreeIn U.state a = 4)
  intro fin t f p run
  have initial := p1218_selectPart_native_initial hpath hacyclic hreg htop hbottom
    canonical output part
  have invariant : N1.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : N1.MonoDownProperty st0 := by
    constructor
    · intro r member
      simp [st0] at member
    · intro r member kind side fixed
      exact initial.1 r (Finset.mem_sdiff.mp member).1 kind side fixed
  obtain ⟨_, _, _, _, _, family, _, _, unionInside, _⟩ := output
  have unionLower : G.biUnion id ⊆ U.lower :=
    unionInside.trans (p1218_componentHull_subset U.state U.lower
      (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
  have insideA : A ⊆ U.state := by
    intro a member
    exact proposition1217_lower_subset_state U
      (unionLower (Finset.mem_biUnion.mpr ⟨A, part, member⟩))
  have stepFull : ∀ {st st' : DownState N1} {C : Finset M.Atom},
      st.remaining ⊆ A → N1.DownInvariant st → N1.MonoDownProperty st →
      N1.DownStep st C st' → N1.PieceIsFour st.remaining C →
        st.remaining = A ∧ (∀ a ∈ A, M.degreeIn U.state a = 4) :=
    currentFreeCut_four_step_original_full
      hpath hacyclic hreg htop hbottom U.state A insideA (family.1 A part).2.2
  have bound := restricted_trace_four_bound path1 acyclic1 regular1 top1 bottom1
    A (∀ a ∈ A, M.degreeIn U.state a = 4) stepFull
    (N1.downTrace_of_countedRun path1 regular1 run)
    (show st0.remaining ⊆ A from fun _ member => member) invariant mono
  exact ⟨bound.1, fun positive => (bound.2 positive).2⟩

end Boltzmann.Molecule.RawIncidence
