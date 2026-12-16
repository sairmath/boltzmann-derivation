module

public import Boltzmann.Molecule.Cutting.Option1Run
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedSets

/-!
# One actual lower attachment supplies a degree-three atom after cleanup

Source: Definition 12.14 and Proposition 12.15(3b), printed pp.145--148.
The old Option 1 partition is restricted to the actual surviving carrier T.
If one of its current lower components were full, fullness would absorb its
old thin-layer component. Its unique surviving upper bond would then be the
original upTarget bond, forcing this full component into the original upper
classification, a contradiction. Survivor degrees supply the final mark.

No current/ambient component equality or nonfullness is assumed. The upper
classification is not recomputed on T. Actual cleanup positivity, the good
connection count and prefix/residual assembly remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2581_full_current_component_source
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {S T : Finset M.Atom} (band : S ⊆ C.band)
    {a : M.Atom} (ha : a ∈ C.downSet S ∩ T)
    (full : M.r106IsFullIn T
      (M.proposition1218StageTwoLowerComponent T (C.downSet S ∩ T) a)) :
    ∃ haD : a ∈ C.downPart S,
      M.proposition1218StageTwoLowerComponent T (C.downSet S ∩ T) a =
        M.componentOfAtomIn (C.downPart S) ⟨a, haD⟩ := by
  classical
  let L := C.downSet S ∩ T
  let K := M.proposition1218StageTwoLowerComponent T L a
  have lowerD : C.downSet S ⊆ C.downPart S := by
    intro x hx
    rw [opt1_downSet_eq C hgeom band, Finset.mem_sdiff] at hx
    exact hx.1
  have inD : L ⊆ C.downPart S := fun _ hx => lowerD (Finset.mem_inter.mp hx).1
  have absorb {x y : M.Atom} (hx : x ∈ K) (hy : y ∈ C.downPart S)
      (adjacent : M.BondAdjacent x y) : y ∈ K := by
    have live := (M.postCutBondAdjacent_iff_bondAdjacent_of_isFullIn
      hpath htop hbottom full hx y).mpr adjacent
    have survives := (M.mem_of_postCutBondAdjacent live).2
    obtain ⟨_, hxL, path⟩ := (p1218_mem_lowerComponent T L a x).mp hx
    have lower : y ∈ C.downSet S :=
      M.opt1_component_subset_downSet hgeom band (inD hxL)
        (Finset.mem_inter.mp hxL).1
        ((M.mem_componentOfAtomIn (C.downPart S) ⟨x, inD hxL⟩ y).mpr
          ⟨hy, Relation.EqvGen.rel _ _ (M.bondAdjacent_symm adjacent)⟩)
    have hyL : y ∈ L := Finset.mem_inter.mpr ⟨lower, survives⟩
    exact (p1218_mem_lowerComponent T L a y).mpr ⟨ha, hyL,
      M.postCutSameComponentWithin_trans
        (M.postCutSameComponentWithin_rel ⟨y, hyL⟩ ⟨x, hxL⟩
          (M.postCutBondAdjacent_symm live)) path⟩
  have along {x y : M.AtomIn (C.downPart S)}
      (path : M.SameBondComponentWithin (C.downPart S) x y) :
      x.1 ∈ K ↔ y.1 ∈ K := by
    induction path with
    | rel x y adjacent =>
        exact ⟨fun hx => absorb hx y.2 adjacent,
          fun hy => absorb hy x.2 (M.bondAdjacent_symm adjacent)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨inD ha, Finset.Subset.antisymm ?_ ?_⟩
  · intro b member
    obtain ⟨_, hb, path⟩ := (p1218_mem_lowerComponent T L a b).mp member
    exact (M.mem_componentOfAtomIn (C.downPart S) ⟨a, inD ha⟩ b).mpr
      ⟨inD hb, M.r106_sameBondComponentWithin_mono inD
        (M.sameBondComponentWithin_of_postCutSameComponentWithin path)⟩
  · intro b member
    obtain ⟨_, path⟩ :=
      (M.mem_componentOfAtomIn (C.downPart S) ⟨a, inD ha⟩ b).mp member
    exact (along path).mpr (p1218_lowerComponent_self ha)

private theorem c2581_lower_boundary_is_target
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C) {S : Finset M.Atom}
    (band : S ⊆ C.band) {x y : M.Atom}
    (lower : x ∈ C.downSet S) (upper : y ∈ C.upSet S)
    (adjacent : M.BondAdjacent x y) : y ∈ C.upTarget := by
  classical
  rw [opt1_upSet_eq, Finset.mem_union] at upper
  rcases upper with upper | added
  · exact (Finset.mem_inter.mp upper).2
  · rw [opt1_downSet_eq C hgeom band, Finset.mem_sdiff] at lower
    exact (lower.2 (M.opt1_fullOneBondPart_componentClosed C.hbond y added x
      lower.1 (M.bondAdjacent_symm adjacent))).elim

/-- On the actual cleaned carrier, a current lower component with exactly
one intact bond to the unchanged original upper set contains a degree-three
atom. Only the cleanup's subset and survivor-degree equalities are needed. -/
theorem q1215_currentOneAttachment_has_degreeThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {C : M.Opt1Setup}
    (hgeom : M.Opt1Geometry C) {st : Opt1State M}
    (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (finished : st.stage = .finished) {T : Finset M.Atom}
    (subset : T ⊆ st.remaining)
    (degrees : ∀ n ∈ T, M.degreeIn T n = M.degreeIn st.remaining n)
    {a : M.Atom} (ha : a ∈ C.downSet st.remaining ∩ T)
    (one : (M.udIntactBondsBetween C.hbond T
      (M.proposition1218StageTwoLowerComponent T (C.downSet st.remaining ∩ T) a)
      (C.upSet st.remaining)).card = 1) :
    ∃ n ∈ M.proposition1218StageTwoLowerComponent T (C.downSet st.remaining ∩ T) a,
      M.degreeIn T n = 3 := by
  classical
  let K := M.proposition1218StageTwoLowerComponent T (C.downSet st.remaining ∩ T) a
  have inLower : K ⊆ C.downSet st.remaining ∩ T := p1218_lowerComponent_subset _ _ _
  have band := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr finished)))
  have notFull : ¬ M.r106IsFullIn T K := by
    intro full
    obtain ⟨haD, component⟩ :=
      c2581_full_current_component_source hpath htop hbottom hgeom band ha full
    have oldFull : ∀ n ∈ M.componentOfAtomIn (C.downPart st.remaining) ⟨a, haD⟩,
        M.degreeIn st.remaining n = 4 := by
      intro n member
      have hn : n ∈ K := by
        change n ∈ M.proposition1218StageTwoLowerComponent T (C.downSet st.remaining ∩ T) a
        rw [component]
        exact member
      exact (degrees n (Finset.mem_inter.mp (inLower hn)).2).symm.trans (full n hn)
    have bonds : M.udIntactBondsBetween C.hbond st.remaining
        (M.componentOfAtomIn (C.downPart st.remaining) ⟨a, haD⟩) C.upTarget =
        M.udIntactBondsBetween C.hbond T K (C.upSet st.remaining) := by
      rw [← component]
      ext e
      rw [M.ud_mem_udIntactBondsBetween, M.ud_mem_udIntactBondsBetween]
      have ends := M.r106_mem_segmentAtoms_of_parentVia (C.hbond.parentVia_endpoints e)
      have adjacent : M.BondAdjacent (C.hbond.parentAtom e) (C.hbond.childAtom e) :=
        Or.inl ⟨e.1, C.hbond.parentVia_endpoints e⟩
      have toUpper {y : M.Atom} (survives : y ∈ st.remaining) (target : y ∈ C.upTarget) :
          y ∈ C.upSet st.remaining := by
        rw [opt1_upSet_eq]
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨survives, target⟩)
      constructor
      · rintro ⟨endpoints, intact⟩
        have incident : C.hbond.parentAtom e ∈ K ∨ C.hbond.childAtom e ∈ K :=
          endpoints.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
        have live := M.segmentIntact_of_bondEdge_of_isFullIn C.hbond
          hpath htop hbottom full incident
        refine ⟨?_, live⟩
        rcases endpoints with ⟨parent, child⟩ | ⟨parent, child⟩
        · exact Or.inl ⟨parent, toUpper (intact ends.2) child⟩
        · exact Or.inr ⟨toUpper (intact ends.1) parent, child⟩
      · rintro ⟨endpoints, intact⟩
        refine ⟨?_, intact.mono subset⟩
        rcases endpoints with ⟨parent, child⟩ | ⟨parent, child⟩
        · exact Or.inl ⟨parent, c2581_lower_boundary_is_target hgeom band
            (Finset.mem_inter.mp (inLower parent)).1 child adjacent⟩
        · exact Or.inr ⟨c2581_lower_boundary_is_target hgeom band
            (Finset.mem_inter.mp (inLower child)).1 parent
            (M.bondAdjacent_symm adjacent), child⟩
    have oldOne : (M.udIntactBondsBetween C.hbond st.remaining
        (M.componentOfAtomIn (C.downPart st.remaining) ⟨a, haD⟩) C.upTarget).card = 1 := by
      rw [bonds]
      exact one
    have added : a ∈ C.addedPart st.remaining :=
      (M.opt1_mem_udFullOneBondPart C.hbond (C.downPart st.remaining)
        C.upTarget st.remaining a).mpr ⟨haD, oldFull, oldOne⟩
    have lower := (Finset.mem_inter.mp ha).1
    rw [opt1_downSet_eq C hgeom band, Finset.mem_sdiff] at lower
    exact lower.2 added
  have notAll : ¬ ∀ n ∈ K, M.degreeIn T n = 4 := notFull
  push Not at notAll
  obtain ⟨n, member, notFour⟩ := notAll
  have lower := Finset.mem_inter.mp (inLower member)
  have zone := opt1_downSet_subset_downZone C hgeom hinv finished lower.1
  have survives := (Finset.mem_inter.mp zone).1
  have minimum := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
    survives zone hmono.noBottom
  have notTwo := hinv.noDegTwo finished n survives
  have maximum := M.degreeIn_add_card_fixedPortsIn htop hbottom T n
  have same := degrees n lower.2
  exact ⟨n, member, by omega⟩

end Boltzmann.Molecule.RawIncidence
