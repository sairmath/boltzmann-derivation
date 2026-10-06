module

public import Boltzmann.Molecule.Cutting.ToyPlusPotential

/-!
# Degree-four events and the original components of X

Locked source: arXiv:2408.07818v3, Proposition 11.14, proof part 3.
Each marker is its actual removed atom. The original upper tree prevents
an empty-candidate four-degree phase after `X` has been removed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- A nonempty surviving part of a connected upper carrier has a degree
at most three at an actual boundary whenever an upper atom has been cut. -/
theorem toy_upper_boundary_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {S U : Finset M.Atom} (hconn : (M.bondSimpleGraph U).Preconnected)
    (hSU : (S ∩ U).Nonempty) {x : M.Atom} (hxU : x ∈ U) (hxS : x ∉ S) :
    ∃ q ∈ S ∩ U, M.degreeIn S q ≤ 3 := by
  obtain ⟨n, hn⟩ := hSU
  obtain ⟨hnS, hnU⟩ := Finset.mem_inter.mp hn
  have hroute := hconn ⟨x, hxU⟩ ⟨n, hnU⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hroute
  obtain ⟨q, ⟨b, hb, hbq⟩, _⟩ := M.toy_last_boundary_on_path (A := U \ S) hroute
    (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩) (by simp [hnS])
  have hqU := (Finset.mem_sdiff.mp q.2).1
  have hqS : q.1 ∈ S := by
    by_contra hn
    exact (Finset.mem_sdiff.mp q.2).2 (Finset.mem_sdiff.mpr ⟨hqU, hn⟩)
  exact ⟨q.1, Finset.mem_inter.mpr ⟨hqS, hqU⟩,
    M.toy_degree_le_three_of_cut_neighbor hpath hacyclic hC htop hbottom hqS
      (Finset.mem_sdiff.mp hb).2 hbq⟩

/-- With original nonempty `X`, the no-degree-two priority and upper MONO
force a nonempty candidate set as long as upper atoms survive. -/
theorem toyPlus_candidates_nonempty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U X : Finset M.Atom} (hXU : X ⊆ U) (hX : X.Nonempty)
    (hconn : (M.bondSimpleGraph U).Preconnected)
    {st : UpState M} (h : M.ToyPlusStateInvariant U X st) (hf : st.focus = ∅)
    (h2 : ∀ n ∈ st.remaining ∩ U, M.degreeIn st.remaining n ≠ 2)
    (hSU : (st.remaining ∩ U).Nonempty) :
    (M.toyMainCandidates st.remaining U X).Nonempty := by
  by_contra hempty
  have he := Finset.not_nonempty_iff_eq_empty.mp hempty
  obtain ⟨x, hx⟩ := hX
  have hxS : x ∉ st.remaining := by
    intro hxS
    have hmem : x ∈ M.toyMainCandidates st.remaining U X :=
      Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxS, hXU hx⟩, Or.inl hx⟩
    rw [he] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨q, hq, hq3⟩ := M.toy_upper_boundary_degree hpath hacyclic hC htop hbottom
    hconn hSU (hXU hx) hxS
  have hq2 := M.toy_two_le_degree_noTop_at hC htop (h.noTop_of_focus_empty hf) hq
  have hqnot2 := h2 q hq
  have hmem : q ∈ M.toyMainCandidates st.remaining U X :=
    Finset.mem_filter.mpr ⟨hq, Or.inr (by omega)⟩
  rw [he] at hmem
  exact Finset.notMem_empty _ hmem

/-- A highest focused degree-four atom is the phase anchor. Any strict
descendant has an immediate parent that either survives in the focus or
has already created a fixed end at the descendant. -/
theorem ToyPlusStateInvariant.highest_four_mem_anchor {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} (hcover : U ∪ D = Finset.univ)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st : UpState M} (h : M.ToyPlusStateInvariant U X st) {n : M.Atom}
    (hn : M.IsHighestIn st.focus n) (h4 : M.degreeIn st.remaining n = 4) : n ∈ st.anchor := by
  rcases h.anchor_spec with ⟨ha, hf⟩ | ⟨a, ha, hf⟩
  · exact False.elim (Finset.notMem_empty n (hf ▸ hn.1))
  · have hdesc := (M.mem_descendantsIn (st.remaining ∩ U) a n).mp (hf ▸ hn.1)
    rcases hdesc.2 with heq | hprec
    · simp [ha, heq]
    · obtain ⟨p, hap, hpn⟩ := Relation.TransGen.tail'_iff.mp hprec
      have hpU : p ∈ U := by
        have hpUD : p ∈ U ∪ D := hcover ▸ Finset.mem_univ p
        rcases Finset.mem_union.mp hpUD with hpU | hpD
        · exact hpU
        · exact False.elim (hreverse p hpD n (Finset.mem_inter.mp hdesc.1).2 hpn)
      by_cases hpS : p ∈ st.remaining
      · have hpdesc : p ∈ M.descendantsIn (st.remaining ∩ U) a :=
          (M.mem_descendantsIn _ _ _).mpr
            ⟨Finset.mem_inter.mpr ⟨hpS, hpU⟩, Relation.reflTransGen_iff_eq_or_transGen.mp hap⟩
        exact False.elim (hn.2 p (hf ▸ hpdesc) (M.precedes_of_parent hpn))
      · have hthree := M.toy_degree_le_three_of_cut_neighbor hpath hacyclic hC htop hbottom
          (Finset.mem_inter.mp hdesc.1).1 hpS (Or.inl hpn)
        omega

/-- The source selection property retained at a surviving degree-four anchor. -/
def ToyPlusAnchorFourInvariant (M : RawIncidence) (X : Finset M.Atom) (st : UpState M) : Prop :=
  ∀ n, st.anchor = {n} → n ∈ st.remaining → M.degreeIn st.remaining n = 4 →
    M.IsLowestIn (st.remaining ∩ X) n

/-- The empty initial anchor satisfies its selection invariant. -/
theorem toyPlusAnchorFourInvariant_initial (M : RawIncidence) (X : Finset M.Atom) :
    M.ToyPlusAnchorFourInvariant X M.initialUpState := by
  intro n hn
  simp [initialUpState] at hn

/-- Shrinking the actual state preserves the selected lowest-X property of
any surviving anchor that still has degree four. -/
theorem ToyPlusAnchorFourInvariant.cut {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {X : Finset M.Atom} {st st' : UpState M}
    (h : M.ToyPlusAnchorFourInvariant X st) (hS : st'.remaining ⊆ st.remaining)
    (ha : st'.anchor = st.anchor) : M.ToyPlusAnchorFourInvariant X st' := by
  intro n han hn h4
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath (M.isRegular_of_isCMolecule hC) hS hn
  have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom st.remaining n
  have hold := h n (ha ▸ han) (hS hn) (by omega)
  exact ⟨Finset.mem_inter.mpr ⟨hn, (Finset.mem_inter.mp hold.1).2⟩,
    fun c hc => hold.2 c (Finset.mem_inter.mpr ⟨hS (Finset.mem_inter.mp hc).1,
      (Finset.mem_inter.mp hc).2⟩)⟩

/-- Every plus transition preserves the actual anchor's lowest-X property.
Empty-candidate selection is ruled out from the original connected carrier. -/
theorem ToyMainStep.plusAnchorFourInvariant {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} (hXU : X ⊆ U) (hX : X.Nonempty)
    (hconn : (M.bondSimpleGraph U).Preconnected)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (hmono : M.ToyPlusStateInvariant U X st.up)
    (h : M.ToyPlusAnchorFourInvariant X st.up) : M.ToyPlusAnchorFourInvariant X st'.up := by
  have shared (ha : st'.up.anchor = st.up.anchor) :=
    h.cut hpath hC htop hbottom step.remaining_subset ha
  cases step with
  | chooseI hk => cases hk
  | @choosePlus n _ _ _ _ hlow =>
      intro a ha haS ha4
      have heq : n = a := Finset.singleton_injective ha
      subst a
      have hn := Finset.mem_filter.mp hlow.1
      have hnX : n ∈ X := hn.2.resolve_right (by
        intro hn3
        change M.degreeIn st.up.remaining n = 4 at ha4
        omega)
      exact ⟨Finset.mem_inter.mpr ⟨haS, hnX⟩, fun c hc =>
        hlow.2 c (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1, hXU (Finset.mem_inter.mp hc).2⟩,
            Or.inl (Finset.mem_inter.mp hc).2⟩)⟩
  | choosePlusAny _ _ hf h2 hempty hn =>
      have hne := M.toyPlus_candidates_nonempty hpath hacyclic hC htop hbottom
        hXU hX hconn hmono hf h2 ⟨_, hn.1⟩
      exact False.elim (hne.ne_empty hempty)
  | cutTwoPlus | nextAnchor | finalLowerSingle =>
      intro n hn
      simp at hn
  | upperSingle | upperPair | upperSplitPair | greedy | resumeUpper | beginFinalLower => exact shared rfl

/-- The original positive cross-bond carrier supplies an actual atom of `X`. -/
theorem ToyModelIPlus.X_nonempty {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho) :
    (M.toyX orientation U D).Nonempty := by
  obtain ⟨e, he⟩ := model.cross_nonempty hpos
  have hp := ((M.mem_toyCrossBonds orientation U D e).mp he).1
  exact ⟨orientation.parentAtom e, (M.mem_toyX orientation U D _).mpr
    ⟨hp, e, (M.mem_toyCrossAt orientation U D _ e).mpr ⟨he, rfl⟩⟩⟩

/-- Both proved anchor and MONO properties hold at every actual plus pre-state. -/
theorem ToyMainRun.plus_anchorFour_entries {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {U D X : Finset M.Atom}
    (hdis : Disjoint U D) (hXeq : X = M.toyX orientation U D)
    (hX : X.Nonempty) (hconn : (M.bondSimpleGraph U).Preconnected)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D X st steps fin)
    (hmono : M.ToyPlusStateInvariant U X st.up)
    (hanchor : M.ToyPlusAnchorFourInvariant X st.up) :
    ∀ entry ∈ steps, M.ToyPlusStateInvariant U X entry.1.up ∧
      M.ToyPlusAnchorFourInvariant X entry.1.up := by
  have hXU : X ⊆ U := by
    intro n hn
    rw [hXeq] at hn
    exact ((M.mem_toyX orientation U D n).mp hn).1
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact ⟨hmono, hanchor⟩
      · exact ih (hstep.plusStateInvariant hpath hacyclic hC htop hbottom orientation hdis hXeq hreverse hmono)
          (hstep.plusAnchorFourInvariant hpath hacyclic hC htop hbottom hXU hX hconn hmono hanchor)
          entry htail

/-- A plus four marker is the highest focused atom and has actual degree four;
the degree-two priority constructor cannot contribute such a marker. -/
theorem ToyMainStep.fourMarker_spec_modelIPlus {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    {n : M.Atom} (hn : op.fourMarker st.up = some n) :
    M.IsHighestIn st.up.focus n ∧ M.degreeIn st.up.remaining n = 4 := by
  cases step with
  | chooseI hk => cases hk
  | cutTwoPlus _ _ _ _ h2 =>
      simp only [ToyMainAction.fourMarker] at hn
      split at hn
      · cases hn
        omega
      · cases hn
  | upperSingle _ hhigh _ =>
      simp only [ToyMainAction.fourMarker] at hn
      split at hn
      · cases hn
        exact ⟨hhigh, by assumption⟩
      · cases hn
  | upperSplitPair _ hhigh _ _ _ h4 =>
      simp only [ToyMainAction.fourMarker, Option.some.injEq] at hn
      subst n
      exact ⟨hhigh, h4⟩
  | _ => simp [ToyMainAction.fourMarker] at hn

/-- Every actual plus four-event marker is an original childless atom of X.
The statement is pointwise on the recorded atoms, before any cardinality bound. -/
theorem toyModelIPlus_fourMarkers_childless (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    ∀ n ∈ toyMainFourMarkers steps, n ∈ M.toyX orientation U D ∧
      ∀ c ∈ M.toyX orientation U D, ¬ M.Parent n c := by
  intro n hn
  obtain ⟨entry, hentry, hmark⟩ := List.mem_filterMap.mp hn
  obtain ⟨next, step⟩ := run.entry_step entry hentry
  have hinv := run.plus_anchorFour_entries hpath hacyclic model.1.cMolecule htop hbottom
    orientation model.1.disjoint rfl (model.X_nonempty hpos) model.1.upperTree.connected.preconnected
    model.1.noReverseParent
    (M.toyPlusStateInvariant_initial hpath hacyclic htop hbottom model.1.full U _)
    (M.toyPlusAnchorFourInvariant_initial _) entry hentry
  obtain ⟨hhigh, h4⟩ := step.fourMarker_spec_modelIPlus hmark
  have hnAnchor := hinv.1.highest_four_mem_anchor hpath hacyclic model.1.cMolecule htop hbottom
    model.1.cover model.1.noReverseParent hhigh h4
  have ha : entry.1.up.anchor = {n} := by
    rcases hinv.1.anchor_spec with ⟨ha, _⟩ | ⟨a, ha, _⟩
    · rw [ha] at hnAnchor
      exact False.elim (Finset.notMem_empty _ hnAnchor)
    · have hna : n = a := Finset.mem_singleton.mp (ha ▸ hnAnchor)
      simpa [hna] using ha
  have hlow := hinv.2 n ha (Finset.mem_inter.mp (hinv.1.focus_subset hhigh.1)).1 h4
  exact ⟨(Finset.mem_inter.mp hlow.1).2,
    M.toy_lowest_four_childless hpath hacyclic model.1.cMolecule htop hbottom hlow h4⟩

/-- Actual degree-four events inject into the original induced components
of X through their removed-atom markers and the proved childless-atom map. -/
theorem toyModelIPlus_fourMarkers_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    (toyMainFourMarkers steps).length ≤ M.bondComponentNumber (M.toyX orientation U D) := by
  have hn := run.removed_marker_nodup model.1.disjoint
    (by simp [toyMainInitial, initialUpState])
    (fun entry => entry.2.fourMarker entry.1.up)
    (fun _ _ _ hm => ToyMainAction.fourMarker_mem_atoms hm)
  change (toyMainFourMarkers steps).Nodup at hn
  have hsub : (toyMainFourMarkers steps).toFinset ⊆
      (M.toyX orientation U D).filter (fun n => ∀ c ∈ M.toyX orientation U D, ¬ M.Parent n c) := by
    intro n hn
    exact Finset.mem_filter.mpr
      (M.toyModelIPlus_fourMarkers_childless hpath hacyclic htop hbottom model hpos run n
        (List.mem_toFinset.mp hn))
  have hchild : ∀ n ∈ M.toyX orientation U D, ∀ a ∈ M.toyX orientation U D,
      ∀ b ∈ M.toyX orientation U D, M.Parent n a → M.Parent n b → a = b := by
    intro n hn a ha b hb hna hnb
    exact M.toyX_child_unique hpath hacyclic model.1.cMolecule hbottom orientation model.1.disjoint
      hn ha hb hna hnb
  calc
    (toyMainFourMarkers steps).length = (toyMainFourMarkers steps).toFinset.card :=
      (List.toFinset_card_of_nodup hn).symm
    _ ≤ ((M.toyX orientation U D).filter
      fun n => ∀ c ∈ M.toyX orientation U D, ¬ M.Parent n c).card := Finset.card_le_card hsub
    _ ≤ M.bondComponentNumber (M.toyX orientation U D) := M.toy_childless_card_le_components _ hchild

/-- The actual four-output count plus all split-pair exceptions is bounded
by the original component count of X. This is stronger than each separate
bound used in equations (11.6) and (11.7). -/
theorem toyModelIPlus_four_and_split_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) +
      (steps.filter fun entry => entry.2.isSplitPair).length ≤
      M.bondComponentNumber (M.toyX orientation U D) := by
  have hbound := M.toyModelIPlus_fourMarkers_bound hpath hacyclic htop hbottom model hpos run
  rw [M.toyMainFourMarkers_length hpath model.1.cMolecule] at hbound
  rw [(M.toyModelIPlus_refinement_counts hpath hacyclic htop hbottom model run).2]
  exact hbound

end Boltzmann.Molecule.RawIncidence
