module

public import Boltzmann.Estimates.Prop1217ActualInitialLinkPositionGain
public import Boltzmann.Molecule.Cutting.Prop123Links

/-!
# The original link factor read at the variables of cut ports

Definition 8.12 identifies variables on one maximal ov-segment. Use the
existing Definition 9.4 LinksEdges relation to read the SAME original link
identity at those variables. This changes no physical coordinates or
history, and agrees exactly with the original bottom-end link relation.
Regular contact constraints identify both endpoint phases and the exact
printed distance-factor relation, without a near-distance assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Definition 9.4's inherited link reader, with all physical variables
and both history fields copied literally from the supplied source. -/
noncomputable def q1217_inherited_link_splittingData
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (links : InitialLinkData M) : M.SplittingData d :=
  { D with
    initialLink := LinksEdges links
    initialLink_symm := fun _ _ linked => linked.symm }

/-- The inherited reader leaves every physical variable and actual
history field unchanged. Its edge relation is the existing Definition 9.4. -/
theorem q1217_inherited_link_readers
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) (links : InitialLinkData M) :
    let inherited := q1217_inherited_link_splittingData D links
    inherited.eps = D.eps ∧ inherited.x = D.x ∧ inherited.v = D.v ∧
      inherited.t = D.t ∧ inherited.layer = D.layer ∧
      inherited.precedesCut = D.precedesCut ∧ inherited.freeEndOrBondIn = D.freeEndOrBondIn ∧
      ∀ e f, inherited.initialLink e f ↔ LinksEdges links e f := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl⟩

/-- On genuine bottom ends, inherited variable links are exactly the
original link-pair finite set: no new initial link is introduced. -/
theorem q1217_linksEdges_bottom_iff
    {M : RawIncidence} (path : M.LinePathWellFormed) (links : InitialLinkData M)
    (first second : M.BottomEnd) :
    LinksEdges links first.val second.val ↔ Sym2.mk first second ∈ links.linkPairFinset := by
  constructor
  · rintro ⟨b, c, link, hb, hc, linked, sameB, sameC⟩
    have bottomB : first = (⟨b, hb⟩ : M.BottomEnd) := by
      apply path.lineEnds.lineEquivBottomEnd.symm.injective
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment sameB
    have bottomC : second = (⟨c, hc⟩ : M.BottomEnd) := by
      apply path.lineEnds.lineEquivBottomEnd.symm.injective
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment sameC
    apply (links.mem_linkPairFinset _).mpr
    exact ⟨link, by simpa only [bottomB, bottomC] using linked⟩
  · intro linked
    obtain ⟨link, ends⟩ := (links.mem_linkPairFinset _).mp linked
    exact ⟨first.val, second.val, link, first.property, second.property, ends,
      M.sameMaximalOvSegment_refl _, M.sameMaximalOvSegment_refl _⟩

/-- When D reads the actual original bottom links, the inherited reader
agrees with D on every original bottom pair in both directions. -/
theorem q1217_inherited_link_original_bottom
    {M : RawIncidence} (path : M.LinePathWellFormed) {d : ℕ}
    (D : M.SplittingData d) (links : InitialLinkData M)
    (original : ∀ e f : M.BottomEnd, D.initialLink e.val f.val ↔
      Sym2.mk e f ∈ links.linkPairFinset) (first second : M.BottomEnd) :
    (q1217_inherited_link_splittingData D links).initialLink first.val second.val ↔
      D.initialLink first.val second.val :=
  (q1217_linksEdges_bottom_iff path links first second).trans (original first second).symm

/-- The same raw original link identity supplies the cut-port phases
and exactly the same printed factor relation, including its far branch. -/
theorem q1217_inherited_link_original_factor
    {M : RawIncidence} (path : M.LinePathWellFormed) {d : ℕ}
    (D : M.SplittingData d) (links : InitialLinkData M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (e f : M.Edge) (linked : (q1217_inherited_link_splittingData D links).initialLink e f) :
    ∃ (first second : M.BottomEnd) (link : M.Link),
      links.linkEnds link = Sym2.mk first second ∧
      M.SameMaximalOvSegment e first.val ∧ M.SameMaximalOvSegment f second.val ∧
      (D.x e, D.v e) = (D.x first.val, D.v first.val) ∧
      (D.x f, D.v f) = (D.x second.val, D.v second.val) ∧
      (∀ value, InitialLinkDistanceFactorRelation d D.eps (dist (D.x e) (D.x f)) value ↔
        InitialLinkDistanceFactorRelation d D.eps (dist (D.x first.val) (D.x second.val)) value) ∧
      ∀ convention, initialLinkDistanceFactor convention d D.eps (dist (D.x e) (D.x f)) =
        initialLinkDistanceFactor convention d D.eps (dist (D.x first.val) (D.x second.val)) := by
  obtain ⟨b, c, link, hb, hc, original, sameB, sameC⟩ := linked
  have first := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations D.eps ((fun edge => (D.x edge, D.v edge)), D.t) regular sameB
  have second := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations D.eps ((fun edge => (D.x edge, D.v edge)), D.t) regular sameC
  have firstX : D.x e = D.x b := congrArg Prod.fst first
  have secondX : D.x f = D.x c := congrArg Prod.fst second
  refine ⟨⟨b, hb⟩, ⟨c, hc⟩, link, original, sameB, sameC, first, second, ?_, ?_⟩
  · intro value
    rw [firstX, secondX]
  · intro convention
    rw [firstX, secondX]

end Boltzmann.HardSphere
