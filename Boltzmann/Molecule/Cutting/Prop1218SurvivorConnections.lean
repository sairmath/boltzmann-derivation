module

public import Boltzmann.Molecule.Cutting.Prop1218SurvivorUDGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLowerAlternative

/-!
# Original UD connections survive the same actual cleanup

An upper endpoint survives and keeps its exact bond port form, so every
original UD segment remains intact and its lower endpoint also survives.
The cleanup's actual lower-component alternative makes every surviving UD
connection good in the current state. Thus the original good-UD source
count cannot decrease; no equality of old and post-cut paths is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Exact surviving upper bond ports keep the entire original crossing
segment intact, including its original lower endpoint. -/
theorem p1218_survivor_udConnection
    (U : M.proposition1217UD) (S : Finset M.Atom) (inside : S ⊆ U.state)
    (keep : U.upper ⊆ S)
    (forms : ∀ p : M.Port, M.portAtom p ∈ S → M.portForm S p = M.portForm U.state p)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e) :
    M.proposition1217IsUDConnection (U.retain S inside) e := by
  obtain ⟨intact, x, upper, y, lower, via⟩ := connection
  have bond : M.edgeForm e = .bond := via.elim (fun h => h.1) (fun h => h.1)
  have atUpper : ∃ p : M.Port, M.portAtom p = x ∧ M.portEdge p = e := by
    rcases via with forward | backward
    · obtain ⟨p, owner, _side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp forward.2.1
      exact ⟨p, owner, edge⟩
    · obtain ⟨p, owner, _side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp backward.2.2
      exact ⟨p, owner, edge⟩
  obtain ⟨p, owner, edge⟩ := atUpper
  have original : M.portForm U.state p = .bond := by
    rw [M.portForm_of_intact (show M.SegmentIntact U.state (M.portEdge p) by rwa [edge]), edge, bond]
  have current : M.portForm S p = .bond := (forms p (owner.symm ▸ keep upper)).trans original
  have currentIntact : M.SegmentIntact S e := by
    by_contra broken
    have portBroken : ¬ M.SegmentIntact S (M.portEdge p) := by rwa [edge]
    rcases M.portForm_of_broken portBroken with fixed | free
    · rw [current] at fixed
      cases fixed
    · rw [current] at free
      cases free
  have lowerSegment : y ∈ M.segmentAtoms e := (p1218_endpoints_mem_segmentAtoms via).2
  exact ⟨currentIntact, x, Finset.mem_inter.mpr ⟨upper, keep upper⟩,
    y, Finset.mem_inter.mpr ⟨lower, currentIntact lowerSegment⟩, via⟩

/-- The strong alternative on actual current lower components makes
every actual UD connection good using surviving component paths. -/
theorem p1218_current_alternative_all_connections_good
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (alternative : ∀ K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower,
      2 ≤ (M.udIntactBondsBetween hbond U.state K U.upper).card ∨
        (M.udIntactBondsBetween hbond U.state K U.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn U.state n = 3)
    {e : M.Edge} (connection : M.proposition1217IsUDConnection U e) :
    M.proposition1217IsGoodUDConnection U e := by
  classical
  have originalConnection := connection
  obtain ⟨_intact, x, upper, b, lower, via⟩ := connection
  have endpoint : M.proposition1217LowerEndpoint U e b := ⟨lower, x, upper, via⟩
  let K := M.proposition1218StageTwoLowerComponent U.state U.lower b
  have member : K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower :=
    (p1218_mem_lowerComponents U.state U.lower K).mpr ⟨b, lower, rfl⟩
  have inside : K ⊆ U.lower := p1218_lowerComponent_subset U.state U.lower b
  have same (a : M.Atom) (present : a ∈ K) : M.proposition1217SameLowerComponent U a b :=
    ⟨inside present, lower, M.sameBondComponentWithin_of_postCutSameComponentWithin
      ((p1218_mem_lowerComponent_iff lower (inside present)).mp present)⟩
  have other (f : M.BondEdge) (attached : f ∈ M.udIntactBondsBetween hbond U.state K U.upper)
      (different : f.val ≠ e) : M.proposition1217IsGoodUDConnection U e := by
    have intact := ((M.ud_mem_udIntactBondsBetween hbond U.state K U.upper f).mp attached).2
    obtain ⟨n, nK, y, yUpper, fVia⟩ := M.ud_bondBetween_of_mem_udIntactBondsBetween hbond attached
    have fEndpoint : M.proposition1217LowerEndpoint U f.val n :=
      ⟨inside nK, y, yUpper, fVia.elim Or.inr Or.inl⟩
    have fConnection : M.proposition1217IsUDConnection U f.val :=
      ⟨intact, y, yUpper, n, inside nK, fVia.elim Or.inr Or.inl⟩
    exact ⟨originalConnection, Or.inl ⟨f.val, different, fConnection,
      b, n, endpoint, fEndpoint, proposition1217_sameLowerComponent_symm (same n nK)⟩⟩
  rcases alternative K member with two | ⟨_one, n, nK, three⟩
  · obtain ⟨f, fIn, g, gIn, different⟩ := Finset.one_lt_card.mp (by omega :
      1 < (M.udIntactBondsBetween hbond U.state K U.upper).card)
    by_cases equal : f.val = e
    · exact other g gIn (fun h => different (Subtype.ext (equal.trans h.symm)))
    · exact other f fIn equal
  · exact ⟨originalConnection, Or.inr ⟨b, endpoint, n, same n nK, three⟩⟩

/-- The same survivor cleanup retains at least the original good-UD
count, using its generated current strong component alternative. -/
theorem p1218_survivor_goodUD_card_le
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (S : Finset M.Atom) (inside : S ⊆ U.state) (keep : U.upper ⊆ S)
    (forms : ∀ p : M.Port, M.portAtom p ∈ S → M.portForm S p = M.portForm U.state p) :
    let V := U.retain S inside
    (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (M.udIntactBondsBetween hbond V.state K V.upper).card ∨
        (M.udIntactBondsBetween hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn V.state n = 3) →
    (M.proposition1218GoodUDConnections U).card ≤ (M.proposition1218GoodUDConnections V).card := by
  classical
  intro V alternative
  apply Finset.card_le_card
  intro e member
  have connection := p1218_survivor_udConnection U S inside keep forms
    (Finset.mem_filter.mp member).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    p1218_current_alternative_all_connections_good hbond V alternative connection⟩

end Boltzmann.Molecule.RawIncidence
