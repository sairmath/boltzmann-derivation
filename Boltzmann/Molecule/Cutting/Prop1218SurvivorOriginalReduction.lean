module

public import Boltzmann.Molecule.Cutting.Prop1218SurvivorConnections

/-!
# Original Reduction 2 on the actual cleanup survivor

The cleanup's actual lower-component alternative gives original ambient
component witnesses by forgetting only the current intactness restriction.
Exact surviving upper ports retain all original good crossings, and the
same upper full-component budget is unchanged. This supplies original
Reduction 2 for subsequent source stages under the prescribed D.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The strong actual lower-component alternative implies the original
Reduction 2 component condition on that very state. -/
theorem p1218_current_alternative_lower_components
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    (alternative : ∀ K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower,
      2 ≤ (M.udIntactBondsBetween hbond U.state K U.upper).card ∨
        (M.udIntactBondsBetween hbond U.state K U.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn U.state n = 3) :
    M.proposition1217LowerComponentsCondition U := by
  classical
  intro b lower
  let K := M.proposition1218StageTwoLowerComponent U.state U.lower b
  have member : K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower :=
    (p1218_mem_lowerComponents U.state U.lower K).mpr ⟨b, lower, rfl⟩
  have inside : K ⊆ U.lower := p1218_lowerComponent_subset U.state U.lower b
  have same (a : M.Atom) (present : a ∈ K) : M.proposition1217SameLowerComponent U a b :=
    ⟨inside present, lower, M.sameBondComponentWithin_of_postCutSameComponentWithin
      ((p1218_mem_lowerComponent_iff lower (inside present)).mp present)⟩
  have endpoint (f : M.BondEdge) (attached : f ∈ M.udIntactBondsBetween hbond U.state K U.upper) :
      ∃ n : M.Atom, M.proposition1217LowerEndpoint U f.val n ∧
        M.proposition1217SameLowerComponent U n b := by
    obtain ⟨n, nK, y, yUpper, via⟩ := M.ud_bondBetween_of_mem_udIntactBondsBetween hbond attached
    exact ⟨n, ⟨inside nK, y, yUpper, via.elim Or.inr Or.inl⟩, same n nK⟩
  rcases alternative K member with two | ⟨one, n, nK, three⟩
  · obtain ⟨f, fIn, g, gIn, different⟩ := Finset.one_lt_card.mp (by omega :
      1 < (M.udIntactBondsBetween hbond U.state K U.upper).card)
    exact Or.inl ⟨f.val, g.val, fun equal => different (Subtype.ext equal),
      endpoint f fIn, endpoint g gIn⟩
  · have nonempty : (M.udIntactBondsBetween hbond U.state K U.upper).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨f, fIn⟩ := nonempty
    exact Or.inr ⟨⟨f.val, endpoint f fIn⟩, n, same n nK, three⟩

/-- The same actual survivor has original Reduction 2 with unchanged
rho and full-component constant, without a native splitting datum. -/
theorem p1218_survivor_original_reductionTwo
    (hbond : M.BondOrientationWellFormed) (U : M.proposition1217UD)
    {rho cFive : ℝ} (reduction : M.proposition1217ReductionTwo hbond U rho cFive)
    (S : Finset M.Atom) (inside : S ⊆ U.state) (keep : U.upper ⊆ S)
    (forms : ∀ p : M.Port, M.portAtom p ∈ S → M.portForm S p = M.portForm U.state p) :
    let V := U.retain S inside
    (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (M.udIntactBondsBetween hbond V.state K V.upper).card ∨
        (M.udIntactBondsBetween hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn V.state n = 3) →
    M.proposition1217ReductionTwo hbond V rho cFive := by
  classical
  intro V alternative
  refine ⟨p1218_survivor_partition_canonical U reduction.canonical S inside forms, ?_,
    p1218_current_alternative_lower_components hbond V alternative, ?_⟩
  · have same := p1218_survivor_full_upper_eq U S inside keep forms
    exact (Nat.cast_le.mpr same.le).trans reduction.fullComponents
  · obtain ⟨E, count, good⟩ := reduction.connections
    have source : E ⊆ M.proposition1218GoodUDConnections U := by
      intro e member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good e member⟩
    have survives := p1218_survivor_goodUD_card_le hbond U S inside keep forms alternative
    exact ⟨M.proposition1218GoodUDConnections V,
      count.trans (Nat.cast_le.mpr ((Finset.card_le_card source).trans survives)),
      fun _ member => (Finset.mem_filter.mp member).2⟩

end Boltzmann.Molecule.RawIncidence
