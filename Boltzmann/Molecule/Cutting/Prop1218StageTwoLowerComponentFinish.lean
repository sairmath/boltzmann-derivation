module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentDown
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerOrder

/-!
# Finishing one actual lower component with its exact Four cost

Choose a highest atom of the whole current lower carrier and retain its
actual ordinary component C. If C is nonfull, the source degree bounds
supply a degree-three atom, and the existing component-local DOWN removes
C with no Four output.

If C is full, its highest atom is first cut as an actual Four singleton.
The highest-lower rule preserves the no-bottom condition. Actual degree-two
cleanup stays in C by outside-degree preservation; the original component's
removed atom then supplies the restart condition for component-local DOWN.
The whole resulting run has exactly one Four, and its endpoint is the
original whole state minus the same C.

No component cost, mark, execution or output shape is a caller premise.
The full branch's initial Four is retained explicitly; only its later DOWN
suffix has a ComponentDownTrace. No whole-stage completion or rho gain is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Finish the actual component of a highest lower atom. Exactly the
initially full components cost one Four; all other outputs are Two, Three
or ThirtyThreeA in their recorded whole pre-states. -/
theorem p1218_lowerComponent_finish_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {n : M.Atom} (highest : M.IsHighestIn U.lower n) :
    let C := M.proposition1218StageTwoLowerComponent U.state U.lower n
    ∃ P : M.proposition1217Run,
      P.start = U.state ∧ P.remaining = U.state \ C ∧
      (∀ sa ∈ P.steps, sa.2 ⊆ C) ∧
      M.NoCBottomFixedEndIn P.remaining (U.lower ∩ P.remaining) ∧
      (∀ a ∈ U.lower ∩ P.remaining, M.degreeIn P.remaining a ≠ 2) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      P.fourCount = if M.r106IsFullIn U.state C then 1 else 0 := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower n
  have inLower : C ⊆ U.lower := p1218_lowerComponent_subset _ _ _
  have nC : n ∈ C := p1218_lowerComponent_self highest.1
  have nState : n ∈ U.state := proposition1217_lower_subset_state U highest.1
  by_cases full : M.r106IsFullIn U.state C
  · have headFour : M.PieceIsFour U.state {n} :=
      M.pieceIsFour_of_degreeIn_eq_four hpath hreg (full n nC)
    have headElementary : M.PieceIsElementary U.state {n} :=
      M.pieceIsElementary_of_pieceIsFour headFour
    have noBottomAfter := p1218_noBottom_erase_highest_lower hpath noBottom highest
    have lowerAfter : U.lower.erase n ⊆ U.state.erase n := by
      intro a ha
      obtain ⟨different, lower⟩ := Finset.mem_erase.mp ha
      exact Finset.mem_erase.mpr
        ⟨different, proposition1217_lower_subset_state U lower⟩
    obtain ⟨cuts, T, Q, cleanup, nextTerminal, nextNoBottom, qstart, qend, qsteps,
      qfour, _, qtwo⟩ := proposition1218_stageTwo_cleanup_exists hpath hacyclic hreg
        htop hbottom (U.state.erase n) (U.lower.erase n) lowerAfter noBottomAfter
    have outsideDegree : ∀ {V : Finset M.Atom}, V ⊆ U.state → U.state \ C ⊆ V →
        ∀ {a : M.Atom}, a ∈ U.lower \ C → M.degreeIn V a = M.degreeIn U.state a :=
      fun {_} subset keep {_} member =>
        p1218_component_outside_degree hpath hno subset keep member
    have keepAfter : U.state \ C ⊆ U.state.erase n := by
      intro a ha
      obtain ⟨state, outside⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_erase.mpr ⟨?_, state⟩
      intro equal
      exact outside (equal.symm ▸ nC)
    obtain ⟨localCleanup, keepT⟩ := p1218_component_cleanup_local outsideDegree terminal
      (Finset.erase_subset n U.lower) cleanup (Finset.erase_subset n U.state) keepAfter
    have cleanupCuts := p1218_component_cleanup_cuts localCleanup
    have qcuts : ∀ sa ∈ Q.steps, sa.2 ⊆ C := by
      intro sa member
      rw [qsteps] at member
      exact cleanupCuts sa member
    have subsetT : T ⊆ U.state.erase n := cleanup.remaining_subset
    have lowerEq : U.lower.erase n ∩ T = U.lower ∩ T := by
      ext a
      constructor
      · intro ha
        obtain ⟨lower, member⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase lower, member⟩
      · intro ha
        obtain ⟨lower, member⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (subsetT member)).1, lower⟩, member⟩
    rw [lowerEq] at nextNoBottom nextTerminal
    have removed : (C \ T).Nonempty := by
      refine ⟨n, Finset.mem_sdiff.mpr ⟨nC, ?_⟩⟩
      intro member
      exact (Finset.mem_erase.mp (subsetT member)).1 rfl
    obtain ⟨D, dstart, dend, _, dcuts, finalNoBottom, finalTerminal, dshapes, dfour, _⟩ :=
      p1218_component_down_core hpath hacyclic hreg htop hbottom hnoTwo hno inLower
        (p1218_lowerComponent_preconnected highest.1) p1218_component_parentClosed
        (fun {_} subset {_} {_} member partner adjacent =>
          p1218_component_ovNeighbour hpath hno subset member partner adjacent.symm)
        outsideDegree terminal T (subsetT.trans (Finset.erase_subset n U.state)) keepT
        nextNoBottom nextTerminal (Or.inr removed)
    have compatible : D.start = Q.remaining := dstart.trans qend.symm
    let tail := Q.appendRun D compatible
    have tailStart : tail.start = U.state \ {n} := by
      change Q.start = U.state \ {n}
      simpa only [Finset.sdiff_singleton_eq_erase] using qstart
    have tailFour : tail.fourCount = 0 := by
      change (Q.appendRun D compatible).fourCount = 0
      rw [proposition1217Run.appendRun_fourCount, qfour, dfour, Nat.zero_add]
    let P := M.p1218_prependSingleton U.state n tail tailStart nState headElementary
    have rest : P.remaining = D.remaining :=
      (p1218_prependSingleton_remaining U.state n tail tailStart nState headElementary).trans
        (Q.appendRun_remaining D compatible)
    have four : P.fourCount = 1 := by
      change List.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2))
        ((U.state, {n}) :: tail.steps) = 1
      rw [List.countP_cons]
      change tail.fourCount + (if decide (M.PieceIsFour U.state {n}) then 1 else 0) = 1
      simp [headFour, tailFour]
    refine ⟨P, rfl, rest.trans dend, ?_, ?_, ?_, ?_, ?_⟩
    · intro sa member
      change sa ∈ (U.state, {n}) :: (Q.steps ++ D.steps) at member
      rcases List.mem_cons.mp member with rfl | member
      · exact Finset.singleton_subset_iff.mpr nC
      · rcases List.mem_append.mp member with member | member
        · exact qcuts sa member
        · exact dcuts sa member
    · simpa only [rest] using finalNoBottom
    · simpa only [rest] using finalTerminal
    · intro sa member
      change sa ∈ (U.state, {n}) :: (Q.steps ++ D.steps) at member
      rcases List.mem_cons.mp member with rfl | member
      · exact Or.inr (Or.inr (Or.inl headFour))
      · rcases List.mem_append.mp member with member | member
        · exact Or.inl (qtwo sa member)
        · rcases dshapes sa member with two | three | pair
          · exact Or.inl two
          · exact Or.inr (Or.inl three)
          · exact Or.inr (Or.inr (Or.inr pair))
    · change P.fourCount = if M.r106IsFullIn U.state C then 1 else 0
      simpa only [ite_eq_left full] using four
  · have mark : ∃ a ∈ C, M.degreeIn U.state a = 3 := by
      have notFull : ¬ ∀ a ∈ C, M.degreeIn U.state a = 4 := full
      push Not at notFull
      obtain ⟨a, member, notFour⟩ := notFull
      have lower := inLower member
      have minimum := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
        (proposition1217_lower_subset_state U lower) lower noBottom
      have maximum := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state a
      have notTwo := terminal a lower
      exact ⟨a, member, by omega⟩
    obtain ⟨P, start, endpoint, _, cuts, finalNoBottom, finalTerminal, shapes, four, _⟩ :=
      proposition1218_stageTwo_component_down_exists hpath hacyclic hreg htop hbottom
        hnoTwo hno noBottom terminal highest.1 mark
    refine ⟨P, start, endpoint, cuts, finalNoBottom, finalTerminal, ?_, ?_⟩
    · intro sa member
      rcases shapes sa member with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
    · change P.fourCount = if M.r106IsFullIn U.state C then 1 else 0
      simpa only [ite_eq_right full] using four

end Boltzmann.Molecule.RawIncidence
