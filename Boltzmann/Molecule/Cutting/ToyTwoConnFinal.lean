module

public import Boltzmann.Molecule.Cutting.ToyTwoConnLowerRun
public import Boltzmann.Molecule.Cutting.ToyUpCount

/-!
# Model III: the transition from lower cutting to the final UP run

The upper phase uses the existing UP invariant on the original ambient
carrier. Its initial no-top-fixed-end assertion is derived from the actual
lower run; it is not an additional hypothesis on the resulting molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The appropriate proved invariant for each of the two actual phases. -/
structure ToyTwoConnStateInvariant (M : RawIncidence) (U D : Finset M.Atom)
    (st : ToyTwoConnState M) : Prop where
  carrier : M.ToyTwoConnCarrierInvariant U D st
  lower : st.stage = .lower → M.ToyTwoConnLowerTreeInvariant U D st
  upper : st.stage = .upper → M.UpInvariant st.up ∧ M.MonoProperty st.up

/-- Fullness and the original layer cover establish the initial invariant. -/
theorem toyTwoConn_initial_stateInvariant (M : RawIncidence)
    (U D : Finset M.Atom) (hcover : U ∪ D = Finset.univ) (hfull : M.IsFull) :
    M.ToyTwoConnStateInvariant U D M.toyTwoConnInitial :=
  ⟨M.toyTwoConn_initial_carrierInvariant U D hcover,
    fun _ => M.toyTwoConn_initial_lowerTreeInvariant U D hcover hfull,
    by intro h; cases h⟩

/-- Every actual transition preserves the invariant for its resulting phase. -/
theorem ToyTwoConnStep.stateInvariant
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnStateInvariant U D st) :
    M.ToyTwoConnStateInvariant U D st' := by
  have hcarrier := step.carrierInvariant hinv.carrier
  refine ⟨hcarrier, ?_, ?_⟩
  · intro hnext
    have hstage := step.lower_of_next_lower hnext
    exact step.lowerTreeInvariant hpath hacyclic htop hbottom hmodel
      hstage (hinv.lower hstage) hnext
  · intro hnext
    cases step with
    | lowerTwo | lowerChooseThree | lowerChooseAny | lowerSingle | lowerPair => cases hnext
    | finishLower hs _ _ =>
        have hS : st.up.remaining ∩ U = st.up.remaining :=
          Finset.inter_eq_left.mpr (hcarrier.upperRemaining rfl)
        have hnoTop := (hinv.lower hs).noTop
        rw [hS] at hnoTop
        refine ⟨⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩, ?_⟩, ?_⟩
        · intro n hn
          exact False.elim (Finset.singleton_ne_empty n hn.symm)
        · constructor
          · intro p hp
            simp at hp
          · simpa only [MonoProperty, Finset.sdiff_self, Finset.sdiff_empty] using hnoTop
    | upper hs upstep =>
        have hprevious := hinv.upper hs
        exact ⟨upstep.upInvariant hprevious.1,
          M.monoProperty_step hpath hacyclic (M.isRegular_of_isCMolecule hmodel.cMolecule)
            htop hbottom upstep hprevious.1 hprevious.2⟩

/-- Every recorded pre-state satisfies the invariant of its actual phase. -/
theorem ToyTwoConnRun.stateInvariant_entries
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnStateInvariant U D st) :
    ∀ entry ∈ steps, M.ToyTwoConnStateInvariant U D entry.1 := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hinv
      · exact ih (step.stateInvariant hpath hacyclic htop hbottom hmodel hinv) e he

/-- The final state also satisfies the invariant for its resulting phase. -/
theorem ToyTwoConnRun.stateInvariant_final
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnStateInvariant U D st) :
    M.ToyTwoConnStateInvariant U D fin := by
  induction run with
  | nil => exact hinv
  | cons step run ih => exact ih (step.stateInvariant hpath hacyclic htop hbottom hmodel hinv)

/-- In either phase every nonempty actual cut is elementary. -/
theorem ToyTwoConnStep.pieceIsElementary
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnStateInvariant U D st) (hA : A.Nonempty) :
    M.PieceIsElementary st.up.remaining A := by
  cases hstage : st.stage with
  | lower =>
      rcases step.lower_piece_shape hpath hacyclic htop hbottom hmodel hstage
        (hinv.lower hstage) hA with h3 | h4 | h33
      · exact M.pieceIsElementary_of_pieceIsThree h3
      · exact M.pieceIsElementary_of_pieceIsFour h4
      · exact M.pieceIsElementary_of_pieceIsThirtyThree h33
  | upper =>
      cases step with
      | lowerTwo hs | lowerChooseThree hs | lowerChooseAny hs | lowerSingle hs | lowerPair hs | finishLower hs =>
          rw [hstage] at hs
          cases hs
      | upper hs upstep =>
          exact M.upStep_pieceIsElementary hpath hacyclic (M.isRegular_of_isCMolecule hmodel.cMolecule)
            htop hbottom hmodel.noTwoOvSegments upstep (hinv.upper hs).1 (hinv.upper hs).2 hA

/-- Every nonempty output in an actual two-phase run is elementary. -/
theorem ToyTwoConnRun.pieceIsElementary_entries
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnStateInvariant U D st) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2 := by
  induction run with
  | nil => simp
  | cons step run ih =>
      intro e he hne
      rcases List.mem_cons.mp he with rfl | he
      · exact step.pieceIsElementary hpath hacyclic htop hbottom hmodel hinv hne
      · exact ih (step.stateInvariant hpath hacyclic htop hbottom hmodel hinv) e he hne

/-- Proposition 11.22: every actual nonempty output is elementary. -/
theorem toyTwoConn_refinement_elementary
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsElementary entry.1.up.remaining entry.2 :=
  run.pieceIsElementary_entries hpath hacyclic htop hbottom hmodel
    (M.toyTwoConn_initial_stateInvariant U D hmodel.cover hmodel.full)

end Boltzmann.Molecule.RawIncidence
