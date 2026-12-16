module

public import Boltzmann.Molecule.Cutting.ToyTwoConnFinal
public import Boltzmann.Molecule.Cutting.ToyMainTermination

/-!
# Model III: the unique degree-four output

The first nonempty lower cut removes a degree-four atom. Once a lower atom
has been removed, every later lower cut has degree three and the final UP
phase cannot produce a degree-four output on the connected original carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual bond paths in a C-molecule also give existing ov-connectivity. -/
theorem toy_isOvConnected_of_bond_preconnected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S : Finset M.Atom} (hconn : (M.bondSimpleGraph S).Preconnected) :
    M.IsOvConnected S := by
  intro a ha b hb
  have h := hconn ⟨a, ha⟩ ⟨b, hb⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have lift {x y : M.AtomIn S} (walk : Relation.ReflTransGen (M.bondSimpleGraph S).Adj x y) :
      M.OvConnected x.1 y.1 := by
    induction walk with
    | refl => exact M.ovConnected_refl _
    | @tail c d _ hcd ih =>
        apply M.ovConnected_trans ih
        apply Relation.ReflTransGen.single
        rcases ((M.bondSimpleGraph_adj S c d).mp hcd).2 with hcd | hdc
        · exact Or.inl ((M.toy_ovParent_iff_parent hpath hC).mpr hcd)
        · exact Or.inr ((M.toy_ovParent_iff_parent hpath hC).mpr hdc)
  exact lift h

/-- A nonempty actual lower cut always removes a lower atom. -/
theorem ToyTwoConnStep.lower_cut_nonempty
    {U D : Finset M.Atom} {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (hstage : st.stage = .lower) (hA : A.Nonempty) : (A ∩ D).Nonempty := by
  cases step with
  | @lowerTwo n _ _ hn _ => exact ⟨n, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, (Finset.mem_inter.mp hn).2⟩⟩
  | lowerChooseThree | lowerChooseAny | finishLower => simp at hA
  | @lowerSingle n hs hn _ =>
      exact ⟨n, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hinv.lowerFocus hs hn.1⟩⟩
  | @lowerPair n p hs hn _ _ _ _ =>
      exact ⟨n, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hinv.lowerFocus hs hn.1⟩⟩
  | upper hs _ => rw [hstage] at hs; cases hs

/-- An upper-phase state has already lost every original lower atom. -/
theorem ToyTwoConnCarrierInvariant.upper_remaining_ne_univ
    {U D : Finset M.Atom} (hdis : Disjoint U D) (hD : D.Nonempty)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnCarrierInvariant U D st)
    (hstage : st.stage = .upper) : st.up.remaining ≠ Finset.univ := by
  intro hS
  obtain ⟨d, hd⟩ := hD
  exact Finset.disjoint_left.mp hdis (hinv.upperRemaining hstage (hS.symm ▸ Finset.mem_univ d)) hd

/-- After a lower atom has been removed no later actual cut is `{4}`. -/
theorem ToyTwoConnStep.not_four_of_removed_lower
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    (hconn : M.IsOvConnected Finset.univ)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnStateInvariant U D st)
    (hremoved : (D \ st.up.remaining).Nonempty) :
    ¬ M.PieceIsFour st.up.remaining A := by
  intro hfour
  have hreg := M.isRegular_of_isCMolecule hmodel.cMolecule
  obtain ⟨n, hAn, hn4⟩ := hfour
  have hA : A.Nonempty := hAn.symm ▸ Finset.singleton_nonempty n
  cases hstage : st.stage with
  | lower =>
      obtain ⟨m, hm⟩ := step.lower_cut_nonempty hinv.carrier hstage hA
      have hmn := Finset.mem_singleton.mp (hAn ▸ (Finset.mem_inter.mp hm).1)
      have hm3 := step.lower_cut_three_of_removed_nonempty hpath hacyclic htop hbottom
        hmodel hstage (hinv.lower hstage) hremoved hm
      have hn := M.pieceDegree_eq_degreeIn hpath hreg (S := st.up.remaining) (hAn.symm ▸ Finset.mem_singleton_self n)
      rw [hn] at hn4
      subst m
      omega
  | upper =>
      cases step with
      | lowerTwo hs | lowerChooseThree hs | lowerChooseAny hs | lowerSingle hs | lowerPair hs | finishLower hs =>
          rw [hstage] at hs
          cases hs
      | upper hs upstep =>
          have hS := M.remaining_eq_univ_of_pieceIsFour hpath hacyclic hreg htop hbottom hconn
            upstep (hinv.upper hs).1 (hinv.upper hs).2 ⟨n, hAn, hn4⟩
          obtain ⟨d, hd⟩ := hremoved
          exact (Finset.mem_sdiff.mp hd).2 (hS.symm ▸ Finset.mem_univ d)

/-- Every nonempty cut before any atom has been removed is a lower
singleton of degree four. -/
theorem ToyTwoConnStep.four_of_remaining_univ
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st')
    (hinv : M.ToyTwoConnStateInvariant U D st)
    (hS : st.up.remaining = Finset.univ) (hA : A.Nonempty) :
    M.PieceIsFour st.up.remaining A := by
  have hfull : ∀ n, M.degreeIn st.up.remaining n = 4 := by
    intro n
    rw [hS, M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hmodel.full n
  cases step with
  | @lowerTwo n _ _ _ htwo => have := hfull n; omega
  | lowerChooseThree | lowerChooseAny | finishLower => simp at hA
  | lowerSingle =>
      exact M.pieceIsFour_of_degreeIn_eq_four hpath
        (M.isRegular_of_isCMolecule hmodel.cMolecule) (hfull _)
  | @lowerPair n p _ _ hthree _ _ _ => have := hfull n; omega
  | upper hs _ =>
      obtain ⟨d⟩ := hmodel.lowerTree.connected.nonempty
      exact False.elim (hinv.carrier.upper_remaining_ne_univ hmodel.disjoint ⟨d.1, d.2⟩ hs hS)

/-- A removed lower atom stays removed throughout the rest of the run. -/
theorem ToyTwoConnRun.four_count_zero_of_removed_lower
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    (hconn : M.IsOvConnected Finset.univ)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnStateInvariant U D st)
    (hremoved : (D \ st.up.remaining).Nonempty) :
    M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 0 := by
  induction run with
  | nil => simp [toyUpCount]
  | @cons st st' fin A steps step run ih =>
      have hnot := step.not_four_of_removed_lower hpath hacyclic htop hbottom hmodel hconn hinv hremoved
      have hnext : (D \ st'.up.remaining).Nonempty := by
        obtain ⟨d, hd⟩ := hremoved
        exact ⟨d, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd).1,
          fun h => (Finset.mem_sdiff.mp hd).2 (step.remaining_subset h)⟩⟩
      simpa only [List.map_cons, toyUpCount_cons, hnot, ite_false, zero_add, add_zero] using
        ih (step.stateInvariant hpath hacyclic htop hbottom hmodel hinv) hnext

/-- A run starting before the first cut and ending after it has exactly
one degree-four output, irrespective of its legal choices. -/
theorem ToyTwoConnRun.four_count_eq_one_of_remaining_univ
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    (hconn : M.IsOvConnected Finset.univ)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnStateInvariant U D st)
    (hS : st.up.remaining = Finset.univ) (hfin : fin.up.remaining ≠ Finset.univ) :
    M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 1 := by
  induction run with
  | nil => exact False.elim (hfin hS)
  | @cons st st' fin A steps step run ih =>
      have hnext := step.stateInvariant hpath hacyclic htop hbottom hmodel hinv
      by_cases hA : A = ∅
      · have hnot : ¬ M.PieceIsFour st.up.remaining A := by
          rintro ⟨n, hn, _⟩
          rw [hA] at hn
          exact Finset.singleton_ne_empty n hn.symm
        have hS' : st'.up.remaining = Finset.univ := by rw [step.remaining_eq, hA, Finset.sdiff_empty, hS]
        simpa only [List.map_cons, toyUpCount_cons, hnot, ite_false, add_zero] using ih hnext hS' hfin
      · have hne := Finset.nonempty_iff_ne_empty.mpr hA
        have hfour := step.four_of_remaining_univ hpath hacyclic htop hbottom hmodel hinv hS hne
        have hstage : st.stage = .lower := by
          cases hs : st.stage with
          | lower => rfl
          | upper =>
              obtain ⟨d⟩ := hmodel.lowerTree.connected.nonempty
              exact False.elim (hinv.carrier.upper_remaining_ne_univ hmodel.disjoint ⟨d.1, d.2⟩ hs hS)
        obtain ⟨d, hd⟩ := step.lower_cut_nonempty hinv.carrier hstage hne
        have hremoved : (D \ st'.up.remaining).Nonempty := by
          refine ⟨d, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hd).2, ?_⟩⟩
          intro hdnext
          rw [step.remaining_eq] at hdnext
          exact (Finset.mem_sdiff.mp hdnext).2 (Finset.mem_inter.mp hd).1
        have hzero := run.four_count_zero_of_removed_lower hpath hacyclic htop hbottom hmodel hconn hnext hremoved
        simp only [List.map_cons, toyUpCount_cons, hfour, ite_true, hzero, zero_add]

/-- Proposition 11.22: every complete actual run contains exactly one `{4}`.
The positive cross count is the explicit finite version of the source's
large positive two-layer parameter. -/
theorem toyTwoConn_four_count_eq_one
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    (hcross : (M.toyCrossBonds orientation U D).Nonempty)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 1 := by
  have hconn := M.toy_isOvConnected_of_bond_preconnected hpath hmodel.cMolecule
    (hmodel.preconnected hcross)
  apply run.four_count_eq_one_of_remaining_univ hpath hacyclic htop hbottom hmodel hconn
    (M.toyTwoConn_initial_stateInvariant U D hmodel.cover hmodel.full) rfl
  intro heq
  obtain ⟨d⟩ := hmodel.lowerTree.connected.nonempty
  have hd : d.1 ∈ fin.up.remaining := heq.symm ▸ Finset.mem_univ d.1
  rw [hfin] at hd
  exact Finset.notMem_empty _ hd

end Boltzmann.Molecule.RawIncidence
