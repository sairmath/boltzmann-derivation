module

public import Boltzmann.Molecule.Cutting.ToyTwoConnLowerRun
public import Boltzmann.Molecule.Cutting.ToyTwoConnCount
public import Boltzmann.Molecule.Cutting.ToyThreeCompRun

/-!
# Proposition 11.22: complete two-connection coverage and the half gain

The proof follows the chronological lower run. If an upper atom has already
been removed, its actual cross-layer pair supplies a witness. Otherwise the
second original lower child is cut after a lower atom has been removed, hence
has degree three. Its surviving upper parent has one missing child and one
live child, so it also has degree three and the legal priority test forces a
`{33}` output. Every original 2-connection is therefore covered, and the
proved two-top-port grouping gives the exact factor one half.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every upper atom removed in the lower phase is part of an actual
`{33}` output with one of its actual lower children. -/
theorem ToyTwoConnStep.upper_cut_has_lower_pair
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {U D : Finset M.Atom} (hdis : Disjoint U D)
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hstage : st.stage = .lower)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    {n : M.Atom} (hn : n ∈ A) (hnU : n ∈ U) :
    M.PieceIsThirtyThree st.up.remaining A ∧ ∃ m ∈ A ∩ D, M.Parent n m := by
  have notLower {m : M.Atom} (hmD : m ∈ D) (hnm : n = m) : False :=
    Finset.disjoint_left.mp hdis hnU (hnm.symm ▸ hmD)
  cases step with
  | lowerTwo _ _ hm _ => exact False.elim (notLower (Finset.mem_inter.mp hm).2 (Finset.mem_singleton.mp hn))
  | lowerChooseThree => exact False.elim (Finset.notMem_empty _ hn)
  | lowerChooseAny => exact False.elim (Finset.notMem_empty _ hn)
  | lowerSingle hs hm _ => exact False.elim (notLower (hinv.lowerFocus hs hm.1) (Finset.mem_singleton.mp hn))
  | @lowerPair m p hs hm hm3 hp hparent hp3 =>
      have hmD := hinv.lowerFocus hs hm.1
      have hnp : n = p := by
        rcases Finset.mem_insert.mp hn with hnm | hnp
        · exact False.elim (notLower hmD hnm)
        · exact Finset.mem_singleton.mp hnp
      have hne : m ≠ p := fun heq => Finset.disjoint_left.mp hdis
        (Finset.mem_inter.mp hp).2 (heq ▸ hmD)
      refine ⟨M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC
        (hinv.focus hm.1) (Finset.mem_inter.mp hp).1 hne (Or.inr hparent) hm3 hp3,
        m, Finset.mem_inter.mpr ⟨by simp, hmD⟩, ?_⟩
      exact hnp.symm ▸ hparent
  | finishLower => exact False.elim (Finset.notMem_empty _ hn)
  | upper hs _ => rw [hstage] at hs; cases hs

/-- An upper survivor with a missing child and a surviving child has
exactly degree three. Its two top ports stay non-fixed by the proved lower
invariant; its missing child's bond gives the matching upper bound. -/
theorem ToyTwoConnLowerTreeInvariant.upper_three_of_one_missing_child
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st : ToyTwoConnState M} (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {n gone child : M.Atom} (hn : n ∈ st.up.remaining ∩ U)
    (hgone : gone ∉ st.up.remaining) (hchild : child ∈ st.up.remaining)
    (hngone : M.Parent n gone) (hnchild : M.Parent n child) :
    M.degreeIn st.up.remaining n = 3 := by
  have hlow := M.toy_three_le_degree_noTop_live_child hpath hacyclic hmodel.cMolecule htop
    hinv.noTop hn (Finset.mem_inter.mp hn).1 hchild hnchild
  have hhigh := M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hmodel.cMolecule
    htop hbottom (Finset.mem_univ n) (Finset.mem_univ gone) hgone (Or.inl hngone)
  omega

private theorem covered_cons_of_head
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (entry : ToyTwoConnState M × Finset M.Atom)
    (steps : List (ToyTwoConnState M × Finset M.Atom)) {n : M.Atom}
    (hn : n ∈ M.toyTwoConnections orientation U D)
    (h33 : M.PieceIsThirtyThree entry.1.up.remaining entry.2)
    (hchild : ∃ m ∈ entry.2 ∩ D, M.Parent n m) :
    n ∈ M.toyTwoConnCovered orientation U D (entry :: steps) :=
  (M.mem_toyTwoConnCovered _ _ _ _ _).mpr ⟨hn, entry, List.mem_cons_self,
    h33, hchild⟩

private theorem covered_cons_of_tail
    (orientation : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (entry : ToyTwoConnState M × Finset M.Atom)
    (steps : List (ToyTwoConnState M × Finset M.Atom)) {n : M.Atom}
    (hn : n ∈ M.toyTwoConnCovered orientation U D steps) :
    n ∈ M.toyTwoConnCovered orientation U D (entry :: steps) := by
  rw [M.toyTwoConnCovered_cons]
  exact Finset.mem_union_right _ hn

/-- Once the first child is missing, the complete lower run must cover the
2-connection by an actual `{33}` at or before the surviving child's cut. -/
theorem ToyTwoConnRun.covered_of_one_missing_child
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hfin : fin.stage = .lower)
    (hfinalD : fin.up.remaining ∩ D = ∅)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {n gone child : M.Atom} (hn2 : n ∈ M.toyTwoConnections orientation U D)
    (hnS : n ∈ st.up.remaining) (hgone : gone ∈ D \ st.up.remaining)
    (hchild : child ∈ st.up.remaining ∩ D)
    (hngone : M.Parent n gone) (hnchild : M.Parent n child) :
    n ∈ M.toyTwoConnCovered orientation U D steps := by
  have hnU := (Finset.mem_filter.mp hn2).1
  induction run with
  | nil => exact False.elim (Finset.notMem_empty _ (hfinalD ▸ hchild))
  | @cons st st' fin A steps step run ih =>
      have hnext := run.lower_of_final_lower hfin
      have hstage := step.lower_of_next_lower hnext
      have hinv' := step.lowerTreeInvariant hpath hacyclic htop hbottom hmodel hstage hinv hnext
      by_cases hnA : n ∈ A
      · obtain ⟨h33, hm⟩ := step.upper_cut_has_lower_pair hpath hacyclic hmodel.cMolecule
          hmodel.disjoint hstage hinv.carrier hnA hnU
        exact covered_cons_of_head orientation U D (st, A) steps hn2 h33 hm
      · have hnS' : n ∈ st'.up.remaining := step.remaining_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hnS, hnA⟩
        by_cases hcA : child ∈ A
        · have hc3 := step.lower_cut_three_of_removed_nonempty hpath hacyclic htop hbottom
            hmodel hstage hinv ⟨gone, hgone⟩
            (Finset.mem_inter.mpr ⟨hcA, (Finset.mem_inter.mp hchild).2⟩)
          have hn3 := hinv.upper_three_of_one_missing_child hpath hacyclic htop hbottom hmodel
            (Finset.mem_inter.mpr ⟨hnS, hnU⟩) (Finset.mem_sdiff.mp hgone).2
            (Finset.mem_inter.mp hchild).1 hngone hnchild
          have h33 := step.lower_three_forces_pair hpath hacyclic hmodel.cMolecule hmodel.disjoint
            hinv.carrier hstage hcA hc3
            ⟨n, Finset.mem_inter.mpr ⟨hnS, hnU⟩, hnchild, hn3⟩
          exact covered_cons_of_head orientation U D (st, A) steps hn2 h33
            ⟨child, Finset.mem_inter.mpr ⟨hcA, (Finset.mem_inter.mp hchild).2⟩, hnchild⟩
        · have hgone' : gone ∈ D \ st'.up.remaining := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hgone).1, fun h => (Finset.mem_sdiff.mp hgone).2 (step.remaining_subset h)⟩
          have hchild' : child ∈ st'.up.remaining ∩ D := Finset.mem_inter.mpr
            ⟨step.remaining_eq.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hchild).1, hcA⟩,
              (Finset.mem_inter.mp hchild).2⟩
          exact covered_cons_of_tail orientation U D (st, A) steps
            (ih hfin hfinalD hinv' hnS' hgone' hchild')

/-- Two distinct original lower children are cut at distinct positions.
The first removal reduces this statement to the one-missing-child theorem,
so every such upper 2-connection is actually covered by the lower trace. -/
theorem ToyTwoConnRun.covered_of_two_children
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hfin : fin.stage = .lower)
    (hfinalD : fin.up.remaining ∩ D = ∅)
    (hinv : M.ToyTwoConnLowerTreeInvariant U D st)
    {n first second : M.Atom} (hn2 : n ∈ M.toyTwoConnections orientation U D)
    (hnS : n ∈ st.up.remaining) (hfirst : first ∈ st.up.remaining ∩ D)
    (hsecond : second ∈ st.up.remaining ∩ D) (hne : first ≠ second)
    (hnfirst : M.Parent n first) (hnsecond : M.Parent n second) :
    n ∈ M.toyTwoConnCovered orientation U D steps := by
  have hnU := (Finset.mem_filter.mp hn2).1
  induction run with
  | nil => exact False.elim (Finset.notMem_empty _ (hfinalD ▸ hfirst))
  | @cons st st' fin A steps step run ih =>
      have hnext := run.lower_of_final_lower hfin
      have hstage := step.lower_of_next_lower hnext
      have hinv' := step.lowerTreeInvariant hpath hacyclic htop hbottom hmodel hstage hinv hnext
      by_cases hnA : n ∈ A
      · obtain ⟨h33, hm⟩ := step.upper_cut_has_lower_pair hpath hacyclic hmodel.cMolecule
          hmodel.disjoint hstage hinv.carrier hnA hnU
        exact covered_cons_of_head orientation U D (st, A) steps hn2 h33 hm
      · have hnS' : n ∈ st'.up.remaining := step.remaining_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hnS, hnA⟩
        have nextMem {a : M.Atom} (ha : a ∈ st.up.remaining ∩ D) (haA : a ∉ A) :
            a ∈ st'.up.remaining ∩ D := Finset.mem_inter.mpr
          ⟨step.remaining_eq.symm ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ha).1, haA⟩,
            (Finset.mem_inter.mp ha).2⟩
        have nextMissing {a : M.Atom} (haD : a ∈ D) (haA : a ∈ A) :
            a ∈ D \ st'.up.remaining := Finset.mem_sdiff.mpr
          ⟨haD, fun ha => (Finset.mem_sdiff.mp (step.remaining_eq ▸ ha)).2 haA⟩
        by_cases hfA : first ∈ A
        · have hsA : second ∉ A := fun hsA => hne
            (step.lower_atoms_equal hmodel.disjoint hinv.carrier hfA hsA
              (Finset.mem_inter.mp hfirst).2 (Finset.mem_inter.mp hsecond).2)
          exact covered_cons_of_tail orientation U D (st, A) steps
            (run.covered_of_one_missing_child hpath hacyclic htop hbottom hmodel hfin hfinalD
              hinv' hn2 hnS' (nextMissing (Finset.mem_inter.mp hfirst).2 hfA)
              (nextMem hsecond hsA) hnfirst hnsecond)
        · by_cases hsA : second ∈ A
          · exact covered_cons_of_tail orientation U D (st, A) steps
              (run.covered_of_one_missing_child hpath hacyclic htop hbottom hmodel hfin hfinalD
                hinv' hn2 hnS' (nextMissing (Finset.mem_inter.mp hsecond).2 hsA)
                (nextMem hfirst hfA) hnsecond hnfirst)
          · exact covered_cons_of_tail orientation U D (st, A) steps
              (ih hfin hfinalD hinv' hnS' (nextMem hfirst hfA) (nextMem hsecond hsA))

/-- Every original 2-connection is covered after the complete lower phase
of Definition 11.21. The witness is constructed from its two original bonds. -/
theorem ToyTwoConnRun.covered_eq_twoConnections
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfin : fin.stage = .lower) (hfinalD : fin.up.remaining ∩ D = ∅) :
    M.toyTwoConnCovered orientation U D steps = M.toyTwoConnections orientation U D := by
  apply Finset.Subset.antisymm
  · exact Finset.filter_subset _ _
  · intro n hn
    obtain ⟨e, he, f, hf, _, hchildren⟩ := M.toyTwoConnection_distinct_lower_children
      orientation hmodel.disjoint hmodel.cMolecule hmodel.noTwoOvSegments hn
    have he' := (M.mem_toyCrossAt orientation U D n e).mp he
    have hf' := (M.mem_toyCrossAt orientation U D n f).mp hf
    have heD := ((M.mem_toyCrossBonds orientation U D e).mp he'.1).2
    have hfD := ((M.mem_toyCrossBonds orientation U D f).mp hf'.1).2
    have hep : M.Parent n (orientation.childAtom e) := he'.2 ▸
      (show M.Parent (orientation.parentAtom e) (orientation.childAtom e) from
        ⟨e.1, orientation.parentVia_endpoints e⟩)
    have hfp : M.Parent n (orientation.childAtom f) := hf'.2 ▸
      (show M.Parent (orientation.parentAtom f) (orientation.childAtom f) from
        ⟨f.1, orientation.parentVia_endpoints f⟩)
    exact run.covered_of_two_children hpath hacyclic htop hbottom hmodel hfin hfinalD
      (M.toyTwoConn_initial_lowerTreeInvariant U D hmodel.cover hmodel.full) hn
      (Finset.mem_univ n) (Finset.mem_inter.mpr ⟨Finset.mem_univ _, heD⟩)
      (Finset.mem_inter.mpr ⟨Finset.mem_univ _, hfD⟩) hchildren hep hfp

/-- Proposition 11.22 / equation (11.17): the actual lower run already
produces at least one `{33}` per two original 2-connections. -/
theorem ToyTwoConnRun.twoConnections_le_two_mul_thirtyThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfin : fin.stage = .lower) (hfinalD : fin.up.remaining ∩ D = ∅) :
    (M.toyTwoConnections orientation U D).card ≤
      2 * M.toyUpCount M.PieceIsThirtyThree (steps.map fun entry => (entry.1.up, entry.2)) := by
  rw [← run.covered_eq_twoConnections hpath hacyclic htop hbottom hmodel hfin hfinalD]
  exact run.covered_card_le_two_mul_count hpath htop orientation hmodel.disjoint
    (M.toyTwoConn_initial_carrierInvariant U D hmodel.cover)

end Boltzmann.Molecule.RawIncidence
