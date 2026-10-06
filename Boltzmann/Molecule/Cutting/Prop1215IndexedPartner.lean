module

public import Boltzmann.Molecule.Cutting.Prop1215ThreeC

/-!
# One indexed partner crossing retains attachment and distinctness

For the ordinary partner path in Proposition 12.15(3c), printed p.149,
retain one first-entry/first-exit output, including its avoiding-D prefix.
Atom nodup makes those SAME two original bonds distinct. The original Y
capture, closure and thin-layer orientation then attach that SAME entry
bond to the supplied line, using that very prefix.

This is a local consumer of a supplied nodup bond walk, not its original
S3 producer. The original endpoint separation must still force the chosen
walk to meet thin-D. No cycle/stem, SELECT/DOWN, cleanup or counting result
is asserted. No second existential crossing output is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A vertex-simple ordinary partner walk supplies one fully indexed pair
of distinct original crossing bonds. Its exact first-entry prefix and
within-D stretch are retained, and THIS entry bond is attached to the
original line through the original Y. No forest or no-backtracking premise
is needed; all layer/Y inputs are those of the existing attachment proof. -/
theorem tc15_exists_indexed_attached_crossing_of_nodup
    (hbond : M.BondOrientationWellFormed) {data : LayerData M}
    {Rf : data.Refinement} {zetaD zetaZero zetaU : ThinLayer data.bounds}
    {Y : Finset M.Atom} {p : M.Line} (hZU : zetaZero.Lt zetaU)
    (hcapture : ∀ a ∈ Rf.atomsThinIoo zetaD zetaU, M.AtomOnLine a p → a ∈ Y)
    (hYclosed : tc15YComponentClosed M Rf zetaD zetaU Y)
    (hparent : ∀ d u : M.Atom, M.Parent d u →
      (Rf.thinLayer u).Le (Rf.thinLayer d))
    {head : M.Atom} {steps : List (M.BondEdge × M.Atom)}
    (hwalk : M.eeIsBondWalk hbond head steps)
    (hnodup : (head :: steps.map Prod.snd).Nodup)
    (hsub : ∀ atom ∈ head :: steps.map Prod.snd,
      atom ∈ Rf.atomsThinIcc zetaD zetaZero)
    (hhead : M.AtomOnLine head p)
    (hstart : head ∉ Rf.atomsAtThin zetaD)
    (hend : M.eeAtomAt head steps steps.length ∉ Rf.atomsAtThin zetaD)
    (hmeet : ∃ k : ℕ, k ≤ steps.length ∧
      M.eeAtomAt head steps k ∈ Rf.atomsAtThin zetaD) :
    ∃ (i j : ℕ) (entryBond exitBond : M.BondEdge)
      (n n' : M.AtomIn (Rf.atomsAtThin zetaD)),
      (0 < i ∧ i ≤ j ∧ j < steps.length ∧
        M.eeBondAt steps (i - 1) = some entryBond ∧
        M.eeBondAt steps j = some exitBond ∧
        n.1 = M.eeAtomAt head steps i ∧ n'.1 = M.eeAtomAt head steps j ∧
        M.eeCrossesAt hbond (Rf.atomsAtThin zetaD) entryBond n.1
          (M.eeAtomAt head steps (i - 1)) ∧
        M.eeCrossesAt hbond (Rf.atomsAtThin zetaD) exitBond n'.1
          (M.eeAtomAt head steps (j + 1)) ∧
        M.SameBondComponentWithin (Rf.atomsAtThin zetaD) n n' ∧
        (∀ k : ℕ, k < i → M.eeAtomAt head steps k ∉ Rf.atomsAtThin zetaD) ∧
        (∀ k : ℕ, i ≤ k → k ≤ j →
          M.eeAtomAt head steps k ∈ Rf.atomsAtThin zetaD)) ∧
      entryBond ≠ exitBond ∧
      hbond.childAtom entryBond ∈ Rf.atomsAtThin zetaD ∧
      hbond.parentAtom entryBond ∈ Y ∧
      tc15AttachedTo M hbond Y entryBond p := by
  obtain ⟨i, j, entryBond, exitBond, n, n', hipos, hij, hjlt, hentryAt,
    hexitAt, hn, hn', hentry, hexit, hsame, hprefix, hsegment⟩ :=
    ee_exists_crossing_bonds hbond hwalk hstart hend hmeet
  have distinct : entryBond ≠ exitBond := by
    intro equal
    rw [equal] at hentry
    obtain ⟨_, outside⟩ := ee_crossesAt_endpoints_eq hentry hexit
    have length : (steps.map Prod.snd).length = steps.length := by simp
    have indices : i - 1 = j + 1 :=
      ee_nth_inj_of_nodup (i - 1) (j + 1) head (steps.map Prod.snd) hnodup
        (by rw [length]; omega) (by rw [length]; omega) outside
    omega
  have hm : M.eeAtomAt head steps (i - 1) ∈
      Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD :=
    (ee_crossesAt_mem_sdiff hentry
      (M.ee_atomAt_mem_of_subset hsub (i - 1) (by omega))).2
  have hh : head ∈ Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD :=
    Finset.mem_sdiff.mpr ⟨M.ee_atomAt_mem_of_subset hsub 0 (by omega), hstart⟩
  have hconn : M.SameBondComponentWithin
      (Rf.atomsThinIcc zetaD zetaZero \ Rf.atomsAtThin zetaD)
      ⟨head, hh⟩ ⟨M.eeAtomAt head steps (i - 1), hm⟩ :=
    ee_prefix_sameComponent_outside hbond hwalk hipos (by omega) hprefix
      (fun k hk => M.ee_atomAt_mem_of_subset hsub k hk)
      ⟨head, hh⟩ ⟨M.eeAtomAt head steps (i - 1), hm⟩ rfl rfl
  have hIoo := tc15_sdiff_subset_atomsThinIoo Rf (zetaD := zetaD)
    (zetaU := zetaU) hZU
  have hmIoo : M.eeAtomAt head steps (i - 1) ∈
      Rf.atomsThinIoo zetaD zetaU := hIoo hm
  have hhIoo : head ∈ Rf.atomsThinIoo zetaD zetaU := hIoo hh
  have hheadY : head ∈ Y := hcapture head hhIoo hhead
  have hconnIoo : M.SameBondComponentWithin (Rf.atomsThinIoo zetaD zetaU)
      ⟨head, hhIoo⟩ ⟨M.eeAtomAt head steps (i - 1), hmIoo⟩ :=
    M.forestUnion_sameBondComponentWithin_mono hIoo hconn
  have hmY : M.eeAtomAt head steps (i - 1) ∈ Y :=
    (M.opt1_mem_of_sameBondComponent hYclosed hconnIoo).mp hheadY
  have hconnY : M.SameBondComponentWithin Y
      ⟨head, hheadY⟩ ⟨M.eeAtomAt head steps (i - 1), hmY⟩ :=
    M.opt1_sameBondComponent_restrict hYclosed hconnIoo hheadY hmY
  obtain ⟨hpar, hchi⟩ :=
    tc15_parentAtom_eq_of_crossesAt hbond Rf hparent hentry hmIoo
  refine ⟨i, j, entryBond, exitBond, n, n',
    ⟨hipos, hij, hjlt, hentryAt, hexitAt, hn, hn', hentry, hexit, hsame,
      hprefix, hsegment⟩, distinct, ?_, ?_, Or.inr ?_⟩
  · rw [hchi]
    exact n.2
  · rw [hpar]
    exact hmY
  · refine ⟨by rw [hpar]; exact hmY, head, ?_, hhead⟩
    rw [M.mem_connectedComponentAtomsAt]
    refine ⟨hheadY, ?_⟩
    have hsymm : M.SameBondComponentWithin Y
        ⟨M.eeAtomAt head steps (i - 1), hmY⟩ ⟨head, hheadY⟩ :=
      Relation.EqvGen.symm _ _ hconnY
    have hcast : (⟨hbond.parentAtom entryBond, by rw [hpar]; exact hmY⟩ :
        M.AtomIn Y) = ⟨M.eeAtomAt head steps (i - 1), hmY⟩ := Subtype.ext hpar
    rw [hcast]
    exact hsymm

end Boltzmann.Molecule.RawIncidence
