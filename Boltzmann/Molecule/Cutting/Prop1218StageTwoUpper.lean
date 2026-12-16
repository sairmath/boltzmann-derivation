module

public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup

/-!
# Section 13.5, Stage 2: the upper layer after the lower free cut

Source: arXiv:2408.07818v3, printed page 167. Stage 2 finishes by applying
UP to the upper layer after processing the lower layer. These lemmas prove
the required no-C-top-fixed-end premise on that actual remaining carrier.
They apply to general C/O molecules. The intact O-serial path argument is
the previously proved prohibition on a lower-to-upper ov-parent.

No execution or gain for the separate lower 3COMPDN branch is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The upper layer is exactly what remains after removing the lower layer. -/
theorem p1218_state_sdiff_lower (U : M.proposition1217UD) :
    U.state \ U.lower = U.upper := by
  classical
  ext a
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨ha, hnot⟩
    have parts : a ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ ha
    exact (Finset.mem_union.mp parts).elim id (fun h => False.elim (hnot h))
  · intro ha
    exact ⟨proposition1217_upper_subset_state U ha,
      fun hl => Finset.disjoint_left.mp U.disjoint_parts ha hl⟩

/-- Removing any lower subset leaves every upper atom present and creates
no C-top fixed end there. A newly fixed top would require an intact
lower-to-upper ov-parent before that cut. -/
theorem p1218_noTop_after_lower_cut
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    {A : Finset M.Atom} (hA : A ⊆ U.lower) :
    M.NoCTopFixedEndIn (U.state \ A) U.upper := by
  classical
  intro p member kind side fixed
  have hpState : M.portAtom p ∈ U.state \ A :=
    Finset.mem_sdiff.mpr ⟨proposition1217_upper_subset_state U member,
      fun hpA => Finset.disjoint_left.mp U.disjoint_parts member (hA hpA)⟩
  obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top hpath Finset.sdiff_subset
      kind side hpState (noTop p member kind side) fixed
  have hbA : b ∈ A := by
    by_contra hb
    exact hbRemoved (Finset.mem_sdiff.mpr ⟨hbState, hb⟩)
  exact p1218_not_ovParentIn_lower_upper hpath hno (hA hbA) member parent

/-- The no-top input for UP on the detached upper carrier is produced from
the original direction and fixed-end conditions, including serial O paths. -/
theorem p1218_noTop_upper
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    M.NoCTopFixedEndIn U.upper U.upper := by
  simpa only [p1218_state_sdiff_lower] using
    p1218_noTop_after_lower_cut hpath hno noTop (Finset.Subset.refl U.lower)

/-- In particular a Stage 1 invariant supplies the premise for the actual
upper finishing execution; no canonical output certificate is requested. -/
theorem proposition1218StageOneInvariant.noTop_upper
    (hpath : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U) :
    M.NoCTopFixedEndIn U.upper U.upper :=
  p1218_noTop_upper hpath inv.noReverse inv.noTop

end Boltzmann.Molecule.RawIncidence
