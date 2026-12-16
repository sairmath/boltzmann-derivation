module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedConnections
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentSets

/-!
# Actual post-cut lower alternatives supply native Reduction 2(ii)

Read the two-or-one-and-degree-three alternative on actual surviving lower
components, as produced by the real Option 1 cleanup. The literal intact
bond range lifts its exact boundary witnesses; the native component decoder
uses only surviving paths. Distinct source bonds remain distinct native
bonds and the same marked atom retains its current degree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Transfer the cleanup's actual component alternative through literal
native atoms and intact bonds, without assuming ambient/post-cut equality. -/
theorem p1218_actual_fixed_lowerComponents_of_current_alternative
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (hbond : data.incidence.BondOrientationWellFormed) (U : data.incidence.proposition1217UD)
    (alternative : ∀ K ∈ data.incidence.proposition1218StageTwoLowerComponents U.state U.lower,
      2 ≤ (data.incidence.udIntactBondsBetween hbond U.state K U.upper).card ∨
        (data.incidence.udIntactBondsBetween hbond U.state K U.upper).card = 1 ∧
          ∃ n ∈ K, data.incidence.degreeIn U.state n = 3) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let W := p1218_actual_fixed_partition data wf U
    F.incidence.proposition1217LowerComponentsCondition W := by
  intro F W
  let M := data.incidence
  let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
  obtain ⟨bonds, _literal, range, endpoints, _connections, _good⟩ :=
    p1218_actual_fixed_connections data wf regular hbond U
  have liftLower (a : M.Atom) (lower : a ∈ U.lower) :
      ∃ b : F.incidence.Atom, (atoms b).val = a := by
    have retained : decide (a ∈ U.stateᶜ) = false := by
      simp only [Finset.mem_compl, proposition1217_lower_subset_state U lower,
        not_true_eq_false, decide_false]
    exact ⟨atoms.symm ⟨a, retained⟩, congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  intro b bLower
  have oldLower : (atoms b).val ∈ U.lower := (Finset.mem_filter.mp bLower).2
  let K := M.proposition1218StageTwoLowerComponent U.state U.lower (atoms b).val
  have member : K ∈ M.proposition1218StageTwoLowerComponents U.state U.lower :=
    (p1218_mem_lowerComponents U.state U.lower K).mpr ⟨(atoms b).val, oldLower, rfl⟩
  have inside : K ⊆ U.lower := p1218_lowerComponent_subset U.state U.lower (atoms b).val
  have connected (a : F.incidence.Atom) (present : (atoms a).val ∈ K) :
      F.incidence.proposition1217SameLowerComponent W a b := by
    apply (p1218_actual_fixed_sameLowerComponent_iff data wf regular hbond U a b).mpr
    exact ⟨inside present, oldLower, (p1218_mem_lowerComponent_iff oldLower (inside present)).mp present⟩
  have liftBond (e : M.BondEdge) (attached : e ∈ M.udIntactBondsBetween hbond U.state K U.upper) :
      ∃ (f : F.incidence.BondEdge) (a : F.incidence.Atom), bonds f = e ∧
        F.incidence.proposition1217LowerEndpoint W f.val a ∧
          F.incidence.proposition1217SameLowerComponent W a b := by
    have intact := ((M.ud_mem_udIntactBondsBetween hbond U.state K U.upper e).mp attached).2
    obtain ⟨f, equal⟩ := (range e).mpr intact
    obtain ⟨x, xK, y, yUpper, via⟩ := M.ud_bondBetween_of_mem_udIntactBondsBetween hbond attached
    obtain ⟨a, decoded⟩ := liftLower x (inside xK)
    refine ⟨f, a, equal, ?_, connected a (decoded.symm ▸ xK)⟩
    apply (endpoints f a).mpr
    rw [equal, decoded]
    exact ⟨inside xK, y, yUpper, via.elim Or.inr Or.inl⟩
  rcases alternative K member with two | ⟨one, n, nK, three⟩
  · change 2 ≤ (M.udIntactBondsBetween hbond U.state K U.upper).card at two
    obtain ⟨e, eIn, f, fIn, different⟩ := Finset.one_lt_card.mp (by omega :
      1 < (M.udIntactBondsBetween hbond U.state K U.upper).card)
    obtain ⟨nativeE, x, eDecode, eEndpoint, eSame⟩ := liftBond e eIn
    obtain ⟨nativeF, y, fDecode, fEndpoint, fSame⟩ := liftBond f fIn
    refine Or.inl ⟨nativeE.val, nativeF.val, ?_, ⟨x, eEndpoint, eSame⟩,
      y, fEndpoint, fSame⟩
    intro equal
    exact different (eDecode.symm.trans ((congrArg bonds (Subtype.ext equal)).trans fDecode))
  · change (M.udIntactBondsBetween hbond U.state K U.upper).card = 1 at one
    obtain ⟨e, attached⟩ := Finset.card_pos.mp (by omega :
      0 < (M.udIntactBondsBetween hbond U.state K U.upper).card)
    obtain ⟨f, x, _decoded, endpoint, same⟩ := liftBond e attached
    obtain ⟨a, decoded⟩ := liftLower n (inside nK)
    refine Or.inr ⟨⟨f.val, x, endpoint, same⟩, a, connected a (decoded.symm ▸ nK), ?_⟩
    have law := p1218_actual_fixed_degree_sdiff data wf regular U.state ∅ a (Finset.notMem_empty _)
    have degree : F.incidence.degreeIn W.state a = M.degreeIn U.state (atoms a).val := by
      change F.incidence.degreeIn Finset.univ a = _
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
    rw [degree, decoded]
    exact three

end Boltzmann.Molecule.RawIncidence
