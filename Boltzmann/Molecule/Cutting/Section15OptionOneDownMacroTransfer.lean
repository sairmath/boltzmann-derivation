module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodMacroRead
public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyPieces
public import Boltzmann.Molecule.Cutting.Section15OptionOneDownWeakSource

/-!
# DOWN weak-three transport on the same actual free macro

Source: Proposition 15.10(1), using the sufficient weak alternatives of
(9.46). The whole macro's actual reader retains every selected original
port phase and atom time. Original decoded prior records come from the
same DOWN prefix. Earlier macro ports are obtained from its proved positive
DOWN degrees. The image support belongs to the WHOLE initial working macro,
so it retains both current and prior atoms; it is not a current-output image.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (A : Finset data.incidence.Atom)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "N" => ((M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A).incidence
set_option quotPrecheck false in
local notation "decoder" => (M).section15Select2MacroAtomEquiv Finset.univ
  (M).toyCutInitialStateMap wf.linePathWellFormed allC wf A (Finset.subset_univ A)

include full noTwo

/-- The same original weak criterion transfers to the working macro's
own literal pre-state and prior prefix, with its actual initial reader. -/
theorem section15OptionOneDownWeakGood_macro_transfer
    {fin : UpState (N).toyReverse} {steps : List (UpState (N).toyReverse × Finset (N).Atom)}
    (run : (N).ToyDownRun (N).toyReverse.initialUpState steps fin)
    (d : ℕ) (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (k : ℕ) (S : Finset (N).Atom) (a : (N).Atom) (live : a ∈ S)
    (good : (M).Section15WeakGoodThree d epsilon support
      (section15OptionOneDecodedRecords («N» := (N).toyReverse) decoder (steps.take k))
      (section15OptionOneDecodeState decoder S) (decoder a).val) :
    (N).Section15WeakGoodThree d epsilon
      ((data.section15OptionOneMacroRead wf A d).2 '' support)
      ((N).toyReverse.section15OptionOneRecords (steps.take k)) S a := by
  let macroWF := (M).section15Select2Macro_wellFormed Finset.univ (M).toyCutInitialStateMap wf A
  have macroC := (M).section15Select2Macro_isCMolecule Finset.univ (M).toyCutInitialStateMap
    wf.linePathWellFormed allC wf A (Finset.subset_univ A)
  let certificate := data.section15OptionOneMacroReadCertificate wf allC A d
  obtain ⟨shape, _, _, weak⟩ := good
  have originalDegree : (M).pieceDegree (section15OptionOneDecodeState decoder S)
      {(decoder a).val} (decoder a).val = 3 := by
    obtain ⟨b, carrier, degree⟩ := shape
    have equal := Finset.singleton_injective carrier
    simpa only [← equal] using degree
  have degree : (N).pieceDegree S {a} a = 3 := by
    have exactDegree := (M).section15OptionOne_macro_pieceDegree (M).toyCutInitialStateMap
      wf.linePathWellFormed allC wf A S {a} (Finset.singleton_subset_iff.mpr live)
      a (Finset.mem_singleton_self a)
    simp only [section15OptionOneDecodeSet, Finset.image_singleton] at exactDegree
    exact exactDegree.trans originalDegree
  have liftAt (p : (M).Port) (atOriginal : (M).portAtom p = (decoder a).val) :
      (N).portAtom (certificate.liftPort p (atOriginal.symm ▸ (decoder a).property)) = a := by
    have mapped := certificate.liftPort_atom p (atOriginal.symm ▸ (decoder a).property)
    have same : (⟨(M).portAtom p, atOriginal.symm ▸ (decoder a).property⟩ : (M).AtomIn A) = decoder a :=
      Subtype.ext atOriginal
    rw [same, data.section15OptionOneMacroRead_liftAtom wf allC A d a] at mapped
    exact mapped
  refine ⟨⟨a, rfl, degree⟩, macroC _,
    (N).toy_fixed_piece_port_of_degree_three macroWF.atomsHaveTwoTopPorts macroWF.atomsHaveTwoBottomPorts degree,
    ?_⟩
  rcases weak with velocity | time
  · obtain ⟨p, q, hp, hq, different, _, _, close⟩ := velocity
    have pin : (M).portAtom p ∈ A := hp.symm ▸ (decoder a).property
    have qin : (M).portAtom q ∈ A := hq.symm ▸ (decoder a).property
    let pp := certificate.liftPort p pin
    let qq := certificate.liftPort q qin
    have ppAt : (N).portAtom pp = a := liftAt p hp
    have qqAt : (N).portAtom qq = a := liftAt q hq
    refine Or.inl ⟨pp, qq, ppAt, qqAt, certificate.liftPort_edges_distinct p q pin qin different,
      (N).section15_singleton_piecePort_end macroWF.linePathWellFormed macroWF.parentAcyclic macroC S ppAt,
      (N).section15_singleton_piecePort_end macroWF.linePathWellFormed macroWF.parentAcyclic macroC S qqAt, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have pRead := certificate.liftPort_phase p pin z
    have qRead := certificate.liftPort_phase q qin z
    change ((data.section15OptionOneMacroRead wf A d).2 z).1 ((N).portEdge pp) =
      z.1 ((M).portEdge p) at pRead
    change ((data.section15OptionOneMacroRead wf A d).2 z).1 ((N).portEdge qq) =
      z.1 ((M).portEdge q) at qRead
    rw [pRead, qRead]
    exact close z hz
  · obtain ⟨earlier, inPrior, b, bMember, _, _, _, close⟩ := time
    obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp inPrior
    obtain ⟨bb, bbMember, decodedB⟩ := Finset.mem_image.mp bMember
    have earlierRecord : (source.1.remaining, source.2) ∈ (N).toyReverse.section15OptionOneRecords (steps.take k) :=
      List.mem_map.mpr ⟨source, sourceMember, rfl⟩
    have allSource : source ∈ steps := List.mem_of_mem_take sourceMember
    have originalPositive := data.section15OptionOneDown_macro_records_positive wf allC full noTwo A run
      (section15OptionOneDecodeState decoder source.1.remaining, section15OptionOneDecodeSet decoder source.2)
      (List.mem_map.mpr ⟨source, allSource, rfl⟩) b bMember
    have inside := run.section15_entry_cut_subset (N).toyReverse.toyUp_initial_invariant source allSource
    have degreeBridge := (M).section15OptionOne_macro_pieceDegree (M).toyCutInitialStateMap
      wf.linePathWellFormed allC wf A source.1.remaining source.2 inside bb bbMember
    rw [decodedB] at degreeBridge
    have positive : 0 < (N).pieceDegree source.1.remaining source.2 bb := by
      rw [degreeBridge]
      exact originalPositive
    obtain ⟨p, atB, form⟩ := (N).section15_piece_positive_degree_nonfixed_port
      macroWF.linePathWellFormed macroC positive
    refine Or.inr ⟨(source.1.remaining, source.2), earlierRecord, bb, bbMember, p, atB, form, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [data.section15OptionOneMacroRead_time wf allC A d a z,
      data.section15OptionOneMacroRead_time wf allC A d bb z, decodedB]
    exact close z hz

end
end Boltzmann.Molecule.MoleculeData
