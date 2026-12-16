module

public import Boltzmann.Molecule.Cutting.ToyCutStateFreeMap
public import Boltzmann.Molecule.Cutting.ToyRefinementDegree
public import Boltzmann.Molecule.Cutting.Section15Select2ProperForest

/-!
# Section 15: degrees and original identities in the actual freed macro

The macro is the genuine `toyCutOutput ... true` of the actual current
molecule, selected by the existing state correspondence. Its initial
degrees are the original `pieceDegree S A`, not `degreeIn A`. The maps are
the already constructed `toyCutStateFreeMap`, with no output correspondence
or SELECT2 property added as an assumption.

Scope: the literal induced-bond multigraph, its recollision rank and its
forest predicate have not yet been transported from the original `A` to
this emitted macro. Preservation of the standard no-two-ov-segments
condition by an individual actual cut exists in `ToyCutNoTwo`; its
propagation through the assembled history remains to be connected. Thus
this degree/seed bridge does not claim the full macro version of
Proposition 15.8 or the MAINTR Option-2 linkage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Updating the current-state edge forms gives the exact initial degree
of the existing free-piece prototype at each original retained atom. -/
theorem section15RefinementPiece_initial_degree (M : RawIncidence)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (n : (M.toyRefinementPiece S A).Atom) :
    (M.toyRefinementPiece S A).degreeIn Finset.univ n =
      M.pieceDegree S A (M.toyFreeAtomEquiv A n).1 := by
  let R := M.toyRefinementPiece S A
  have forms (p : R.Port) : R.portForm Finset.univ p =
      M.piecePortForm S A (M.toyFreePortEquiv A p).1 := by
    rw [R.portForm_univ]
    exact M.toyRefinementPiece_initial_form path hC S A p
  have fiber : (R.nonFixedPortsIn Finset.univ n).image
      (fun p => (M.toyFreePortEquiv A p).1) =
      M.nonFixedPiecePortsIn S A (M.toyFreeAtomEquiv A n).1 := by
    ext p
    constructor
    · rintro member
      obtain ⟨q, qmember, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨atAtom, nonfixed⟩ := (R.mem_nonFixedPortsIn _ _ _).mp qmember
      apply (M.mem_nonFixedPiecePortsIn _ _ _ _).mpr
      refine ⟨?_, ?_⟩
      · simpa only [R, toyRefinementPiece, M.toyFreePiece_portAtom] using
          congrArg (fun n => (M.toyFreeAtomEquiv A n).1) atAtom
      · simpa only [forms] using nonfixed
    · intro member
      obtain ⟨atAtom, nonfixed⟩ := (M.mem_nonFixedPiecePortsIn _ _ _ _).mp member
      have retained : p ∈ M.toyFreePiecePorts A :=
        (M.mem_toyFreePiecePorts A p).mpr (atAtom ▸ (M.toyFreeAtomEquiv A n).2)
      let q := (M.toyFreePortEquiv A).symm ⟨p, retained⟩
      have decode : (M.toyFreePortEquiv A q).1 = p :=
        congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
      refine Finset.mem_image.mpr ⟨q, (R.mem_nonFixedPortsIn _ _ _).mpr ⟨?_, ?_⟩, decode⟩
      · apply M.toyFreeAtom_injective A
        simpa only [R, toyRefinementPiece, M.toyFreePiece_portAtom, decode] using atAtom
      · simpa only [forms, decode] using nonfixed
  unfold degreeIn pieceDegree
  rw [← fiber, Finset.card_image_of_injective _ (M.toyFreePort_injective A)]

/-- The actual free macro emitted from the current molecule. -/
def section15Select2Macro (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (hdata : data.WellFormed) (A : Finset M.Atom) : MoleculeData :=
  data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) true

/-- Its constructed, original-identity-preserving free-output map. -/
def section15Select2MacroMap (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule) (hdata : data.WellFormed)
    (A : Finset M.Atom) (hAS : A ⊆ S) :
    (M.toyRefinementPiece S A).ToyCutIncidenceMap
      (M.section15Select2Macro S stateMap hdata A).incidence :=
  M.toyCutStateFreeMap S stateMap path hC hdata A hAS

/-- Every actual macro atom is identified with its same original atom in
`A`, rather than an arbitrary equinumerous carrier. -/
def section15Select2MacroAtomEquiv (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule) (hdata : data.WellFormed)
    (A : Finset M.Atom) (hAS : A ⊆ S) :
    (M.section15Select2Macro S stateMap hdata A).incidence.Atom ≃ M.AtomIn A :=
  (M.section15Select2MacroMap S stateMap path hC hdata A hAS).atoms.symm.trans
    (M.toyFreeAtomEquiv A)

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (hC : M.IsCMolecule) (hdata : data.WellFormed)
  (A : Finset M.Atom) (hAS : A ⊆ S)

/-- SELECT2 is run on the actual well-formed cut output, not on a raw
prototype for which a path certificate would have to be assumed. -/
theorem section15Select2Macro_wellFormed :
    (M.section15Select2Macro S stateMap hdata A).WellFormed :=
  data.toyCutOutput_wellFormed hdata _ true

include path hC hAS in
theorem section15Select2Macro_isCMolecule :
    (M.section15Select2Macro S stateMap hdata A).IsCMolecule :=
  (M.section15Select2MacroMap S stateMap path hC hdata A hAS).isCMolecule
    (M.toyRefinementPiece_isCMolecule hC S A)

/-- Pointwise macro degree equals the original actual free-piece degree. -/
theorem section15Select2Macro_degree
    (atom : (M.section15Select2Macro S stateMap hdata A).incidence.Atom) :
    (M.section15Select2Macro S stateMap hdata A).incidence.degreeIn Finset.univ atom =
      M.pieceDegree S A (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS atom).1 := by
  let map := M.section15Select2MacroMap S stateMap path hC hdata A hAS
  obtain ⟨n, rfl⟩ := map.atoms.surjective atom
  have degree := toyReline_degreeIn map.atoms map.ports map.edges
    (M.toyRefinementPiece_isCMolecule hC S A)
    (M.section15Select2Macro_isCMolecule S stateMap path hC hdata A hAS)
    map.portAtom map.portEdge map.edgeForm Finset.univ n
  rw [Finset.map_univ_equiv, M.section15RefinementPiece_initial_degree path hC] at degree
  simpa only [section15Select2MacroAtomEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    map] using degree

/-- Original atom subsets are selected in the actual macro by precisely the
constructed original-atom equivalence. -/
def section15Select2MacroSelection (B : Finset M.Atom) :
    Finset (M.section15Select2Macro S stateMap hdata A).incidence.Atom :=
  Finset.univ.filter fun atom =>
    (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS atom).1 ∈ B

@[simp] theorem mem_section15Select2MacroSelection (B : Finset M.Atom)
    (atom : (M.section15Select2Macro S stateMap hdata A).incidence.Atom) :
    atom ∈ M.section15Select2MacroSelection S stateMap path hC hdata A hAS B ↔
      (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS atom).1 ∈ B := by
  simp only [section15Select2MacroSelection, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Decoding recovers exactly the specified original seed, including its
literal atom identities. -/
theorem section15Select2MacroSelection_image (B : Finset M.Atom) (hBA : B ⊆ A) :
    (M.section15Select2MacroSelection S stateMap path hC hdata A hAS B).image
      (fun atom => (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS atom).1) = B := by
  ext b
  constructor
  · intro member
    obtain ⟨atom, amember, rfl⟩ := Finset.mem_image.mp member
    exact (M.mem_section15Select2MacroSelection S stateMap path hC hdata A hAS B atom).mp amember
  · intro member
    let equiv := M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS
    refine Finset.mem_image.mpr ⟨equiv.symm ⟨b, hBA member⟩, ?_, ?_⟩
    · apply (M.mem_section15Select2MacroSelection S stateMap path hC hdata A hAS B _).mpr
      simpa only [equiv, Equiv.apply_symm_apply] using member
    · exact congrArg Subtype.val (equiv.apply_symm_apply _)

theorem section15Select2MacroSelection_card (B : Finset M.Atom) (hBA : B ⊆ A) :
    (M.section15Select2MacroSelection S stateMap path hC hdata A hAS B).card = B.card := by
  have count := Finset.card_image_of_injective
      (M.section15Select2MacroSelection S stateMap path hC hdata A hAS B)
      (Subtype.val_injective.comp
        (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS).injective)
  change ((M.section15Select2MacroSelection S stateMap path hC hdata A hAS B).image
    (fun atom => (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS atom).1)).card = _ at count
  rw [M.section15Select2MacroSelection_image S stateMap path hC hdata A hAS B hBA] at count
  exact count.symm

/-- The actual macro's degree-three seed is exactly the original
`pieceDegree S A = 3` seed, not the erroneously fixed-boundary `degreeIn A`. -/
theorem section15Select2Macro_degreeThree_seed :
    (M.section15Select2Macro S stateMap hdata A).incidence.section15DegreeThreeAtoms Finset.univ =
      M.section15Select2MacroSelection S stateMap path hC hdata A hAS
        (A.filter fun atom => M.pieceDegree S A atom = 3) := by
  ext atom
  simp only [section15DegreeThreeAtoms, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_section15Select2MacroSelection, M.section15Select2Macro_degree S stateMap path hC hdata A hAS]
  exact (and_iff_right
    (M.section15Select2MacroAtomEquiv S stateMap path hC hdata A hAS atom).2).symm

include path hC hAS in
/-- Source no-bottom-fixed-end data transports port by port into the
actual macro, respecting the inherited free and fixed boundary forms. -/
theorem section15Select2Macro_noBottom
    (noBottom : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = .bottom →
      M.piecePortForm S A p ≠ .nonemptyEnd .fixed) :
    (M.section15Select2Macro S stateMap hdata A).incidence.NoCBottomFixedEndIn
      Finset.univ Finset.univ := by
  let map := M.section15Select2MacroMap S stateMap path hC hdata A hAS
  intro port _ _ side fixed
  obtain ⟨p, rfl⟩ := map.ports.surjective port
  have form : (M.section15Select2Macro S stateMap hdata A).incidence.portForm Finset.univ
      (map.ports p) = M.piecePortForm S A (M.toyFreePortEquiv A p).1 := by
    rw [(M.section15Select2Macro S stateMap hdata A).incidence.portForm_univ,
      map.portEdge, map.edgeForm]
    exact M.toyRefinementPiece_initial_form path hC S A p
  have side' : M.portSide (M.toyFreePortEquiv A p).1 = .bottom := by
    simpa only [map.portSide, toyRefinementPiece, M.toyFreePiece_portSide] using side
  exact noBottom _ ((M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A p).2)
    side' (form ▸ fixed)

end
end Boltzmann.Molecule.RawIncidence
