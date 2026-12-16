module

public import Boltzmann.Estimates.Prop1217ActualNativeFreeSingletonShapes
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPieceShapes

/-!
# Produce singleton shapes in the actual later fixed branch

The same original remainder and later deletions determine the actual
fixed output and its surviving state. Literal atom and C-port readers
transport original Two/Three/Four shapes into that state. Actual
regularity supplies the O condition. No endpoint convention is replaced,
no new tally is chosen, and no target shape is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual fixed branch reads the original piece degree after the
same later deletion, on every surviving atom of the selected piece. -/
theorem q1217_actual_fixed_piece_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ (B : Finset F.incidence.Atom), B ⊆ V → ∀ a ∈ B,
      F.incidence.pieceDegree V B a =
        data.incidence.pieceDegree (S \ D) (B.image decode) (decode a) := by
  intro F atoms decode V B contained a member
  rw [F.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed
      (generalCutOutputData_isRegular data wf Sᶜ regular false) member,
    data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
  exact p1218_actual_fixed_degree_sdiff data wf regular S D a
    (Finset.mem_filter.mp (contained member)).2

/-- Original singleton shapes produce the native shapes in precisely the
same actual fixed branch and later surviving state. -/
theorem q1217_actual_fixed_singleton_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ (B : Finset F.incidence.Atom), B ⊆ V →
      (data.incidence.PieceIsTwo (S \ D) (B.image decode) → F.incidence.PieceIsTwo V B) ∧
      (data.incidence.PieceIsThree (S \ D) (B.image decode) → F.incidence.PieceIsThree V B) ∧
      (data.incidence.PieceIsFour (S \ D) (B.image decode) → F.incidence.PieceIsFour V B) := by
  intro F atoms decode V B contained
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  let nativeWf := generalCutOutputData_wellFormed data wf Sᶜ false
  have nativeRegular := generalCutOutputData_isRegular data wf Sᶜ regular false
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  obtain ⟨kinds, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have singleton (n : data.incidence.Atom) (one : B.image decode = {n}) :
      ∃ a ∈ B, B = {a} ∧ decode a = n := by
    have member : n ∈ B.image decode := by rw [one]; exact Finset.mem_singleton_self n
    obtain ⟨a, member, decoded⟩ := Finset.mem_image.mp member
    refine ⟨a, member, ?_, decoded⟩
    ext b
    constructor
    · intro belongs
      apply Finset.mem_singleton.mpr
      apply injective
      have old : decode b ∈ B.image decode := Finset.mem_image.mpr ⟨b, belongs, rfl⟩
      exact (Finset.mem_singleton.mp (one ▸ old)).trans decoded.symm
    · intro belongs
      exact (Finset.mem_singleton.mp belongs) ▸ member
  have degree (a : F.incidence.Atom) (member : a ∈ B) :
      F.incidence.pieceDegree V B a =
        data.incidence.pieceDegree (S \ D) (B.image decode) (decode a) :=
    q1217_actual_fixed_piece_degree data wf regular S D B contained a member
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n, one, shape⟩
    obtain ⟨a, member, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    have actualDegree : F.incidence.degreeIn V a = 2 := by
      rw [← F.incidence.pieceDegree_eq_degreeIn nativeWf.linePathWellFormed nativeRegular member,
        degree a member, decoded]
      exact shape.1
    have nativeTwo : F.incidence.PieceIsTwoAt V {a} a := by
      apply F.incidence.pieceIsTwoAt_of_degreeIn_two nativeWf.linePathWellFormed
        nativeWf.parentAcyclic nativeRegular (contained member) actualDegree
      intro isC
      have originalC : data.incidence.atomKind n = .C := by
        rw [← decoded, ← kinds]
        exact isC
      have fixed (p : F.incidence.Port) (owner : F.incidence.portAtom p = a)
          (form : F.incidence.portForm V p = .nonemptyEnd .fixed) :
          (ports p).val ∈ data.incidence.fixedPiecePortsAt (S \ D) (B.image decode) n := by
        rw [data.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed regular
          (by rw [one]; exact Finset.mem_singleton_self n)]
        apply (data.incidence.mem_fixedPortsIn _ _ _).mpr
        have oldOwner : data.incidence.portAtom (ports p).val = n :=
          (owners p).trans ((congrArg decode owner).trans decoded)
        refine ⟨oldOwner, ?_⟩
        apply (p1218_actual_fixed_cPort_fixed_sdiff_iff data wf S D p
          (by rw [oldOwner, ← decoded]; exact (Finset.mem_filter.mp (contained member)).2)
          (by rw [oldOwner]; exact originalC)).mp
        exact form
      rcases shape.2.1 originalC with top | bottom
      · exact ⟨.top, fun p owner form => (sides p).trans (top _ (fixed p owner form))⟩
      · exact ⟨.bottom, fun p owner form => (sides p).trans (bottom _ (fixed p owner form))⟩
    simpa only [← whole] using nativeTwo
  · rintro ⟨n, one, three⟩
    obtain ⟨a, member, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    rw [degree a member, decoded]
    exact three
  · rintro ⟨n, one, four⟩
    obtain ⟨a, member, whole, decoded⟩ := singleton n one
    refine ⟨a, whole, ?_⟩
    rw [degree a member, decoded]
    exact four

end Boltzmann.HardSphere
