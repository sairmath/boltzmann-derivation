module

public import Boltzmann.Estimates.Prop1217ActualNativeFreeSingletonShapes

/-!
# Produce later singleton shapes inside the actual free output

The original selected carrier and its later deleted subset determine the
native surviving state. Literal degree and fixed-port readers construct
Two/Three/Four shapes there, retaining the same original identities. This
supplies the intermediate Two test for a native ThirtyThreeA component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual free branch reads the original piece degree after the
same later deletion, on every surviving atom of the selected piece. -/
theorem q1217_actual_free_piece_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ (B : Finset F.incidence.Atom), B ⊆ V → ∀ a ∈ B,
      F.incidence.pieceDegree V B a =
        data.incidence.pieceDegree (Finset.univ \ D) (B.image decode) (decode a) := by
  intro F atoms decode V B _contained a member
  rw [F.incidence.pieceDegree_eq_degreeIn
      (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
      (generalCutOutputData_isRegular data wf A regular true) member,
    data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
  exact p1218_actual_free_output_degree_sdiff data wf A D inside a

/-- Original singleton shapes produce the native shapes in precisely the
same actual free branch and later surviving state. -/
theorem q1217_actual_free_singleton_shapes
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ D)
    ∀ (B : Finset F.incidence.Atom), B ⊆ V →
      (data.incidence.PieceIsTwo (Finset.univ \ D) (B.image decode) → F.incidence.PieceIsTwo V B) ∧
      (data.incidence.PieceIsThree (Finset.univ \ D) (B.image decode) → F.incidence.PieceIsThree V B) ∧
      (data.incidence.PieceIsFour (Finset.univ \ D) (B.image decode) → F.incidence.PieceIsFour V B) := by
  intro F atoms decode V B contained
  let ports := generalCutOutputPortEquiv data wf A true
  let nativeWf := generalCutOutputData_wellFormed data wf A true
  have nativeRegular := generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  obtain ⟨kinds, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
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
        data.incidence.pieceDegree (Finset.univ \ D) (B.image decode) (decode a) :=
    q1217_actual_free_piece_degree data wf regular A D inside B contained a member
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
          (ports p).val ∈ data.incidence.fixedPiecePortsAt (Finset.univ \ D) (B.image decode) n := by
        rw [data.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed regular
          (by rw [one]; exact Finset.mem_singleton_self n)]
        apply (data.incidence.mem_fixedPortsIn _ _ _).mpr
        have oldOwner : data.incidence.portAtom (ports p).val = n :=
          (owners p).trans ((congrArg decode owner).trans decoded)
        refine ⟨oldOwner, ?_⟩
        apply (p1218_actual_free_output_fixed_sdiff_iff data wf A D inside p).mp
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
