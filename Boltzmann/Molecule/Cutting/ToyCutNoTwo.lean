module

public import Boltzmann.Molecule.Cutting.ToyCutOperation

/-!
# No parallel ov-segments in either actual cut output

For C-atoms, an ov-segment is an actual edge identity. The existing output
maps send its incident ports and atoms to their original identities. Edge
copies on one fixed output side have an injective original-edge projection,
so the original no-parallel-segment assumption passes to either output.
The free and fixed outputs retain their independently constructed serial
line carriers; no original line carrier or output hypothesis is reused.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Every actual free or fixed cut output inherits the original explicit
`NoTwoOvSegments` assumption through its atom, port and edge-copy maps. -/
theorem toyCutOutput_noTwoOvSegments (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.NoTwoOvSegments := by
  let M := data.incidence
  let N := (data.toyCutOutput hdata A side).incidence
  let layers := data.toyCutLayers hdata A
  let links := data.toyCutLinks hdata A
  let hcut := data.toyCutData_wellFormed hdata A
  let atoms := M.toyCutOutputAtomEquiv A layers links hcut side
  let ports := M.toyCutOutputPortEquiv A layers links hcut side
  let copies := M.toyCutOutputEdgeEquiv A layers links hcut side
  let original : N.Edge → M.Edge := fun e => (M.toyCutEdgeEquiv A (copies e).1).1.1
  have hN : N.IsCMolecule := data.toyCutOutput_isCMolecule hdata A side hC
  have atoms_inj : Function.Injective (fun a : N.Atom => (atoms a).1) := by
    intro a b h
    exact atoms.injective (Subtype.ext h)
  have original_inj : Function.Injective original := by
    intro e f h
    apply copies.injective
    apply Subtype.ext
    apply (M.toyCutEdgeEquiv A).injective
    apply Subtype.ext
    apply Prod.ext
    · exact h
    · exact (copies e).2.trans (copies f).2.symm
  have original_port (p : N.Port) :
      original (N.portEdge p) = M.portEdge (ports p).1 := by
    have hp := M.toyCutOutput_port_incidence A layers links hcut side p
    change (M.toyCutEdgeEquiv A (copies (N.portEdge p)).1).1.1 = _
    rw [hp.2.2]
    exact M.toyCutRaw_portEdge_original A _
  have segment_pullback (e : N.Edge) (a : N.Atom)
      (ha : a ∈ N.segmentAtoms e) : (atoms a).1 ∈ M.segmentAtoms (original e) := by
    obtain ⟨p, hpa, hep⟩ := (N.mem_segmentAtoms e a).mp ha
    have hp := M.toyCutOutput_port_incidence A layers links hcut side p
    refine (M.mem_segmentAtoms _ _).mpr ⟨(ports p).1, ?_, ?_⟩
    · exact hp.1.symm.trans (congrArg (fun a => (atoms a).1) hpa)
    · apply (M.toy_sameMaximalOvSegment_iff hC).mpr
      exact (congrArg original ((N.toy_sameMaximalOvSegment_iff hN).mp hep)).trans
        (original_port p)
  intro a b hab e f hae hbe haf hbf
  have h := h104 (atoms a).1 (atoms b).1
    (fun h => hab (atoms_inj h)) (original e) (original f)
    (segment_pullback e a hae) (segment_pullback e b hbe)
    (segment_pullback f a haf) (segment_pullback f b hbf)
  exact (N.toy_sameMaximalOvSegment_iff hN).mpr
    (original_inj ((M.toy_sameMaximalOvSegment_iff hC).mp h))

/-- A second cut of the actual fixed remainder retains the same explicit
source assumption, for either second output side. -/
theorem toyCutSecondOutput_noTwoOvSegments (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (h104 : data.incidence.NoTwoOvSegments)
    (A B : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutSecondOutput hdata A B side).incidence.NoTwoOvSegments :=
  (data.toyCutOutput hdata A false).toyCutOutput_noTwoOvSegments
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutOutput_isCMolecule hdata A false hC)
    (data.toyCutOutput_noTwoOvSegments hdata hC h104 A false)
    (data.toyCutRemainingSelection hdata A B) side

end Boltzmann.Molecule.MoleculeData
