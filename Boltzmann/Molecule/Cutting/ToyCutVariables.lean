module

public import Boltzmann.Molecule.Cutting.ToyCutIncidence
public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# Associated variables on the actual cut edges

Each new edge copy reads its own original edge variable. Thus both ends
created from a crossing bond read the same original phase, while all atom
times remain literal. The support below is the exact image of the supplied
input support under this map. No product decomposition, measure equivalence,
or independent choice of the duplicated variables is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Duplicate an original edge variable precisely along its actual output
copies, retaining every original atom time. -/
noncomputable def toyCutAssociatedVariables (M : RawIncidence) (A : Finset M.Atom)
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d (M.toyCutIncidence A) :=
  (fun e => z.1 (M.toyCutEdgeEquiv A e).1.1, z.2)

/-- The phase at every actual output port is the original phase at that port. -/
theorem toyCutAssociatedVariables_port (M : RawIncidence) (A : Finset M.Atom)
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d M) (p : M.Port) :
    (M.toyCutAssociatedVariables A d z).1 ((M.toyCutIncidence A).portEdge p) =
      z.1 (M.portEdge p) := by
  change z.1 (M.toyCutEdgeEquiv A ((M.toyCutRaw A).portEdge p)).1.1 = _
  rw [M.toyCutRaw_portEdge_original]

theorem toyCutAssociatedVariables_time (M : RawIncidence) (A : Finset M.Atom)
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d M) (a : M.Atom) :
    (M.toyCutAssociatedVariables A d z).2 a = z.2 a := rfl

/-- Distinct copies retain their shared original phase; cutting does not
assert that the two new end variables can be chosen independently. -/
theorem toyCutAssociatedVariables_copies (M : RawIncidence) (A : Finset M.Atom)
    (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d M)
    (e f : (M.toyCutIncidence A).Edge)
    (h : (M.toyCutEdgeEquiv A e).1.1 = (M.toyCutEdgeEquiv A f).1.1) :
    (M.toyCutAssociatedVariables A d z).1 e =
      (M.toyCutAssociatedVariables A d z).1 f := congrArg z.1 h

/-- The original support transported to all actual cut-edge coordinates. -/
noncomputable def toyCutAssociatedSupport (M : RawIncidence) (A : Finset M.Atom)
    (d : ℕ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    Set (Definition73AllEdgeRealAssociatedVariables d (M.toyCutIncidence A)) :=
  M.toyCutAssociatedVariables A d '' support

/-- Two consecutive cuts still read each original port variable exactly,
through the two actual edge-copy maps in operation order. -/
theorem toyCutAssociatedVariables_twice_port (M : RawIncidence)
    (A B : Finset M.Atom) (d : ℕ)
    (z : Definition73AllEdgeRealAssociatedVariables d M) (p : M.Port) :
    ((M.toyCutIncidence A).toyCutAssociatedVariables B d
      (M.toyCutAssociatedVariables A d z)).1
        (((M.toyCutIncidence A).toyCutIncidence B).portEdge p) =
      z.1 (M.portEdge p) := by
  rw [toyCutAssociatedVariables_port, M.toyCutAssociatedVariables_port]

/-- The image-support construction respects the same ordered composition. -/
theorem toyCutAssociatedSupport_twice (M : RawIncidence) (A B : Finset M.Atom)
    (d : ℕ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    (M.toyCutIncidence A).toyCutAssociatedSupport B d
      (M.toyCutAssociatedSupport A d support) =
        ((M.toyCutIncidence A).toyCutAssociatedVariables B d ∘
          M.toyCutAssociatedVariables A d) '' support := Set.image_image ..

end Boltzmann.Molecule.RawIncidence
