module

public import Boltzmann.Molecule.Cutting.ToyCutRawSerial
public import Boltzmann.Molecule.Cutting.ToyCutLinePath

/-!
# Complete cut incidence with its actual new particle lines

The intermediate original-line labels are replaced by the serial components
of the actual cut edges. The path certificate below is proved from the
original molecule's certificate and parent acyclicity; it is not an input.
Atom and port identities remain literal throughout this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Definition 8.3 cut incidence, including empty ends and the correctly
split particle-line carrier. -/
noncomputable abbrev toyCutIncidence (M : RawIncidence) (A : Finset M.Atom) :
    RawIncidence := (M.toyCutRaw A).toyCutReline

/-- Every actual output particle line is one complete oriented path, or
the singleton containing its retained empty end. -/
theorem toyCutIncidence_linePathWellFormed (M : RawIncidence) (A : Finset M.Atom)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) :
    (M.toyCutIncidence A).LinePathWellFormed :=
  (M.toyCutRaw A).toyCutReline_linePathWellFormed
    (M.toyCutRaw_bondOrientation A hpath)
    (M.toyCutRaw_nonemptyEndArity A hpath)
    (M.toyCutRaw_emptyEndArity A hpath)
    (M.toyCutRaw_parentAcyclic A hacyclic)
    (M.toyCutRaw_bottomSerial A hpath)
    (M.toyCutRaw_topSerial A hpath)
    (M.toyCutRaw_serialUnique A hpath)

/-- Relining changes no parent bond, so the actual output remains acyclic. -/
theorem toyCutIncidence_parentAcyclic (M : RawIncidence) (A : Finset M.Atom)
    (hacyclic : M.ParentAcyclic) : (M.toyCutIncidence A).ParentAcyclic :=
  M.toyCutRaw_parentAcyclic A hacyclic

/-- Two consecutive cuts both have complete path certificates, on the
second cut's actual input edges and new line carrier. -/
theorem toyCutIncidence_twice_linePathWellFormed (M : RawIncidence)
    (A B : Finset M.Atom) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) :
    ((M.toyCutIncidence A).toyCutIncidence B).LinePathWellFormed :=
  (M.toyCutIncidence A).toyCutIncidence_linePathWellFormed B
    (M.toyCutIncidence_linePathWellFormed A hpath hacyclic)
    (M.toyCutIncidence_parentAcyclic A hacyclic)

end Boltzmann.Molecule.RawIncidence
