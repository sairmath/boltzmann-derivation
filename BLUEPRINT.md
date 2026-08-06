# Boltzmann proof blueprint

This is the initial M0 blueprint. Node statements and dependency edges remain
review candidates until their source entries are checked against the locked
paper and recorded in `docs/STATEMENT_FREEZE.md`.

```mermaid
flowchart TD
  SRC["Locked paper and citation audit"]
  FIN["Finite molecule and cutting track"]
  DYN["Hard-sphere dynamics and cumulant track"]
  LOC["Collision-integral realization"]
  P97["Proposition 9.7"]
  P325["Proposition 3.25"]
  P61["Proposition 6.1"]
  P62["Proposition 6.2"]
  P63["Proposition 6.3"]
  T1["Theorem 1, estimate (1.18)"]

  SRC --> FIN
  SRC --> DYN
  FIN --> P97
  DYN --> P325
  DYN --> LOC
  LOC --> P61
  LOC --> P62
  P97 --> P61
  P97 --> P62
  P325 --> P61
  P325 --> P62
  P325 --> P63
  P61 --> P62
  P61 --> P63
  P62 --> P63
  P63 --> T1
  P61 --> T1
  P62 --> T1
  P325 --> T1
```

The complete graph will distinguish abstract cutting from the physical
adapter and will include every numbered load-bearing paper result.

