# Lattice entry and branch coverage

[Paper, §5](../../main.pdf) · [Lean replay](result.json) · [Independent kernel check](kernel-result.json) · [Remaining obligations](../PLAN.md)

## Scope

[EntryCoverage](EntryCoverage.lean) starts from a putative powerful product. The theorem `oddCentre` uses the odd-centre height estimate at length three. Theorem `fourCentre` uses a permitted length-four position, family residue and height estimate. Theorem `lateCentre` at lengths nine and ten uses the centre selection and bounds in `Short.Route`. The conclusions include the equation for the centre, restrictions on the cube factor and an integral pair in the search lattices. The two index lemmas recover the inequalities and primitivity tests for the ordinary and half-integral orders.

[EntryJoin](EntryJoin.lean) defines `Search`. For $M=u^2v^3$ the two vectors satisfy
$t^2s^3=lr m^6\alpha$, with norms $lm^3u$ and $rm^2v$. At least one of $u,v$ is at most any cutoff $C$ with $M<(C+1)^5$. Here $M$ is the remaining norm after stripping the local factor from the neighbour. It differs from the largest term of the interval.

* [Descent](EntryReduce.lean) translates the generator of the ideal, then lowers its positive index when necessary. [The case split](EntryCases.lean) includes trace one and ramification at two.
* [Basis existence](EntryBasis.lean) uses a positive determinant of minimum size. Remainder division gives coordinates for every element of the ideal. Among pairs with that determinant a minimum sum of norms gives the required angle and length bounds. In an imaginary order, `represented` supplies both bases and hits when the two scales are positive.
* [Gauss reduction](EntryGauss.lean) treats any pair already spanning the ideal. The model swaps and negates vectors, then subtracts a nearest multiple when the scalar product is too large. `dotRound` relates rounding with the doubled scalar product to the worker's integer expression. The shear preserves the lattice and strictly reduces the sum of norms. The theorem `gaussHit` gives a terminating path with a hit.
* [Integrality](EntryDiv.lean), [the sign test](EntrySign.lean), [the recursive path](EntryPath.lean) and [the sectors](EntryRays.lean) show that the branch containing a solution survives the modeled sign, primitivity and norm tests. An axis solution is treated separately. The bound has to admit the solution's norm.

The model does not certify that each worker constructs the same ideals and spanning bases, chooses the correct orientation, computes exact machine values or visits every surviving branch. Loop coverage, the remaining filters and the final exclusions still have to be joined to these theorems. No premise of `Lattice.all_widths_reduced` is discharged by this replay alone.

## Replay

Use the build directory printed by the [lattice replay](../lattice/README.md#replay) as `LATTICE`. Use the same exporter and Nanoda settings as in the [kernel guide](../README.md#independent-kernel-check). From the repository root run

```sh
sup=papers/powerful-products/supplementary
nice -n 10 python3 -B "$sup/entry/replay.py" "$LATTICE"
```

Set `ENTRY` to the new directory printed after `Build in`. Run

```sh
nice -n 10 python3 -B "$sup/lattice/kernel.py" "$LATTICE" --entry "$ENTRY"
```

The first check rebuilds fifteen files, checks 22 explicit axiom reports and tests two false variants of [a Gaussian example](EntryTest.lean). The vector $(2,1)$ has norm five and real part $-1$ after squaring and multiplying by $1+i$. Lean must reject a cutoff of four and a move into the wrong child. The second check streams all 72 named theorems and their dependencies to Nanoda with an axiom scan. Neither step launches the computational searches.
