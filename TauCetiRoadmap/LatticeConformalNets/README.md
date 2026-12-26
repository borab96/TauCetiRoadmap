# Roadmap: lattice conformal nets

**Summary.** A positive definite even integral lattice `L` gives a chiral quantum field theory
on the circle. In an arc one can vary a torus-valued loop and return to the identity, possibly
after winding. The loops of winding zero give free currents. The other loops move between
charges. Construct the bounded operators for both kinds of loop, prove that operators in disjoint
arcs commute, and show that the von Neumann algebras they generate form a conformal net `A_L`
of central charge the rank of `L`.

Prove strong additivity, the split property and complete rationality. The irreducible sectors
form the discriminant group `L^⋆/L` under fusion, each has statistical dimension one, and a
sector represented by `λ` has rotation phase `exp(πi B(λ,λ))`. For two arcs with disjoint
closures the algebra of their union has index `|L^⋆/L|` in the commutant of the algebra of
the complementary arcs. Thus a unimodular lattice gives a holomorphic net. Compare this
construction on each arc with the one from the unitary lattice vertex operator algebra.
Prove that weight-one fields generate the vacuum space exactly when the norm-two
vectors generate the lattice over the integers.

**IntegralLattices** supplies the lattice and discriminant form. **QuantumFoundations** gives
the symmetric Fock space operators. **VonNeumannAlgebras** supplies closure, tensor products
and modular theory. The proposed **MathematicalQuantumTheoryDictionary** specifies the common language
for conformal nets, representations and smeared fields. **VertexOperatorAlgebrasAndTensorCategories**
constructs the algebraic lattice fields whose Hilbert space realization is compared here.

Layers 0 and 1 fix the arithmetic, loop geometry and phases. Layer 2 constructs the
representation and computes its spectrum. Layers 3 and 4 construct the Möbius covariant net
and then its diffeomorphism action and split inclusions. Layer 5 identifies the sectors and
the two-interval algebra. Layer 6 makes the comparison with vertex operators. Layer 7 tests
the construction on individual lattices and ordered inclusions.

## How to read the build

| First usable result | Last local input | Work that can proceed independently |
| --- | --- | --- |
| Finite grade counts | §0.3 | Loop analysis and Hilbert completion |
| Local algebras on arcs | §3.1 | Stress tensor, trace estimates and vertex operators |
| Standard ordered pair | §7.4 via §§3.4 and 4.2 | Split, sectors and the vertex operator comparison |
| Tensor product of lattice nets | §4.4 | Spatial split inside one net |
| Two-interval index and sector list | §5.4 | Identification with the lattice vertex operator algebra |
| Weight-one generation | §6.4 | Two-interval index and sector exhaustion |
| Two rank-24 first grades | §7.5 via §0.3 | Spatial comparison of their ordered pairs |

## Conventions

[Suggested.lean](Suggested.lean) checks the signs of §0.2, finite vacuum
grade counts of §0.3 and the passage from commuting bounded generators to
locality in §3.1. The Hilbert realization and the disjoint-support identity
for the actual loop operators are separate targets.

* `L` is a full lattice in a finite-dimensional rational space, with positive definite
  symmetric form `B` integral on `L` and `B(α,α) ∈ 2ℤ` there. Write `r = rank L`,
  `Q(x) = B(x,x)/2`, `E = L ⊗ ℝ` with this metric and `E_ℂ` for its complexification.
  Distinguish the bilinear extension of `B` from the Hermitian inner product, linear in the
  second variable. Include rank zero. Statements about type III factors, proper interval
  inclusions or nonzero currents require `r > 0`.
* Parametrize the positively oriented circle by `z = exp(iθ)`, with period `2π`.
  Write `av` for integration against `dθ/(2π)` over one period starting at zero, and
  `û(n) = av(e^(−inθ) u(θ))`. Rotations act on loops by `f(θ) ↦ f(θ−t)` and on states by
  `exp(itL₀)`. The torus is `T = E/(2πL)`. To compare with Dong–Xu's unit period divide
  both angles and lift values by `2π`.
* Intervals are nonempty connected nondense open arcs, `I′` the interior of the complement.
  Write `M′` for the commutant of an operator algebra. For an open set `O`, `A(O)` is the
  join over arcs it contains. A localized smooth loop has **closed support in the arc**,
  measured after passing to `T`. A localized diffeomorphism fixes the complementary arc
  pointwise. Keep the endpoint approximation between these conventions explicit.
* Use complex Hilbert spaces, unitaries and spatial equivalences throughout. A net
  equivalence carries the vacuum exactly and matches every named arc algebra. State
  covariance intertwinings separately.

## Layer 0: lattices, phases and the charge torus

### 0.1 Charges and characters

On `TauCeti.IntegralLattice` identify the real model of `L` and the image of its rational
dual with the two discrete subgroups of `E` given by `L` and
`{x | ∀ α ∈ L, B(x,α) ∈ ℤ}`. Prove the reverse inclusion for the latter by inverting a
rational Gram matrix. Transport norms, bounded shells, orthogonal sums and isometries.
Identify the continuous characters of `E/(2πL)` with `L^⋆` by
`a ↦ exp(iB(a,λ))`, with inversion and orthogonality in lattice coordinates. Treat
`E/(2πL^⋆)` in the same way. Identify the pairing on `D = L^⋆/L` with
`b([λ],[μ]) = B(λ,μ) mod ℤ` and prove that exponentiating it identifies `D` with its
character group. Identify `q([λ]) = Q(λ) mod ℤ` and its polar form with the native
discriminant maps.

*Needs:* Tau Ceti `IntegralLattice`, rationalization, real model, dual, discriminant and bounded
shell API; Mathlib `ZLattice`, `AddCircle`, quotient groups and Fourier characters.

**Checks.** For `B(e,e)=2m` on `ℤe`, `m>0`, the class of `e/(2m)` generates a cyclic
group of order `2m` with quadratic value `1/(4m)`. The even hyperbolic plane has infinitely
many vectors of norm zero. Evenness alone gives no finite energy shells.

### 0.2 Signs and their changes

Use a normalized bimultiplicative `ε : L × L → {±1}` with

    ε(α,α) = (−1)^Q(α),      ε(α,β) / ε(β,α) = (−1)^B(α,β).

Construct one from the strict lower triangle `Matrix.orderedSignForm` of an ordered
integral Gram matrix and the half-diagonal in the exponent. Compare with
`Matrix.signFactorSet`, which omits the diagonal. The cochain with sign exponent
`Σ_i Q(e_i) x_i(x_i−1)/2` accounts for the difference in a basis `e_i`. Prove the
cocycle identity and deduce the second identity by polarization. For any two such choices and lattice
isometry `φ : L ≃ M` construct a sign cochain `t` with `t(0)=1` and

    ε_L(α,β)t(α+β) = t(α)t(β)ε_M(φα,φβ).

Give the action of changing `t` by a character and the composition and inverse rules for
lifted isometries. Include the transpose choice `εᵒᵖ` with cochain `(−1)^Q` and the
product choice on an orthogonal sum. Compare with the algebraic charge cocycle in Layer 6.

*Needs:* Tau Ceti `IntegralLattice.quadraticForm` and `Matrix.orderedSignForm`; Mathlib bases, integer powers and finite sums.

**Checks.** For the two simple roots of `A₂` the signs in opposite orders differ. An
untwisted shift in every charge would fail this test. For a norm-one vector a commutator
sign `−1` with itself is impossible.

### 0.3 Finite grade labels before completion

For a finite frame index set of size `r` let `p_r(k)` count the finite occupations
of pairs (positive frequency, frame index) of total weight `k`, counting each
particle with its frequency. Prove the vacuum grade labels of energy `n` are
the disjoint union, over `0 ≤ j ≤ n`, of a vector of squared length `2j` and
an occupation of weight `n−j`. In particular their finite cardinality is

    a_L(n) = Σ_{j=0}^n r_L(2j) p_r(n−j),       a_L(1) = r + r_L(2),

where `r_L` is the native representation number. Compare `p_r` to the dimension
of the algebraic Fock weight piece with a basis indexed by this frame.
Use the same decomposition for a dual coset with its shifted energies.
§2.3 will identify these labels with the spectrum of a Hilbert space operator.

*Needs:* Tau Ceti `IntegralLattice.representationNumber` and
`HeisenbergFockSpace.finrank_weightPiece`; Mathlib `Finsupp.weight`.

**Checks.** In degree zero only the empty occupation at charge zero survives.
For every valid simply laced root lattice the first count is rank plus the
number of roots, in particular `n+n(n+1)` for `Aₙ` and `248` for `E₈`.
For every rootful Niemeier row it is `24` plus the row's root count.

## Layer 1: localized loops and their central extension

### 1.1 Lifts, supports and fragmentation

Realize `LT = C^∞(S¹,T)` as smooth `f : ℝ → E` with `f(θ+2π)=f(θ)+2πα` for
`α∈L`, modulo constant `2πL`. Prove lifting, uniqueness up to that subgroup, the
formula for winding under addition, inversion and orientation-preserving pullback, and
the unique decomposition

    f(θ) = θα + a + u(θ),      av u = 0,      u periodic,

where `a` is taken modulo `2πL`. Compare the smooth topology with the product of discrete
winding, the constant torus and the smooth mean-zero space, using uniform convergence of
each derivative in local lifts. Prove continuity of the group operations and of pullback.

For every arc `I` construct a smooth switch rising from `0` to `2πα` in a compact
subarc of `I`, then extending by the winding rule. The subgroup `L_I T` of loops supported
in `I` maps onto `L`. Its kernel consists of periodic lifts which can be chosen zero off a
compact subset of `I`. Prove this exact sequence and show that one switch for each member
of a basis, together with the kernel, generates `L_I T`. Fragment a loop over any cover of
its arc by subarcs, and over any open arc cover of the circle for a global loop. First
remove winding in one subarc, then use a smooth partition of unity on the periodic lift.

*Needs:* §0.1;
circle intervals (MathematicalQuantumTheoryDictionary 4.1);
Mathlib covering maps, smooth bump
functions and partitions of unity.

**Checks.** A cut outside a localized switch exhibits the two constant values `0` and
`2πα` of its lift on the two sides. Demanding a compactly supported real lift on that
chart loses all nonzero windings. An arc crossing `1∈S¹` still admits every winding.

### 1.2 The one-particle map

Let `K=ℓ²(ℕ_{>0}, E_ℂ)`. For a real smooth periodic function put

    h(u)_n = −i√n û(−n),        av B(u′,v) = −2 Im ⟨h(u),h(v)⟩.

Prove rapid decay, termwise differentiation, the displayed identity, and real density in
`K` by trigonometric polynomials. Complete modulo constants for the seminorm
`‖h(u)‖² = Σ_{n>0} n‖û(−n)‖²`. Identify this completion with real `H^(1/2)` modulo
constants by its Fourier coefficients. Prove the equivalent double-integral seminorm with
kernel `|e^(iθ)−e^(iφ)|⁻²`. Prove boundedness of multiplication by a smooth function in the
inhomogeneous norm and strong continuity of smooth orientation-preserving changes of
variable on the quotient. Retain the mean separately in estimates on charged states.

*Needs:* §0.1; Mathlib `fourierCoeff`, `AddCircle`, Parseval, `lp` and Bochner integration.

**Checks.** For `u=x cos θ` and `v=x sin θ` the derivative pairing is `−B(x,x)/2`.
Rotating `u` by `t` multiplies component `n` of `h(u)` by `exp(int)`.

### 1.3 The multiplier and the disjoint-support calculation

For `f=θα+a+u` and `g=θβ+b+v` define

    c(f,g) = ε(α,β) exp(−iB(a,β) − i Im ⟨h(u),h(v)⟩).

Prove independence of representatives, normalization, continuity and the cocycle identity.
Construct the central extension with product `(f,z)(g,w)=(f+g,zw c(f,g))`, giving the
inverse, change-of-section formula and action of lifted lattice isometries. Its commutator is

    c(f,g)/c(g,f) = (−1)^B(α,β) exp i[B(α,b) − B(β,a) + av B(u′,v)].

Prove invariance of the commutator under reparametrization, including changes of cut.
For disjoint supports prove it is one by integrating on lifts. Keep the boundary term
from the affine part. The full exponent, including `πB(α,β)`, is
`av B(f′,g) − B(f(0),β)`. At a common cut with both lifts initially zero, `g` is
`2πL`-valued wherever `f` varies. Justify integrality by finite fragmentation if the
supports are disconnected. Compare with Dong–Xu, Definition 3.1, **on lifts**. Multiplying
`c` by `exp(i[B(a,β)+B(b,α)]/2)` gives the symmetrized convention. Track the change
of section there before descending, since a half-pairing phase can change sign under a
change of lift.

*Needs:* §§0.2, 1.1 and 1.2.

**Checks.** A constant `a` against a winding `β` gives `exp(−iB(a,β))`. The periodic
oscillator part alone would give one. Two disjoint switches along the simple roots of
`A₂` have sign `−1` and continuous phase `−1`.

## Layer 2: charged Fock spaces and bounded operators

### 2.1 The vacuum and the coset spaces

Use the symmetric Hilbert Fock space `F=Γ_s(K)`. For `λ∈L^⋆` put

    H_λ = ⨁̂_{γ∈λ+L} F_γ,       F_γ = F,       Ω = |0⟩ ⊗ Ω_F ∈ H_0.

Use `F_0` for the zero-charge summand, `H_0` for the **whole** vacuum representation.
Construct the isometries of summands, orthogonal charge projections and the Hilbert basis
of normalized occupation vectors `|γ,m⟩`. Here `m` is finitely supported on positive
frequencies and an orthonormal frame of `E`, with nonnegative integer entries. Prove the
factorial normalization, density, separability, and change-of-frame formula by second
quantization. Give the exponential-vector identity for the displacement
`W(x) = π_F(W_D8(−i√2 x))` in the OperatorAlgebraDynamics convention,

    W(x)e(z) = exp(−‖x‖²/2 − ⟨x,z⟩) e(z+x),
    W(x)W(y) = exp(−i Im ⟨x,y⟩) W(x+y).

Prove the vacuum and coherent matrix coefficients, the adjoint formula and strong
continuity. Identify the Fock factorization of an orthogonal sum on exponential vectors.

*Needs:* §§0.1 and 1.2;
OperatorAlgebraDynamics §D8;
QuantumFoundations §§6.3 and 6.4;
VonNeumannAlgebras Layer 2;
Mathlib `HilbertBasis` and Hilbert direct sums.

**Checks.** For `x ≠ 0`, `W(x)Ω_F` has vacuum component `exp(−‖x‖²/2)` and
`‖W(x)−1‖=2`. Strong continuity cannot be replaced by norm continuity.

### 2.2 Loop implementation and uniqueness

On the summand `γ=λ+δ` define the unitary `P_λ(f)` by

    |γ⟩ ⊗ ξ ↦ ε(α,δ) exp(−iB(a,γ)) |γ+α⟩ ⊗ W(h(u))ξ.

Prove it is well defined and strongly continuous, with product multiplier `c` of §1.3
independent of `λ`. Give the adjoint, the entire coherent-state kernel and the
intertwiner for a change of coset representative. Show that constants distinguish all
charges, that the zero-mean periodic loops generate all bounded operators on the oscillator
factor, and that the winding translations connect the entire coset. Deduce irreducibility
and prove equivalence of these central-extension representations exactly for equal cosets.

For the vacuum write `P=P_0`. Prove uniqueness on any realization with the same kernel
and action on a total set of charged coherent vectors by extending the isometry on their
span. For a lifted lattice isometry use `|γ⟩ ↦ t(γ)|φγ⟩` on vacuum charges and the
second quantization of `φ`. Prove that it conjugates `P(f)` to `t(α)P(φf)`. Give
the corresponding transported coset formula, with the new origin `φλ`.

*Needs:* §§0.2, 1.3 and 2.1; QuantumFoundations §6.4; VonNeumannAlgebras §1.3.

**Checks.** The projection to `F_0` commutes with all zero-winding operators but fails
to commute with a switch of nonzero winding. For `λ∉L^⋆` a lift change can alter a
constant-loop operator. A general real charge does not give this representation of `LT`.

### 2.3 Rotation energy and finite grades

On the occupation basis construct the diagonal self-adjoint operator with eigenvalues

    E(γ,m) = Q(γ) + Σ_{n,j} n m(n,j).

Give the maximal square-summability domain, the finite-energy core and the identity with
the sum of the charge term and the second quantization of frequency. Prove

    exp(itL₀) P_λ(f) exp(−itL₀) = exp(it Q(α)) P_λ(f(·−t)).

The ground energy is `min_{γ∈λ+L} Q(γ)`. Its multiplicity is the size of the minimizing
shell. Prove finiteness of every bounded spectral projection, the vacuum kernel
`ker L₀ = ℂΩ` on `H_0` and `exp(2πiL₀)=exp(2πiQ(λ))1` on `H_λ`.

Identify the eigenspaces by the basis decomposition in §0.3. In particular
the first multiplicity in the vacuum representation is `r + r_L(2)`.

*Needs:* §§0.3 and 2.1–2.2; QuantumFoundations §6.3;
OperatorTheory/UnboundedOperators §1.1.

**Checks.** For `L=⟨2⟩` the nontrivial coset has ground energy `1/4` with
multiplicity two.

### 2.4 Characters and heat traces

For `0<s<1` prove trace class and the absolutely convergent identity

    Tr_{H_λ}(s^L₀) = (Σ_{γ∈λ+L} s^Q(γ)) ∏_{n≥1} (1−s^n)^(−r).

Use the Gaussian lattice sum and monotone finite-mode products with a summable logarithm
bound. Identify the coefficient of every vacuum degree by convolution of finite shells
with `r`-colored partitions. On the upper half-plane with `s=exp(2πiτ)` use
`exp(2πiτx)` for fractional powers. Prove the corresponding complex trace identity,
including the shift `−r/24` for the quotient by `η(τ)^r`.

*Needs:* §§0.3 and 2.3; OperatorTheory/OperatorIdeals §B5;
VonNeumannAlgebras Layer 4; ThetaSeries §§3.1–3.3;
Mathlib Dedekind eta and infinite products.

**Checks.** The unshifted vacuum series starts at one. For `r>0` dividing the theta
series by `η^r` gives a leading power `s^(−r/24)`.

### 2.5 High temperature and the number of independent currents

With `D=L^⋆/L`, prove the following asymptotic as `t ↓ 0`.

    Tr_{H_λ}(exp(−tL₀)) ∼ |D|^(−1/2) exp(π²r/(6t)).

Apply Poisson summation to the translated Gaussian and the inversion law
for eta. Give the uncharged oscillator factor separately, asymptotic to
`(t/(2π))^(r/2) exp(π²r/(6t))`.

Deduce the following test for another nonnegatively integer-graded Hilbert
space. Assume finite grades, a unit vacuum of degree zero, and operators
`aᵢ(n)` for `1 ≤ i ≤ k` and nonzero integer `n` on the algebraic graded sum.
They lower degree by `n`, satisfy the adjoint identities with `aᵢ(−n)` on
that domain and obey

    [aᵢ(m), aⱼ(n)] = m δᵢⱼ δ_{m+n,0} 1.

Show by commuting positive modes through negative words that the factorially
normalized occupation vectors on the vacuum are orthonormal. This gives
at least `p_k(n)` states in degree `n`. If the other heat trace is finite
for every `t>0` and its ratio to the lattice vacuum trace stays bounded as
`t ↓ 0`, prove `k ≤ r`. Give the stronger conclusion that for `k>r` the
ratio tends to infinity. No identification of either local algebra is needed.

*Needs:* §§0.3 and 2.4; ThetaSeries §4.3; Mathlib inversion of Dedekind eta
and asymptotic equivalence.

**Checks.** The coset to vacuum trace ratio tends to one. A model with
the same graded dimensions as an `E₈` site cannot support nine such
currents. This is only an upper bound on the number of independent
commuting directions.

## Layer 3: the circle net and its Möbius action

### 3.1 Generated algebras and charts

For every arc define on `H_0`

    A_L(I) = {P(f) | f ∈ L_I T}′′.

Implement this as the generated von Neumann algebra, proving the bicommutant expression
from the adjoint and unit laws. Prove isotony and locality by passage from the generators
to both closures. Prove additivity for covers of an arc, inner continuity by compactly
contained arcs, and `⋁_I A_L(I) = B(H_0)` by fragmentation and irreducibility. In
particular `Ω` is globally cyclic. Write `C(I)` for the algebra generated on the same
space by the kernel in §1.1. Prove the switch generation formula for `A_L(I)` over
`C(I)`. Under the gauge action `Ad P(a)` of constants, identify the fixed algebra with
`C(I)` by averaging words, and the spectral subspace of each winding as `C(I)` times
one switch. Identify the restriction of `C(I)` to `F_0` with the vacuum current algebra.
Prove this restriction faithful by local unitary equivalence of all charge restrictions,
implementing their constant-mode difference by a compensating profile outside `I`.

Compare with bounded charts obtained by deleting a point of the circle. For intervals
avoiding the cut identify the chart and circle generators by extension through the
constant collars. For arbitrary arcs prove compatibility on overlaps and recover the
algebra from a cover by charts. Give the exact relation between the unbounded rays of
a chart and joins of bounded intervals in it.

*Needs:* §§1.1, 1.3 and 2.2; VonNeumannAlgebras §§1.1 and 1.3; VonNeumannAlgebras Layer 4;
Tau Ceti `VonNeumannAlgebra.adjoin`; Mathlib compact group integration.

**Checks.** Omitting winding in a nonzero lattice leaves `Ω` in a proper global cyclic
subspace. One cut does not give a bounded chart containing every arc.

### 3.2 Currents and the stress tensor on the finite-energy core

On each `H_λ` let `J_0(x)` act by `B(x,γ)`, `J_n(x)` for `n>0` by `√n` times
annihilation in frequency `n` along real `x`, and `J_{−n}(x)` by the corresponding
creation operator. Extend complex linearly. Prove the current commutator
`[J_m(x),J_n(y)] = m δ_{m+n,0} B(x,y)1` and the adjoint formula with conjugated
argument. For a real periodic test `u` prove that the closure of
`J(u)=Σ_n J_n(û(n))` is self-adjoint and `P_λ(u)=exp(−iJ(u))`.

For an orthonormal real frame `e_j` set

    L_n = ½ Σ_j Σ_{k∈ℤ} :J_{n−k}(e_j) J_k(e_j): ,

where `j` ranges over the frame, `k` over all integers and creation modes stand on
the left. Establish local finiteness on the algebraic core, frame independence, the
adjoint relation, agreement of `L_0` with §2.3 there and

    [L_m,J_n(x)] = −n J_{m+n}(x),
    [L_m,L_n] = (m−n)L_{m+n} + (r/12)(m³−m) δ_{m+n,0} 1.

Compute the scalar by normal ordering on the ground vectors and check `L_{−1}Ω=0`.
Prove energy estimates on the finite core, with `R=1+L₀`,
`‖J_n(x)ξ‖ ≤ C‖x‖(1+|n|)^(1/2)‖R^(1/2)ξ‖` and
`‖L_nξ‖ ≤ C(1+|n|)^(3/2)‖Rξ‖`, allowing `C` to depend on the rank.

*Needs:* §§2.1–2.3; QuantumFoundations §6.4; OperatorTheory/UnboundedOperators §§5.1 and 5.3.

**Checks.** The central term vanishes on `m=−1,0,1` and `‖L_{−2}Ω‖²=r/2`.
The formula with no zero modes would give energy zero to every charge ground vector.

### 3.3 Smooth vectors and the three Möbius generators

Put `D_∞ = ⋂_{k≥0} Dom R^k`, with graph seminorms `‖R^k·‖`. Prove that
finite-energy truncations converge there, the smeared operators of §3.2 act continuously
there, and `P_λ(f)` and its adjoint preserve this space. Obtain the last assertion first
on coherent vectors with rapidly decreasing amplitudes, with graph bounds from the
displaced number and frequency operators. For `T(X)=Σ_n X̂(n)L_n` and real smooth
scalar `X` justify, as identities on `D_∞`,

    P_λ(f) J(v) P_λ(f)* = J(v) − av B(f′,v) 1,
    P_λ(f) T(X) P_λ(f)* = T(X) − J(X f′) + ½ av(X B(f′,f′)) 1.

Integrate the modes `−1,0,1` to the universal covering group of Möbius transformations.
Prove essential self-adjointness for real `X` in the span of `1, cos θ, sin θ`, analytic
vector estimates for their finite words on bounded energy vectors, convergence of the
local exponential products with the Lie group relations, and continuation to the cover.
Identify the lifted rotation and the central deck action from §2.3. On `H_0` descend
to a genuine strongly continuous representation `U` of Möb. Prove invariance of `Ω`
and uniqueness up to phase.

Show for each such flow `g_t` that conjugating `P_λ(f)` gives `P_λ(f∘g_t⁻¹)` up to
phase. Differentiate the lifted smooth path on `D_∞` using the multiplier and the
second identity, integrate the remaining scalar, and deduce **exact** commutation if
the vector field is supported off the loop. Prove the projective covariance for every
Möbius transformation by products. Conclude the Möbius covariant net axioms on
`H_0`, prior to any vertex operator comparison.

*Needs:* §§2.3 and 3.1–3.2;
Möbius and conformal net axioms (MathematicalQuantumTheoryDictionary 4.1–4.2);
OperatorTheory/UnboundedOperators §5.3;
Mathlib matrix exponentials and covering maps.

**Checks.** The deck element in the nontrivial `⟨2⟩` sector acts by `i`.
A genuine action of Möb on the vacuum does not give this descent for each sector.

### 3.4 Local standardness and modular action

For the resulting net prove cyclicity of `Ω` for every `A_L(I)` by positive-energy
continuation of matrix coefficients of translated words from subarcs and additivity.
Locality gives separation. Write `δ_I(s)` for dilations `x ↦ e^s x` in an oriented
Möbius chart taking `I` to the positive ray. Prove the geometric modular action and
Haag duality

    Δ_I^(it) = U(δ_I(−2πt)),      A_L(I)′ = A_L(I′).

Include the proof of the Möbius net results used here. Establish positive translation
energy by rescaling rotations. Prove the half-sided translation commutation relation
with modular unitaries by strip continuation of the Tomita relation for a positive
generator. Apply it at both endpoints, compare the residual internal symmetries on
complementary intervals, and identify the modular group. Prove that modular conjugation
carries each arc algebra to that of the reflection `x ↦ −x` in this chart. Deduce outer regularity.

Prove that the dilation fixed space is the vacuum line by contraction of the two
unipotent groups. Prove triviality of the centralizer and the type III₁ conclusion for
positive rank, including the modular-spectrum argument from an ergodic faithful normal
state. Exclude the scalar case by two local currents with nontrivial commutator. Apply
the same Möbius argument to the current net on `F_0`.

*Needs:* §§3.1–3.3; VonNeumannAlgebras Layers 4 and 10; VonNeumannAlgebras §11.9;
Mathlib holomorphic functions and analytic continuation.

**Checks.** For the inclusion of rays `(1,∞) ⊂ (0,∞)` the outer modular group
takes the smaller algebra into itself for `t ≤ 0`. Reversing the sign of the
dilation parameter reverses the half-sided convention.

## Layer 4: diffeomorphisms, strong additivity and split inclusions

### 4.1 Integrating the stress tensor

For every smooth real `X` prove essential self-adjointness of `T(X)` on the finite
core, estimates for `[R^k,T(X)]` relative to `R^k`, and continuity of the resulting
flows on `D_∞`. Prove the integration theorem needed for this positive-energy Virasoro
action. Construct evolution for smooth time-dependent real vector fields by piecewise
constant approximation with uniform graph-norm bounds. Establish composition, inverse
and strong continuity under smooth variation of paths. Use the Virasoro commutator in a
two-parameter variation to show that fixed-endpoint homotopies change the evolution by
a scalar. Identify the fundamental group by retracting circle diffeomorphisms to rotations
using lifts. Use the deck action to descend the projective action to `Diff₊(S¹)`
on each `H_λ`. Verify agreement on Möb and central charge `r`.

Apply the conjugation identities of §3.3 along these paths to get covariance of the
local algebras. For `g` fixing `I′` pointwise use a path with the same fixed arc.
Show exact commutation of its implementer with every `P(f)` supported in `I′` and
use duality to conclude `U(g) ∈ A_L(I)` on the vacuum space. Include diffeomorphisms
whose support meets the endpoints, using approximation by interior supports with
convergence of all derivatives. This proves the conformal net axioms.

*Needs:* §§3.3 and 3.4;
Möbius and conformal net axioms (MathematicalQuantumTheoryDictionary 4.1–4.2);
OperatorTheory/UnboundedOperators §5.1;
Mathlib smooth ordinary differential equations.

**Checks.** For `r>0`, `T(cos 2θ)Ω=L_{−2}Ω/2≠0`. A vacuum fixed projectively by
every diffeomorphism would fail this test.

### 4.2 Removing an interior point

For `p∈I` prove density of `C_c^∞(I∖{p},E)` in `C_c^∞(I,E)` in the inhomogeneous
`H^(1/2)` norm. Construct smooth functions equal to one near `p`, supported in a
fixed subarc, whose norms tend to zero. Use the normalized sums
`Σ_{n=1}^N cos(n(θ−p))/n` divided by `Σ_{n=1}^N 1/n`, smooth truncation to a
plateau, and the multiplication and difference estimates of §1.2. Pass by strong
continuity to the current algebras, keeping control of the mean on every charge.
Choose all basis switches in one component. For the two components `I₁,I₂` prove

    C(I) = C(I₁) ∨ C(I₂),      A_L(I) = A_L(I₁) ∨ C(I₂) = A_L(I₁) ∨ A_L(I₂).

Iterate for finite sets of removed points. Deduce duality on the punctured line,
writing the exterior as the two rays and using §3.4 on the circle.

*Needs:* §§1.2, 2.2, 3.1 and 3.4; strong additivity (MathematicalQuantumTheoryDictionary 4.8).

**Checks.** Shrinking a fixed nonconstant smooth bump by linear rescaling alone need
not send its half-derivative seminorm to zero. Its contribution from pairs of points
in the scaled support stays bounded below by a positive constant.

### 4.3 From the heat trace to spatial products

For `cl I ⊂ J` prove the modular nuclearity estimate for
`x ↦ Δ_J^(1/4)xΩ` on `A_L(I)`. Use the interval calculation of
Buchholz–D’Antoni–Longo. Prove bounded extension and trace-class factorization of
`Δ_J^(1/4) Δ_I^(−1/4)` through `exp(−sL₀)` for some `s>0` determined by the
nested pair. Include the Möbius decomposition and analytic continuation with domains.
Compose with the contraction `x ↦ Δ_I^(1/4)xΩ`. Prove that the resulting summable
rank-one expansion gives a normal extension of the vacuum functional on
`A_L(I) ⊙ A_L(J)′` to the spatial tensor product, using the corresponding
`Δ_J^(−1/4)` estimate on the commutant. Identify the multiplication representation
as a faithful normal isomorphism onto the join, using cyclicity, factoriality and the
GNS representation. Use standard form to implement the isomorphism spatially.

Exhibit a type I factor between `A_L(I)` and `A_L(J)`. For arcs with disjoint
closures obtain a single cyclic separating unit vector implementing the product
of both vacuum restrictions on the joint algebra. Verify the reverse implication
from a spatial tensor decomposition to the intermediate factor and the product
vector.

*Needs:* §§2.4 and 3.4; the split property (MathematicalQuantumTheoryDictionary 4.7);
VonNeumannAlgebras Layers 2, 3, 4 and 10; VonNeumannAlgebras §11.3;
OperatorTheory/OperatorIdeals §B2.

**Checks.** The positive separation gives `s>0`. With equal intervals the modular
product is the identity, which is not trace class at positive rank.

### 4.4 Orthogonal sums

Prove the tensor product net formula `A_{L⊥M} ≅ A_L ⊗ A_M` via §2.1.
Match charge vacua and exponential vectors, factor localized loops on both
sides and carry every arc algebra onto the spatial tensor product. Identify
the two rotation generators by addition on the algebraic tensor core and
the projective diffeomorphism action by the sum of stress tensors. Prove
compatibility with the zero lattice, permutation of summands
and regrouping on finite products. This construction concerns independent
lattices. It does not require a split inclusion inside a single net.

*Needs:* §§0.2, 2.1–2.3, 3.1–3.2 and 4.1;
tensor products of nets (MathematicalQuantumTheoryDictionary 4.3);
VonNeumannAlgebras Layer 2.

## Layer 5: sectors and two intervals

### 5.1 Localizing a dual charge

Place the angular cut outside `cl I`. For `λ∈L^⋆` choose a smooth `E`-valued density
`w` of mean `λ` supported in a compact subarc of `I`. On loops prescribe

    ρ_w(P(f)) = exp(−i av B(w,f)) P(f).

Show this is independent of lifts in these coordinates and defines a compatible family of normal
automorphisms of the arc algebras. For each arc choose a periodic primitive with
derivative `−w` there, compensating the mean outside the arc and choosing the
integration constant to match the phase on its winding switch. Use conjugation by
this one loop on the whole algebra of the arc. Prove localization in `I`, transport
to any arc and `ρ_w ρ_v = ρ_{w+v}`. For equal means take a periodic `k` with
`k′=w−v`, `k(0)=0`. Show that `P(k)` transports `ρ_w` to `ρ_v`.

Identify this representation with the one on `H_λ`. First relabel `λ+δ` by `δ`,
giving the extra factor `exp(−iB(a,λ))` on `P(f)`. Conjugate by `P(k)` with
`k′=λ−w` and `k(0)=πλ`. Verify the formula on **every** winding and prove local
normality for the coset representation. When changing the cut, conjugate by rotations
as in §2.3 and give the intertwiner through the common coset representation. Integrating
across a jump of the chosen lift without the transition phase would spoil localization.
Transport the projective covariance of §4.1 and identify the rotation phase and lowest
energy. Show the sectors so constructed
are irreducible, coincide exactly for equal classes in `D`, and have dimension one
by the automorphism index. Their fusion is addition, their conjugates are negatives.

Compute statistics by charge transporters. Take densities proportional to a common
real bump of mean one. With a cut before both supports, transport the first charge
to the earlier disjoint arc. For transporter `u` compute `u*ρ_v(u)`, obtaining
`exp(πi B(λ,μ))` in this choice of representatives. Prove choice independence of
the self-statistics `exp(2πiq([λ]))` and double braiding `exp(2πib([λ],[μ]))`.
Reversing the exchange orientation gives the complex conjugates. Keep track of the
intertwiners for changes of representatives. A single half-pairing need not descend
to `D×D`.

*Needs:* §§0.1, 1.3, 2.2–2.3, 3.1 and 4.1;
representations, minimal index and localization (MathematicalQuantumTheoryDictionary 4.4–4.6);
VonNeumannAlgebras Layer 4.

**Checks.** A lattice charge gives a vacuum-equivalent representation, although its
localized automorphism can be nonidentity. Two different density profiles need not
have the same implementer. The formula for a nondual mean already fails the lift test.

### 5.2 Two complementary pairs of arcs on the current space

Fix `O=I₁∪I₃` with disjoint closures and `O′=I₂∪I₄` in cyclic order. Use `F_0`
first. For a closed real subspace `S ⊂ K` write `R(S)={W(x) | x∈S}′′` and `S^σ`
for the orthogonal complement under `Im ⟨·,·⟩`. Prove the Fock commutant formula
`R(S)′=R(S^σ)` for standard `S`, meaning `S+iS` is dense and `S∩iS=0`. Identify
the one-particle closed involution `x+iy ↦ x−iy` and the Fock modular operators
by polar decomposition on exponential vectors, including the graph core and
the sign for the displacement convention. Apply this to the closed real spaces
`K(O)` and `K(O′)` generated by `h(u)` for smooth functions supported in the
respective open sets. Prove standardness using the current vacuum cyclicity for
one subarc and the same argument for the complement.

Show that `K(O)^σ` consists precisely of classes of `H^(1/2)` functions constant
almost everywhere on **each** component of `O`. Different constants are allowed.
Write `p_t` for a smooth function constant `0` on `I₁` and `2πt` on `I₃`,
varying only in compact subarcs of `I₂,I₄` and linear in `t∈E`. Prove

    K(O)^σ = K(O′) + {h(p_t) | t ∈ E}.

Use the distributional derivative to get constancy. Subtract the two plateaux and
approximate a function vanishing on `O` by moving both support components strictly
inside `O′` by smooth changes of variable tending to the identity, then smoothing.
Prove the analogous formula with the regions reversed. Conclude that commuting
with all currents on `O′` **and** all `W(h(p_t))` on `F_0` characterizes `R(K(O))`.

*Needs:* §§1.2, 2.1 and 3.4; VonNeumannAlgebras Layer 10; Mathlib distributional
derivatives and convolution.

**Checks.** A nonzero difference of plateau values cannot be approximated away in
the quotient norm by functions supported in `O′`. In the single-arc calculation
there is just one constant to remove.

### 5.3 The finite group in the commutant

Place the cut in `I₄`. Return to `H_0` and put `N=A_L(O)`, `M=A_L(O′)′`. For each `d∈D` choose a
representative `λ` and a transporter `T_d=P(k)` of §5.1 from `I₁` to `I₃`,
with `T_0=1`. Thus `k` is constant on `I₂` and `I₄` with values `2πλ` and `0`, respectively.
Prove `T_d∈M`, that it normalizes `N` and that changing the profiles or lift
of `d` changes it by a unitary of `N` up to scalar. Prove the Fourier expansion

    M = Σ_{d∈D} N T_d,       with unique coefficients.

Establish the following intermediate assertions.

1. Decompose under the gauge torus of §3.1. Its spectral components span ultraweakly
   by convolution with finite Fourier kernels. A winding component becomes charge
   diagonal on multiplication by the inverse of a switch in `I₁`. Restriction to
   `F_0` is injective on the charge-diagonal part of `M`, since it commutes with
   every winding in `I₂`.
2. On this restricted algebra conjugation by `W(h(p_t))` preserves the algebra.
   Show this using `P(p_t)` upstairs, which normalizes each local algebra. For
   `t∈L` this action is trivial, by factoring the plateau loop into loops supported
   in `O′`. Decompose under `E/L`. Its fixed algebra is the restriction of `C(I₁)∨C(I₃)`
   by §5.2 and faithfulness on the diagonal part.
3. For every `λ∈L^⋆` a transporter with difference `2πλ` has character
   `t ↦ exp(2πi B(t,λ))` since `av B(p_t′,k) = −av B(p_t,k′) = 2π B(t,λ)`.
   Divide a diagonal eigenoperator by this transporter. The result is fixed.
   For `λ∈L` factor the transporter into two local loops supported in `I₁,I₃`.
   Our choice `k=0` on `I₄` avoids a residual constant loop.
4. On all of `M` take `Ad P(p_t)` for `t∈L^⋆`. Prove these actions factor
   through `D`, fix `N` pointwise, and act on the `T_d` by the distinct
   discriminant characters. Use the preceding diagonal reduction and ultraweak
   closedness of each `N T_d` to identify the fixed algebra with `N` and each
   spectral subspace with its indicated translate.

*Needs:* §§0.1, 1.1, 1.3, 3.1, 5.1 and 5.2; VonNeumannAlgebras Layer 4;
Mathlib Haar measure and Fourier approximation on tori.

### 5.4 Minimal index and exhaustion

Prove `N′∩M=ℂ1` by strong additivity at the four endpoints and global
irreducibility. Prove `N` and `M` are factors. For `d≠0` show that `Ad T_d` on
`N` is outer, since an inner implementer would leave a scalar after division, contrary
to the character. The products `T_d T_e T_{d+e}*` belong to `N`. Record the cocycle
action with its associativity law. No splitting of the representative map `D→L^⋆`
is required.

Show that the group average is a faithful normal expectation `M→N` picking out the
zero coefficient. Prove the two finite basis identities for the `T_d` and compute
the index of this expectation as `Σ_d T_d T_d* = |D| 1`. Include the proof of
the finite basis formula for the inverse operator-valued weight, by resolving
the identity in the basic construction with the translated Jones projections.
Use irreducibility for uniqueness of the expectation and hence minimality. Conclude
`μ_{A_L}(O)=|D|` for every such pair of intervals and complete rationality.

For `r>0` show that any irreducible locally normal representation can be placed
on `H_0`, equal to the identity outside either `I₁` or `I₃`. Use equivalence of
faithful normal representations of a type III factor on separable Hilbert spaces,
proving the projection comparison in its amplified commutant. Duality makes each
restriction to its localization arc an endomorphism there. An intertwining unitary
between the two placements lies in `M`. Expand it by §5.3. Use
`N ≅ A_L(I₁) ⊗̄ A_L(I₃)` and a nonzero normal slice of a nonzero coefficient to
obtain an intertwiner between the first endomorphism and one of §5.1. Prove it
intertwines on every arc by strong additivity at the localization endpoints and
normality. Irreducibility upgrades it to a scalar multiple of a unitary. This proves
exhaustion without imposing a positive-energy hypothesis on the given representation.
For rank zero classify the representations of `ℂ` directly.

*Needs:* §§3.4, 4.2–4.3 and 5.1–5.3;
sector, index and rationality definitions (MathematicalQuantumTheoryDictionary 4.4–4.6, 4.9–4.10);
VonNeumannAlgebras Layers 4 and 5;
VonNeumannAlgebras §§11.3 and 11.4;
Subfactors §2.5.

**Checks.** Prove the equivalence of unimodularity, holomorphicity (only the vacuum
irreducible sector), `μ=1` and two-interval duality. A finite list of distinct
automorphisms alone would give no upper bound on the index.

## Layer 6: identification with the unitary lattice vertex operator algebra

### 6.1 The actual completion and energy bounds

Use the lattice vertex operator algebra `V_L` of VertexOperatorAlgebrasAndTensorCategories
0.3c and its graded comparison 0.3d. Map its polynomial oscillators tensored with the
charge basis to the **algebraic** finite-energy subspace of `H_0` by sending the
generator at index `j` to `J_{−j−1}`. Match all charge ground vectors, current modes,
translation, conformal vector and Virasoro modes, as well as every grade. Pull back the
Hilbert product, prove its normalization and invariance, and give the PCT involution.
Check it on the real currents and charge vectors by the adjoint identity and extend
to all states. Extend the resulting isometry to a unitary `F_L : H_{V_L} → H_0`.
Use the cocycle `εᵒᵖ` for the VOA charge translations, transporting any other chosen
normalization by its charge cochain.

Use the energy indexing `Y(a,z)=Σ_n a_n z^(−n−d)` for weight `d`. Prove polynomial
energy bounds for every state. For a charge ground vector `e^β` its circle field
`X_β(z)=z^Q(β)Y(e^β,z)` has the normally ordered formula

    z^Q(β) exp(Σ_{k>0} J_{−k}(β) z^k/k) exp(−Σ_{k>0} J_k(β) z^(−k)/k)
      S_β^op z^J_0(β),

where `S_β^op |γ⟩ = ε(γ,β)|γ+β⟩`. Between grades `m` and `m−n ≥ 0` truncate both
oscillator series after `N=max(m,m−n)`, proving equality of the compressed coefficients.
On the unit circle express the truncated ordered exponentials by a Weyl displacement
times `exp(Q(β) Σ_{k=1}^N 1/k)`. Use the polynomial bound in `1+N`, Fourier
coefficient extraction and orthogonality of distinct output grades. Pass to current
descendants by the normally ordered product formula, with explicit control of the
truncated mode sums. Prove convergence of smooth smearings in every graph seminorm,
the adjoint inclusion and closability with `D_∞` as a common invariant core for the
closed fields.

*Needs:* §§0.2, 2.1–2.3 and 3.2–3.3;
VertexOperatorAlgebrasAndTensorCategories Layer 0;
AffineLieAlgebras §A7.1;
unitary vertex algebras and energy bounds (MathematicalQuantumTheoryDictionary 5.1–5.2);
Tau Ceti `HeisenbergFockSpace.modeOperator` and `HeisenbergFockSpace.weightPiece`.

**Checks.** `J_{−2}(x)Ω` has weight two and squared norm `2‖x‖²`. For a charge
of norm four the lowest weight is two, even with no oscillators. These tests separate
particle number, frequency and charge energy.

### 6.2 Strong locality by comparison with bounded loops

Prove covariance on `D_∞` under `P(f)` as an identity of smeared fields. For a current
use §3.3. For a charge field the distributional identity is

    P(f) X_β(e^(iθ)) P(f)* = exp(−iB(f(θ),β)) X_β(e^(iθ)).

Prove it for periodic lifts by differentiating along `P(tu)` with the current
commutator and graph estimates. For pure winding the charge shift and `S_β^op`
commute, and the change in `z^J_0(β)` supplies the missing power of `z`. Extend
disjoint-support commutation to all descendants by the current-field relations,
including the contact terms from normal ordering. Expand the normally ordered
descendants by point splitting, prove convergence after subtraction of each singular
contraction, and apply the identity where the loop is constant modulo `2πL`.
Pass to closures using core invariance for both `P(f)` and its adjoint.

For a field smeared in `I` deduce affiliation with `A_L(I)` by commutation of its
graph projection with the generating unitaries on `I′` and §3.4. For non-self-adjoint
fields include the adjoint graph or polar decomposition. Conclude
`F_L A_{V_L}(I) F_L* ⊆ A_L(I)` and strong locality of `V_L`. Formal locality of
Laurent series alone would not justify this step.

*Needs:* §§1.3, 3.3–3.4 and 6.1; strong locality (MathematicalQuantumTheoryDictionary 5.3);
VonNeumannAlgebras Layer 10.

**Checks.** Using `ε(β,γ)` in place of `ε(γ,β)` for `S_β^op` without rephasing
the states leaves the sign `(−1)^B(α,β)` in the pure winding calculation.

### 6.3 Equality on each arc

Prove Möbius covariance of the transported smeared-field algebra. Decompose the
finite-energy vectors into derivatives of quasi-primary vectors, integrate the three
infinitesimal transformation laws on the smooth domain, and track support and closure.
Show that `Ω` is cyclic for this algebra on each arc. Its cyclic subspace contains
every local smeared field applied to `Ω` by affiliation. A vector orthogonal to
these values annihilates the corresponding positive-frequency distributions on an
arc. Prove boundary uniqueness by analytic continuation, so it annihilates all
their Fourier coefficients, including the creating coefficient of every state.

The inclusion of §6.2 is invariant under the modular group of `A_L(I)` by §3.4.
Use the vacuum-preserving conditional expectation and cyclicity to prove

    F_L A_{V_L}(I) F_L* = A_L(I)     for every I.

Check the vacuum and the two projective diffeomorphism actions under this very
unitary by the equality of stress tensors. This identifies a specific realization
of the isomorphism in Gui, Theorem 3.48. The construction of `A_L` and the
two-interval calculation do not require the comparison.

*Needs:* §§3.4, 4.1 and 6.2; VonNeumannAlgebras §11.8; Mathlib holomorphic
identity theorem and Cauchy integrals.

### 6.4 Weight one, its bracket and its generated space

Let `Φ={α∈L | B(α,α)=2}` and `R_L=span_ℤ Φ`. Prove the orthogonal decomposition
and identify the zero product and the scalar first product in the ordinary VOA
indexing of AffineLieAlgebras A6.4,

    (V_L)_1 = E_ℂ ⊕ ⨁_{α∈Φ} ℂ e^α,       [a,b] = a_(0)b,       a_(1)b = κ(a,b) Ω.

Compute `[x,e^α]=B(x,α)e^α` for `x∈E_ℂ` and zero bracket on the Cartan space.
For two roots the bracket is `ε(β,α)e^(α+β)` when `B(α,β)=−1`,
`ε(−α,α)α` when `β=−α` and zero otherwise. Compute `κ` on every pair, including
the sign on opposite roots. Normalize paired root vectors, identify level one with
long roots of squared length two, and prove the mode commutator with its central
term. Identify the center with the perpendicular of the root span.

Prove the span of finite words of weight-one modes on `Ω` is precisely the
algebraic sum of oscillator spaces of charges in `R_L`. Charge conservation gives
one containment. The leading charge coefficient gives the next charge ground
vector for every root step, and the currents supply all oscillator words.
Deduce density exactly when `R_L=L`. Distinguish this from real spanning by roots.

Prove invariance of these products and the closed word space under *any* net
equivalence between lattice models. Use §3.4 to intertwine Möbius actions, and
recover a weight-one field smeared in `I` from its value on `Ω`, determined by
translation and the state. Affiliation fixes its values on `A_L(I)′Ω`. Prove the
smooth vectors there are dense in `D_∞` for its graph seminorms by first taking
operators in a smaller complementary arc and then smoothing by small rotations.
Use the graph estimates to compare the fields, then a partition of unity to
compare every mode. This step is needed when the equivalence carries no marked
oscillators or charge decomposition.

*Needs:* §§3.2, 3.4 and 6.1–6.3; AffineLieAlgebras §A6.4; Tau Ceti integral lattice roots.

**Checks.** The first product lands in the vacuum line. It cannot serve as the Lie
bracket. For a positive-rank rootless lattice the weight-one Lie algebra is abelian,
and its vacuum words miss every nonzero charge.

## Layer 7: examples and ordered inclusions

### 7.1 Rank zero and rank one

For `L=0` carry each construction through explicitly. The Hilbert space is `ℂ`,
all local algebras are scalar, the only sector is the vacuum and the index is one.
For `L=ℤe`, `B(e,e)=2m`, `m` a positive integer, compute the net for every `m`.
Exhibit a generator of winding one on any arc. Identify the sector of
`je/(2m)`, `0≤j<2m`, with addition modulo `2m`, lowest energy
`min(j,2m−j)²/(4m)` and phase `exp(2πi j²/(4m))`. Compute the two-interval
index `2m`, and the two independent ground vectors at `j=m`. For `m=1` identify
the three weight-one currents with the `𝔰𝔩₂` table at level one and prove generation.
For `m>1` prove that the sole weight-one direction generates only the neutral
oscillators and the first charged states occur in degree `m`.

*Needs:* §§0.1, 2.3, 3.1, 5.1, 5.4 and 6.4; Tau Ceti rank-one integral lattices.

### 7.2 The two realizations of E₈

Identify the positive `E₈` Cartan lattice with the union of the even-sum integer
vectors in `ℝ⁸` and their translate by `(½,…,½)`. Carry an integral basis and the
twist through the isometry. Show that the `112` roots with two nonzero entries
`±1` and the `128` half-coordinate roots with an even number of minus signs give
all `240` roots and generate the lattice. Compute the simple-root products of
§6.4, including the invariant form, and identify the weight-one algebra by an
explicit Chevalley basis of type `E₈`. Match the complexification of
`Matrix.ShellLieAlgebra.normalizedBasis` using the cochain and the transpose of §0.2.
Prove level one and density of the mode words.

Show the net is holomorphic, has central charge eight and has vacuum character
`E₄/η⁸` with the central charge shift. Check the unshifted first three
multiplicities `1,248,4124` directly. In degree two separate the `44` neutral
oscillators, `8·240` excitations of roots and `2160` norm-four charges. Exhibit
the unitary matching both lattice presentations on all intervals at once.

*Needs:* §§2.2–2.4, 3.1, 4.1, 5.4 and 6.4; ThetaSeries §§8.1 and 8.2;
Tau Ceti `typeE₈RootLattice`, `checkerboardPlusLattice 8` and
`Matrix.ShellLieAlgebra.normalizedBasis`; Mathlib root systems.

### 7.3 The rank-sixteen pair

For `E₈⊥E₈` and `D₁₆⁺` prove equality of every vacuum multiplicity from the common
theta series `E₄²`. Both nets are holomorphic and have `496` weight-one states.
Exhibit a unitary matching the vacua and rotations by grades. Prove there is no
vacuum-preserving equivalence of nets. The first model is generated by weight one.
In the second model the norm-two vectors span `D₁₆`, of index two in `D₁₆⁺`,
so its weight-one words miss the entire spinor coset. Apply the **intrinsic**
invariance in §6.4. Nonisometry of the input lattices alone would not give this
conclusion. Compute the two weight-one root systems as a separate check.

*Needs:* §§2.4, 4.4, 5.4 and 6.4; ThetaSeries §8.5; Tau Ceti
`IntegralLattice.e8PowLattice` and `IntegralLattice.checkerboardPlusLattice`.

### 7.4 Ordered half-lines

In an oriented real chart write `M_a=A_L((a,∞))`. For `r>0` prove `N=M_1 ⊊ M_0=M`,
with `Ω` cyclic and separating for both and for `N′∩M=A_L((0,1))`. Prove the
half-sided modular inclusion `Δ_M^(it) N Δ_M^(−it) ⊆ N` for `t≤0`. Construct
the unique positively oriented Möbius map taking `0,1,∞` to turns
`1/4,1/2,3/4`. Prove that the smaller arc is `(1/2,3/4)` and the larger one is
`(1/4,3/4)` in those coordinates.

Prove that a complex unitary matching the two ordered algebras and the vacuum
between two such models matches the entire nets in the given charts. Conjugate
the two modular groups. The product of dilations with reciprocal scales about
the two endpoints gives translations, and products and inverses yield all real
translations. Recover every right ray, then every bounded interval by duality
on the line and the remaining arcs by circle duality and strong additivity.
Conclude the converse by restriction.

*Needs:* §§3.1, 3.4 and 4.2; oriented triples (MathematicalQuantumTheoryDictionary 4.1);
VonNeumannAlgebras Layer 10.

**Checks.** A single unitary must carry both algebras in order. A unitary matching
rotations and a pair of abstract factor isomorphisms give no such witness.
The interval `(1/4,1/2)` belongs to the relative commutant calculation.

### 7.5 Two rank-24 gluings of three blocks

Compare two overlattices of `D₈ ⊥ D₈ ⊥ D₈`. Write a vector as three rows of eight
integers divided by two. Before division let all entries in row `i` have the same
parity `pᵢ`, and let `sᵢ` be their sum. Put `p=Σ pᵢ mod 2`.

| Lattice | Condition in every row | Roots | Grade one |
| --- | --- | ---: | ---: |
| `L₊` | `sᵢ ≡ 0 mod 4` | `3·240` | `744` |
| `L₋` | `sᵢ ≡ 2p mod 4` | `3·112` | `360` |

Prove closure under addition and identify the eight cosets in each case by their
parity words. Prove evenness and use the index eight to obtain unimodularity.
For `L₋`, a half-integral row contributes even squared length at least two.
If exactly one row is half-integral, both other rows have odd coordinate sum
and contribute at least one each. This leaves only the three ordinary `D₈`
root systems. For `L₊` each row is an independent `E₈`. Construct the isometries
to Tau Ceti's Niemeier lattices for the `e8Cubed` and `d8Cubed` rows, specifying
the component coordinates and the spinor convention in the glue code.
Recover the table by both shell counts.

*Needs:* §0.3; Rank24LatticeConstructions §§1.1–1.2, 1.5 and 3.1–3.3;
Tau Ceti `RootfulNiemeierType.lattice`,
`RootfulNiemeierType.representationNumber_lattice_two`, the component
isometries and the glue subgroups.

**Checks.** Both oscillator spaces contribute 24. Replacing `p` by `pᵢ` in
the second row of the table allows a root supported on a single half-integral
row and gives the wrong answer.

### 7.6 Forgetting the vacuum in the three-block example

Show that both nets in §7.5 have two-interval duality and central charge 24.
Identify the first with the tensor cube of the `E₈` net. Prove that no unitary
matching the two ordered half-lines can also match their vacua. Such a unitary
would intertwine the rotations reconstructed from the pointed inclusions,
contrary to the dimensions in the table.

For any given unpointed unitary match `W` from the first pair to the second,
prove that `W*Ω₋` is standard and half-sided on the first pair and lies outside
the orbit of `Ω₊` under its common normalizers. Keep construction of such a
simultaneous match as a separate spatial problem. The assertion about the
two vacua is conditional on that input.

*Needs:* §§3.4, 4.1, 4.4, 5.4 and 7.4–7.5.

### 7.7 A simultaneous unpointed equivalence

For the two concrete lattices in §7.5 construct a complex unitary between
their vacuum Hilbert spaces that conjugates the algebras of both adjacent
cells `(1/4,1/2)` and `(1/2,3/4)` in turn coordinates. Use strong additivity
to obtain one unitary on the ordered pair of §7.4. The target imposes no
condition on its value at the vacuum.

One construction to formalize uses the common charge group generated by the
two lattices. Identify the vacuum models with the two appropriate parity
subspaces by their charged coherent kernels. Work with an extension of the
charge multiplier there and verify its exchange signs. Construct the same
intertwiner for the two cells before restriction to the parity subspaces.
For limits of unitary approximants prove strong convergence of both the
operators and their adjoints on total sets. Prove equality of the compressed
von Neumann algebras in each cell, including the reverse inclusion.

*Needs:* §§0.2, 2.1–2.2, 3.1, 4.2, 7.4 and 7.5; VonNeumannAlgebras §§1.1 and 1.3.

**Checks.** Applying §7.6 to this separate construction would produce two
inequivalent vacua on the triple. The construction gives no such conclusion
for a single `E₈` block.

### 7.8 The Leech lattice and all rank-24 characters

For every positive definite even unimodular lattice of rank 24 prove

    Tr(s^(L₀−1)) = E₄(τ)³/Δ(τ) + r_L(2) − 720,      s=exp(2πiτ).

Deduce that all vacuum multiplicities from degree two onwards agree across
these lattices. Specialize to the Leech lattice. The first three unshifted
dimensions are `1, 24, 196884`. Its first space consists only of neutral
currents and its first charged ground vectors occur in grade two.

*Needs:* §§0.3 and 2.4; ThetaSeries §§8.3–8.4; Rank24LatticeConstructions §§6.2 and 6.4;
Mathlib the discriminant product formula.

**Checks.** The neutral part in grade two contributes `24 + 24·25/2 = 324`.
For the Leech lattice add the `196560` norm-four vectors. In the general
case the other contribution is `24 r_L(2) + r_L(4)`. In particular the two
characters of §7.5 differ by the constant `384` after the shift. Looking
only at high grades misses the obstruction in §7.6.

## Downstream consumers

These applications explain which data must survive the construction. They
impose no classification of arbitrary vacua on the preceding sections.

* **Comparison of ordered inclusions.** Export a single spatial map on the two
  specified algebras, and state separately what it does to the vacuum.
  In §7.7 a conjugacy on each cell with a different unitary does not
  supply the hypothesis of §7.6. The same distinction matters when adding
  tensor factors. A pointed match on a product need not preserve individual
  sites, so extracting a one-site map would require a separate argument.
* **Recognition of a second lattice presentation.** Keep the charge map and
  coherent kernel available before identifying the charge group with its image.
  For a model in rational coordinates, injectivity, full span and equality to
  the integral dual are substantive tests. Once the image is a positive
  definite even unimodular lattice of positive rank below 16, divisibility by
  eight and the rank-eight classification give `E₈`. The sign cochain and
  §2.2 then give a pointed comparison. The assumptions about the image require
  their own proof for a model specified only by its local operators. Use
  ThetaSeries §5.1 and the native rank-eight classification
  `IsPosDef.nonempty_isometry_typeE₈RootLattice_of_isEven`.
* **Tests for another pointing.** Retain local cyclic product vectors,
  two-interval commutants and localized intertwiners as separate conclusions.
  Transferring any of them to a strongly additive net on the same two rays
  requires an argument. Neither trivial sectors nor a finite first grade
  determine the first multiplicity. To compare two finite low-energy spaces
  by compression, injectivity must hold for the whole source space under
  one match in each direction. The matches in opposite directions may differ.
* **Current and trace tests.** Retain the invariant metric, the bracket,
  the products landing in grade two and the cyclic subspace of all current
  words. Pairwise inner products of grade-two products give a Gram matrix
  whose rank bounds the ambient multiplicity from below. For a reference
  character `Z(s)`, an orthogonal extra copy of the graded space starting
  in degree `h>0` forces a lower bound `(1+s^h)Z(s)` whenever both traces
  converge. Nine commuting orthonormal Heisenberg currents already force
  the nine-color oscillator series as a lower bound by their vacuum words.
  Its ratio to the rank-eight lattice trace diverges as `s ↗ 1` by §2.5.
  Applying either test to a rival needs an independent upper bound.
* **Products and limits.** Keep joint ground spaces and finite energy
  projections explicit. A site exchange fixing the joint ground space
  pointwise can control many spectator vectors at once. A return estimate
  on a specified subspace needs one correction for the whole finite list.
  A subspace orthogonal to grade one can miss every first-mode test.
  Likewise, decay of overlaps for matches of longer lists of rays, or a
  weakly vanishing sequence of corrections, does not rule out an exact
  match of the original pair. Orbit closedness and density have to concern
  the same inclusion and the same class of vectors.

## Scope and ownership

This roadmap owns the analytic torus loops and their local implementation, the
lattice-model proofs of the net axioms and structural properties, the explicit
sectors and index, and comparison on the Hilbert completions. Use the same
vocabulary for the vacuum, coset and restricted current representations. Distinguish
the subalgebra on the charged space from its restriction to the neutral sector.

The [mathematical quantum theory dictionary proposal](https://github.com/TauCetiProject/TauCetiRoadmap/pull/8629)
supplies the general interfaces of Layers 4 and 5 of that roadmap. Statements marked
there as recorded do not discharge hypotheses here. In particular this roadmap proves
the required modular, split, integration, sector and strong locality statements.
The field-to-net, local net and charged reconstruction comparisons in
[RelativisticQuantumFieldTheory](../RelativisticQuantumFieldTheory/README.md)
§§4.2, 4.4 and 4.6 are analogues for spacetime regions. Their Poincaré action,
localization regions and exchange symmetry cannot be substituted for the circle data.

The algebraic lattice VOA, reconstruction of formal fields, general module categories
and genus-one theory retain their own roadmap. Here `L` can have arbitrary positive
definite even Gram matrix, including odd rank. The character calculation requires
neither rationality of a VOA nor scalar modularity of its theta series. The current
calculation identifies the affine modes. Exponentiation for general compact simple
loop groups, orbifolds, classification of extensions and classification of all
pointings of a given unpointed inclusion are outside this specification.

## Exact supplier contracts

### From Mathlib

Use `Circle` and `AddCircle` with the explicit period conversion, `fourierCoeff` and
the Fourier basis, compact Haar and interval integrals, smooth bump functions, covering
maps, quotient groups, `Submodule`, `ZLattice`, finite bases and scalar extension.
Use `lp` at exponent two, `HilbertBasis`, complex continuous linear maps, adjoints,
`LinearIsometryEquiv`, `VonNeumannAlgebra` and `LinearPMap` for partially defined
operators. The weighted Fourier completion, lift topology, graph estimates,
distributional boundary uniqueness and integration of the projective action are
targets here.

For the real lattice comparisons use the shape of
[Mathlib #46560](https://github.com/leanprover-community/mathlib4/pull/46560)
for integrality on submodules and
[Mathlib #46557](https://github.com/leanprover-community/mathlib4/pull/46557)
for the Euclidean `E₈` realization. Prove compatibility with the rational integral
carrier and use the library statements wherever available.

### From Tau Ceti

Use `TauCeti.IntegralLattice` with `integralForm`, `IsEven`, `quadraticForm`,
`IsPosDef`, `IsPosDef.finite_setOf_norm_le`, `dualCarrier`,
`DiscriminantGroup` and `discriminantQuadraticMap`. Use the lattice isometry
and real model comparisons, the native roots and the rank-sixteen pair. Compare
`Matrix.orderedSignForm` and `Matrix.ShellLieAlgebra.normalizedBasis` with the
normalizations of §§0.2 and 7.2.
Use `TauCeti.HeisenbergFockSpace` and its `modeOperator` and `weightPiece`
for the uncharged algebraic oscillators. Its zero mode is zero. The term
`B(x,γ)` on a charged summand is essential in §3.2. The polynomial symmetric
algebra and the completed Hilbert direct sum are compared in §6.1.

Where available, use the `HeisenbergFockSpace` API in `Fock.Character` and
`Fock.Charged`. Identify `coloredFockBasis` and `dimensionSeries` with §0.3
and the oscillator series of §2.4. On the algebraic dense subspace, put the
oscillator tensor factor first for `carrierShift` and `chargedMode`. The bare
shift needs the phase of §0.2. The commutator with the zero mode must have
coefficient `+B(x,α)` for a shift by `α`. Use the sector embeddings and
projections before completing. The Lean examples use the grading API at the pinned revision.
The [character](https://github.com/borab96/TauCeti/blob/research/TauCeti/Algebra/Lie/Heisenberg/Fock/Character.lean)
and [charged modules](https://github.com/borab96/TauCeti/tree/research/TauCeti/Algebra/Lie/Heisenberg/Fock/Charged)
supply the more detailed algebraic comparisons.

Use `VonNeumannAlgebra.adjoin` for generation and `VonNeumannAlgebra.spatialTensor`
for tensor products, with their order, commutant and normality API. Neither the
algebraic Heisenberg model nor the full unsymmetrized Fock space alone supplies
the bounded symmetric Fock implementation.

### From IntegralLattices

[IntegralLattices](../IntegralLattices/README.md) 0A–0B, 1A and 2A fix the
native carrier, rationalization and bounded shell comparisons. Use its discriminant
form convention `Q mod ℤ`, orthogonal sums and the native rank-sixteen examples
of 6D. The specific analytic comparisons to the torus are §0.1.

### From Rank24LatticeConstructions

[Rank24LatticeConstructions](../Rank24LatticeConstructions/README.md)
§§1.1–1.2, 1.5 and 3.1–3.3 supply the components, glue symbols, decoding and
named rootful lattices, including the absence of new roots after gluing.
Use `TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier` for the table rows.
For the rootless test use §§6.2 and 6.4 and the native `TauCeti.leechLattice`.

### From ThetaSeries

[ThetaSeries](../ThetaSeries/README.md) §§3.1–3.3 give lattice and coset theta
sums with convergence and coefficient identifications. §§8.1–8.5 give
the rank-eight, rank-sixteen and rank-24 evaluations on the real models. Use the actual coefficient
of squared norm `2n` at exponent `n`. Oscillator multiplicities and the trace on
the Hilbert completion are §§0.3 and 2.3–2.4. Use the translated inversion
formula of ThetaSeries §4.3 in §2.5 and the rank theorem of ThetaSeries
§5.1 for the recognition test.

### From OperatorAlgebraDynamics

[OperatorAlgebraDynamics](../OperatorAlgebraDynamics/README.md) D8 supplies
symmetric Fock space, its vacuum, exponential vectors and the regular Weyl
representation with vacuum expectation `exp(−‖f‖²/4)`. The change of variable
in §2.1 is part of the comparison.

### From QuantumFoundations

[QuantumFoundations](../QuantumFoundations/README.md) §§6.3–6.4 supply
second quantization and its domains, creation, annihilation, the Segal field,
irreducibility and norm-to-strong continuity of the Weyl operators. The frequency
grading, charged direct sum and winding action are constructed here.

### From VonNeumannAlgebras

[VonNeumannAlgebras](../VonNeumannAlgebras/README.md) §§1.1 and 1.3 supply
operator topologies and the bicommutant theorem. Layers 2–5 give tensors, type I
factors, normal representations and projection comparison. Layer 10 provides
affiliation and Tomita–Takesaki theory. §§11.3, 11.4, 11.8 and 11.9 give standard
form, operator-valued weights, the invariant-subalgebra conditional expectation
and Connes invariants. The geometric identification of the modular group,
current commutants and product-vector construction belong here.

### From OperatorTheory/UnboundedOperators

[UnboundedOperators](../OperatorTheory/UnboundedOperators/README.md) §§1.1, 5.1
and 5.3 give spectral domains, cores and analytic-vector criteria. Prove the
graph bounds and integrated flow laws used for these particular fields here.

### From OperatorTheory/OperatorIdeals

[OperatorIdeals](../OperatorTheory/OperatorIdeals/README.md) §§B2 and B5
supply the trace class and Schatten endpoint. Use the Hilbert space trace on
these operators. Prove the diagonal summation and nuclear maps in §§2.4 and 4.3.

### From Subfactors

[Subfactors](../Subfactors/README.md) §2.5 supplies the inverse-weight approach
to index. Use the all-factor formulation of the dictionary for local inclusions.
Prove the basis calculation in §5.4 on the actual factors, without a normalized
trace assumption on the interval algebras.

### From MathematicalQuantumTheoryDictionary

The section numbers refer to the [dictionary specification](https://github.com/CBirkbeck/TauCetiRoadmap/blob/506f2c75b930ba5e74165080f3f66f7aba0e46ad/TauCetiRoadmap/MathematicalQuantumTheoryDictionary/README.md).
Use those interfaces directly. For a weaker circle-system presentation check
uniqueness of the Möbius invariant unit vector up to phase and global
cyclicity before applying the net interface.

Use §§4.1–4.4 for arcs, groups, covariance, positive energy, equivalence,
tensor products and locally normal representations. §§4.5–4.10 specify minimal
index, localization and statistical dimension, split, strong additivity, the
two-interval index and complete rationality. §§5.1–5.3 fix the invariant inner
product and PCT conventions, energy indexing and closure of smeared fields,
affiliation and strong locality. The definitions
are the interfaces for the model-specific calculations here.

### From AffineLieAlgebras

[AffineLieAlgebras](../AffineLieAlgebras/README.md) A7.1 gives the algebraic
Heisenberg and Fock comparison and A6.4 the Lie bracket on weight one. The
analytic current representation and the central term at the stated normalization
are verified here.

### From VertexOperatorAlgebrasAndTensorCategories

[VertexOperatorAlgebrasAndTensorCategories](../VertexOperatorAlgebrasAndTensorCategories/README.md)
0.3c supplies the conformal lattice VOA on the twisted charge algebra tensored
with the polynomial Fock space, its charge fields and cochain transport. Use
0.3d for the homogeneous pieces and formal character. §§6.1–6.3 compare these
data with operators and local algebras on the Hilbert completion.

## References

The bounded construction and the vertex-operator comparison have separate
histories. Dong–Xu build nets from torus loops. Bischoff relates the current
and lattice pictures. The lattice comparison posed by Carpi, Kawahigashi,
Longo and Weiner was resolved by Gui. The additional target in Layer 6 is to
track an explicit comparison on the same charge vectors, field domains and
arc algebras used throughout this roadmap.

* John H. Conway and Neil J. A. Sloane, *Sphere Packings, Lattices and Groups*,
  3rd ed., Chapter 4 §§3 and 6–8 and Chapter 16 §1, Table 16.1, for root systems,
  discriminant labels and the two glue codes of §7.5. The table fixes an abstract
  glue subgroup. The comparison with the doubled coordinates requires an isometry.
* Chongying Dong and Feng Xu, [Conformal Nets Associated with Lattices and Their
  Orbifolds](https://arxiv.org/pdf/math/0411499v2), §3. Definition 3.1 and Proposition
  3.4 give the extension and locality. Lemma 3.5 and Propositions 3.9–3.11 treat
  representations and covariance. Definitions 3.12–3.13 and Proposition 3.15 give
  localized charges and the positive-energy classification. Theorem 3.18 and
  Corollary 3.19 give complete rationality and the index. Layer 5 asks for a direct
  interval calculation of that index.
* Marcel Bischoff, [Models in Boundary Quantum Field Theory Associated with Lattices
  and Loop Group Models](https://arxiv.org/pdf/1108.4889v2), §3.3, Propositions
  3.4–3.5 for second quantization and duality, Lemma 3.8 and Propositions 3.9–3.10
  for torus loops, Lemma 3.12 and Propositions 3.13–3.14 for the charged space and
  local extension. Proposition 3.19 gives the level-one loop group comparison for
  simply connected compact simple simply laced groups.
* Sebastiano Carpi, Yasuyuki Kawahigashi, Roberto Longo and Mihály Weiner,
  [From Vertex Operator Algebras to Conformal Nets and Back](https://arxiv.org/pdf/1503.01260v4),
  Theorem 3.4 for integration, §3.3 (29)–(34) for modular action and duality,
  Example 5.9 for unitarity, §6 (100), (105)–(114), Definition 6.7 and Theorem
  6.8 for energy bounds and nets, and Conjecture 8.17 for the lattice question.
* Detlev Buchholz, Claudio D’Antoni and Roberto Longo, [Nuclearity and Thermal
  States in Conformal Field Theory](https://arxiv.org/pdf/math-ph/0603083v2),
  (3.1), Propositions 5.1–5.2 and Corollary 6.4. The fixed-temperature criterion
  gives split at a corresponding separation. §2.4 supplies every positive
  inverse temperature.
* Yasuyuki Kawahigashi, Roberto Longo and Michael Müger,
  [Multi-interval Subfactors and Modularity of Representations in Conformal Field Theory](https://arxiv.org/pdf/math/9903104),
  Theorem 33, identifies the two-interval index with the sum of squared sector
  dimensions under complete rationality and modular PCT. In §5.4 the finite
  expansion must first establish finiteness and exhaust the sectors, so the
  sum formula serves as a check.
* Bin Gui, [Categorical Extensions of Conformal Nets](https://arxiv.org/pdf/1812.04470v8),
  §5.3, Theorems 5.7–5.8 for even lattice strong locality and integrability.
  Gui, [Unbounded Field Operators in Categorical Extensions of Conformal
  Nets](https://arxiv.org/pdf/2001.03095v5), Theorems 3.46 and 3.48, in
  particular p. 58 for the isomorphism of the two lattice nets by comparison
  of extensions of a full-rank orthogonal sublattice. Strong locality alone
  does not identify the two constructions.
* Daniele Guido, Roberto Longo and Hans-Werner Wiesbrock, [Extensions of
  Conformal Nets and Superselection Structures](https://arxiv.org/pdf/hep-th/9703129v2),
  Lemma 1.3 and Corollary 1.7 for strong additivity, line duality and the
  correspondence with standard half-sided modular inclusions. The vacuum is
  part of the inclusion data in that correspondence.
