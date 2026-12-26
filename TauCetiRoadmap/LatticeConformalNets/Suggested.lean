module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Grading
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
public import TauCeti.LinearAlgebra.IntegralLattice.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots

/-!
# Lattice conformal nets

The roadmap is `README.md`. These suggested signatures illustrate a few interfaces and
do not exhaust the specification. The proofs check conventions against the pinned APIs.
They concern the lattice signs, the energy grading and the passage from bounded
generators to local algebras. The construction of the loop operators and the
covariant net requires the additional analytic results specified in the roadmap.
-/

@[expose] public section

noncomputable section

namespace TauCetiRoadmap.LatticeConformalNets

open TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- An integral polarization of the pairing. Its diagonal is the charge energy. -/
theorem exists_polarization (L : IntegralLattice V) (hL : L.IsEven) :
    ∃ C : LinearMap.BilinForm ℤ L, ∀ x y : L,
      C x y + C y x = L.integralForm x y := by
  let b := Module.finBasis ℤ L
  let c := fun i j => if i = j then L.quadraticForm hL (b i)
    else if j < i then L.integralForm (b i) (b j) else 0
  let C : LinearMap.BilinForm ℤ L := b.constr ℤ fun i => b.constr ℤ (c i)
  have hC : C + C.flip = L.integralForm := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change C (b i) (b j) + C (b j) (b i) = _
    simp only [C, Module.Basis.constr_basis]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [c, hij, hij.ne, hij.ne', hij.not_gt, L.isSymm_integralForm.eq (b j) (b i)]
    · have he := (L.even_integralNorm_iff _).mpr ((L.isEven_iff_forall_norm).mp hL (b i))
      rw [L.integralNorm_apply] at he
      simp only [c, ite_true, L.quadraticForm_apply, L.integralNorm_apply]
      obtain ⟨n, hn⟩ := he
      omega
    · simp [c, hji, hji.ne, hji.ne', hji.not_gt]
  exact ⟨C, fun x y => congrArg (fun B : LinearMap.BilinForm ℤ L => B x y) hC⟩

/-- The winding multiplier associated to an integral bilinear form. -/
def sign (L : IntegralLattice V) (C : LinearMap.BilinForm ℤ L) (x y : L) : ℂ :=
  (-1 : ℂ) ^ C x y

variable {L : IntegralLattice V}

/-- Associativity of the twisted charge shifts. -/
theorem sign_cocycle (C : LinearMap.BilinForm ℤ L) (x y z : L) :
    sign L C x y * sign L C (x + y) z = sign L C y z * sign L C x (y + z) := by
  simp only [sign, map_add, LinearMap.add_apply, ← zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp)]
  congr 1
  omega

/-- Exchange of two shifts gives the parity of the full integral pairing. -/
theorem sign_exchange (C : LinearMap.BilinForm ℤ L)
    (hC : ∀ x y, C x y + C y x = L.integralForm x y) (x y : L) :
    sign L C x y * sign L C y x = (-1 : ℂ) ^ L.integralForm x y := by
  rw [← hC, zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp)]
  rfl

/-- The half-norm cochain exchanges the cocycle used for left and right shifts. -/
theorem sign_transpose (hL : L.IsEven) (C : LinearMap.BilinForm ℤ L)
    (hC : ∀ x y, C x y + C y x = L.integralForm x y) (x y : L) :
    sign L C x y * (-1 : ℂ) ^ L.quadraticForm hL (x + y) =
      (-1 : ℂ) ^ L.quadraticForm hL x * (-1 : ℂ) ^ L.quadraticForm hL y * sign L C y x := by
  have h := L.polar_quadraticForm hL x y
  unfold QuadraticMap.polar at h
  have he := hC x y
  simp only [sign, ← zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp)]
  have hsum : C x y + L.quadraticForm hL (x + y) =
      L.quadraticForm hL x + L.quadraticForm hL y + C y x + (C x y + C x y) := by omega
  rw [hsum, zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp),
    (show Even (C x y + C x y) from ⟨_, rfl⟩).neg_one_zpow, mul_one]

/-- The diagonal sign is fixed by the charge energy, even for nonprimitive charges. -/
theorem sign_self (hL : L.IsEven) (C : LinearMap.BilinForm ℤ L)
    (hC : ∀ x y, C x y + C y x = L.integralForm x y) (x : L) :
    sign L C x x = (-1 : ℂ) ^ L.quadraticForm hL x := by
  rw [sign, L.quadraticForm_apply, L.integralNorm_apply, ← hC]
  congr 1
  omega

section Energy

variable (ι : Type*)

/-- Mode number `p.1 + 1` agrees with the grading on `HeisenbergFockSpace`. -/
abbrev Occupations (w : ℕ) :=
  ↥{d : (Σ _ : ℕ, ι) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = w}

/-- Basis labels of the vacuum sector at total energy `n`, with zero-point energy zero. -/
abbrev Grade (hL : L.IsEven) (n : ℕ) :=
  {p : L × ((Σ _ : ℕ, ι) →₀ ℕ) //
    L.quadraticForm hL p.1 + (Finsupp.weight (fun j => j.1 + 1) p.2 : ℕ) = (n : ℤ)}

/-- An energy shell in integral and rational coordinates. -/
theorem charge_eq_iff (hL : L.IsEven) (x : L) (j : ℕ) :
    L.quadraticForm hL x = j ↔ x ∈ L.vectorsOfNorm ((2 * j : ℕ) : ℚ) := by
  rw [L.mem_vectorsOfNorm_natCast, L.quadraticForm_apply]
  obtain ⟨m, hm⟩ := hL.exists_norm_eq_two_mul x
  rw [← L.integralNorm_cast] at hm
  have h : L.integralNorm x = 2 * m := by exact_mod_cast hm
  omega

/-- Basis labels in the decomposition by charge shells. -/
abbrev Shells (L : IntegralLattice V) (n : ℕ) :=
  Σ j : Fin (n + 1), ↥(L.vectorsOfNorm ((2 * j.val : ℕ) : ℚ)) × Occupations ι (n - j.val)

theorem shells_ext {n : ℕ} {p q : Shells ι L n} (hj : p.1 = q.1)
    (hx : p.2.1.val = q.2.1.val) (hd : p.2.2.val = q.2.2.val) : p = q := by
  rcases p with ⟨i, x, d⟩
  rcases q with ⟨j, y, e⟩
  change i = j at hj
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext hx) (Subtype.ext hd))

/-- Splitting by charge energy gives a genuine indexed basis decomposition. -/
def gradeEquiv (hL : L.IsEven) (hp : L.IsPosDef) (n : ℕ) :
    Grade ι hL n ≃ Shells ι L n where
  toFun := fun ⟨⟨x, d⟩, h⟩ => by
    let w := Finsupp.weight (fun p : Σ _ : ℕ, ι => p.1 + 1) d
    change L.quadraticForm hL x + w = (n : ℤ) at h
    have hx : 0 ≤ L.quadraticForm hL x := by
      rw [L.quadraticForm_apply]
      exact Int.ediv_nonneg (hp.isPosSemidef.integralNorm_nonneg x) (by decide)
    refine ⟨⟨n - w, by omega⟩, ⟨x, (charge_eq_iff hL x _).mp ?_⟩, ⟨d, ?_⟩⟩
    · change L.quadraticForm hL x = ((n - w : ℕ) : ℤ)
      omega
    · change w = n - (n - w)
      omega
  invFun := fun ⟨j, ⟨x, hx⟩, ⟨d, hd⟩⟩ => by
    refine ⟨(x, d), ?_⟩
    change Finsupp.weight (fun p => p.1 + 1) d = n - j.val at hd
    dsimp only
    rw [hd, (charge_eq_iff hL x _).mpr hx]
    omega
  left_inv := by
    rintro ⟨⟨x, d⟩, h⟩
    rfl
  right_inv := by
    rintro ⟨j, ⟨x, hx⟩, ⟨d, hd⟩⟩
    change Finsupp.weight (fun p => p.1 + 1) d = n - j.val at hd
    refine shells_ext ι (Fin.ext ?_) rfl rfl
    change n - Finsupp.weight (fun p => p.1 + 1) d = j.val
    omega

theorem finite_occupations [Finite ι] (w : ℕ) : Finite (Occupations ι w) := by
  refine (Finsupp.finite_of_nat_weight_eq_of_finite_le
    (fun p : Σ _ : ℕ, ι => p.1 + 1) (fun p => Nat.succ_ne_zero p.1) w ?_).to_subtype
  exact (Set.finite_range fun p : Fin w × ι => (⟨p.1.val, p.2⟩ : Σ _ : ℕ, ι)).subset
    fun p hp => ⟨(⟨p.1, Nat.lt_of_succ_le hp⟩, p.2), by cases p; rfl⟩

theorem finite_grade [Finite ι] (hL : L.IsEven) (hp : L.IsPosDef) (n : ℕ) :
    Finite (Grade ι hL n) := by
  have (j : ℚ) : Finite ↥(L.vectorsOfNorm j) := (hp.finite_vectorsOfNorm j).to_subtype
  have (w : ℕ) : Finite (Occupations ι w) := finite_occupations ι w
  exact Finite.of_equiv _ (gradeEquiv ι hL hp n).symm

theorem occupation_eq_zero {d : (Σ _ : ℕ, ι) →₀ ℕ}
    (hd : Finsupp.weight (fun p => p.1 + 1) d = 0) : d = 0 := by
  have : Finsupp.NonTorsionWeight ℕ (fun p : Σ _ : ℕ, ι => p.1 + 1) :=
    Finsupp.nonTorsionWeight_of ℕ _ fun p => Nat.succ_ne_zero p.1
  exact (Finsupp.weight_eq_zero_iff_eq_zero _).mp hd

theorem card_occupations_zero : Nat.card (Occupations ι 0) = 1 := by
  let : Unique (Occupations ι 0) :=
    { default := ⟨0, map_zero _⟩
      uniq := fun d => Subtype.ext (occupation_eq_zero ι d.2) }
  exact Nat.card_unique

/-- A single quantum in the lowest frequency is the only occupation of weight one. -/
def occupationOneEquiv : ι ≃ Occupations ι 1 := by
  let f : ι → Occupations ι 1 :=
    fun i => ⟨Finsupp.single ⟨0, i⟩ 1, by simp [Finsupp.weight_single]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have he : (⟨0, i⟩ : Σ _ : ℕ, ι) = ⟨0, j⟩ :=
      Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) (congrArg Subtype.val hij)
    exact congrArg (fun p : Σ _ : ℕ, ι => p.2) he
  · rintro ⟨d, hd⟩
    change Finsupp.weight (fun p => p.1 + 1) d = 1 at hd
    have hne : d ≠ 0 := by
      rintro rfl
      simp at hd
    obtain ⟨⟨n, i⟩, hi⟩ := Finsupp.ne_iff.mp hne
    have hle : Finsupp.single ⟨n, i⟩ 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    obtain ⟨e, he⟩ := exists_add_of_le hle
    rw [he, map_add, Finsupp.weight_single, one_smul] at hd
    dsimp only at hd
    have hn : n = 0 := by omega
    have hz : e = 0 := occupation_eq_zero ι (by omega)
    rw [hn, hz, add_zero] at he
    exact ⟨i, Subtype.ext he.symm⟩

variable {ι} {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Vacuum multiplicity as a convolution with the algebraic oscillator dimensions.
The frame in the lattice application has `Module.finrank ℤ L` elements. -/
theorem card_grade [Finite ι] (b : Module.Basis ι ℂ E)
    (hL : L.IsEven) (hp : L.IsPosDef) (n : ℕ) :
    Nat.card (Grade ι hL n) = ∑ j : Fin (n + 1),
      L.representationNumber ((2 * j.val : ℕ) : ℚ) *
        Module.finrank ℂ (HeisenbergFockSpace.weightPiece b (n - j.val)) := by
  have (j : ℚ) : Finite ↥(L.vectorsOfNorm j) := (hp.finite_vectorsOfNorm j).to_subtype
  have (w : ℕ) : Finite (Occupations ι w) := finite_occupations ι w
  rw [Nat.card_congr (gradeEquiv ι hL hp n), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.card_prod, HeisenbergFockSpace.finrank_weightPiece, Nat.card_coe_set_eq,
    L.representationNumber_def]

/-- One oscillator per direction and one ground state per root. -/
theorem card_grade_one (ι : Type*) [Finite ι] (hL : L.IsEven) (hp : L.IsPosDef) :
    Nat.card (Grade ι hL 1) = Nat.card ι + L.representationNumber 2 := by
  rw [card_grade (Pi.basisFun ℂ ι) hL hp, Fin.sum_univ_two]
  simp only [HeisenbergFockSpace.finrank_weightPiece]
  change L.representationNumber (↑(2 * 0 : ℕ)) * Nat.card (Occupations ι 1) +
    L.representationNumber (↑(2 * 1 : ℕ)) * Nat.card (Occupations ι 0) = _
  rw [card_occupations_zero, ← Nat.card_congr (occupationOneEquiv ι)]
  have h : L.norm.Anisotropic := by
    rw [L.norm_def]
    exact hp.anisotropic
  simp [IntegralLattice.representationNumber_zero_of_anisotropic h]

/-- Uniform first-grade count for all simply laced finite root lattices. -/
theorem card_grade_one_rootLattice (t : DynkinType) (ht : t.IsSimplyLaced) (hv : t.Valid) :
    Nat.card (Grade (Fin t.rank) (t.isEven_rootLattice ht) 1) = t.rank + t.numRoots := by
  rw [card_grade_one _ _ (t.isPosDef_rootLattice ht),
    t.representationNumber_rootLattice_two ht hv, Nat.card_fin]

open DynkinType in
theorem card_grade_one_A (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Grade (Fin n) ((A n).isEven_rootLattice (isSimplyLaced_A n)) 1) =
      n + n * (n + 1) :=
  card_grade_one_rootLattice (A n) (isSimplyLaced_A n) (valid_A.mpr hn)

open DynkinType in
theorem card_grade_one_E8 :
    Nat.card (Grade (Fin 8) (E8.isEven_rootLattice isSimplyLaced_E8) 1) = 248 :=
  card_grade_one_rootLattice E8 isSimplyLaced_E8 valid_E8

/-- The same count for each of the 23 rootful Niemeier lattices. -/
theorem card_grade_one_niemeier (t : RootfulNiemeierType) :
    Nat.card (Grade (Fin 24) t.isEven_lattice 1) = 24 + t.rootCount := by
  rw [card_grade_one _ _ t.isPosDef_lattice, t.representationNumber_lattice_two, Nat.card_fin]

open RootfulNiemeierType in
theorem card_grade_one_three_blocks :
    Nat.card (Grade (Fin 24) e8Cubed.isEven_lattice 1) = 744 ∧
    Nat.card (Grade (Fin 24) d8Cubed.isEven_lattice 1) = 360 :=
  ⟨card_grade_one_niemeier e8Cubed, card_grade_one_niemeier d8Cubed⟩

end Energy

section Local

open VonNeumannAlgebra

variable {X Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (support : Γ → Set X) (U : Γ → unitary (H →L[ℂ] H))

/-- Local generators use the support on the base space, independently of any choice of lift. -/
def localAlgebra (I : Set X) : VonNeumannAlgebra H :=
  adjoin ((fun g => (U g : H →L[ℂ] H)) '' {g | support g ⊆ I})

theorem localAlgebra_mono : Monotone (localAlgebra support U) := by
  intro I J h
  exact adjoin_mono (Set.image_mono fun _ hg => Set.Subset.trans hg h)

/-- For unitary generators commutation on disjoint supports already controls adjoints. -/
theorem localAlgebra_locality
    (hU : ∀ g h, Disjoint (support g) (support h) → Commute (U g) (U h))
    {I J : Set X} (hIJ : Disjoint I J) :
    localAlgebra support U I ≤ (localAlgebra support U J).commutant := by
  unfold localAlgebra
  rw [adjoin_le_iff, coe_commutant_adjoin]
  rintro _ ⟨g, hg, rfl⟩
  rw [Set.mem_centralizer_iff]
  intro y hy
  rcases hy with ⟨h, hh, rfl⟩ | hy
  · exact congrArg Subtype.val (hU g h (hIJ.mono hg hh)).symm.eq
  · obtain ⟨h, hh, he⟩ := Set.mem_star.mp hy
    rw [← star_star y, ← he]
    exact congrArg Subtype.val (hU g h (hIJ.mono hg hh)).symm.inv_left.eq

end Local

end TauCetiRoadmap.LatticeConformalNets
