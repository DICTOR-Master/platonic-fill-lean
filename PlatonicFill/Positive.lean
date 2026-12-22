/-
Platonic solids filling space, part 3: the positive half of Corollary 1 of DICTO's paper "Every Mix of the
Platonic Solids Fills Space".

* `cube_tiling`: **the cube fills space alone**: the unit cubes `[n₁, n₁+1] × [n₂, n₂+1] × [n₃, n₃+1]`
  (`n ∈ ℤ³`), each the copy `(n + ½) + ½ · cuSet`, form a `ConvexTiling`.
* `octet_tiling`: **the regular tetrahedron and the regular octahedron together fill space** (the octet
  honeycomb). With `f₁ = x+y+z`, `f₂ = x+y−z`, `f₃ = x−y+z`, `f₄ = −x+y+z` (so `f₁ = f₂+f₃+f₄`), the tile
  `(a, b, c, k)` (`a, b, c ∈ ℤ`, `k ∈ {0, 1, 2}`, `s = a+b+c`) is
  `a ≤ f₂ ≤ a+1, b ≤ f₃ ≤ b+1, c ≤ f₄ ≤ c+1, s+k ≤ f₁ ≤ s+k+1`:
  the rhombohedron `a ≤ f₂ ≤ a+1, b ≤ f₃ ≤ b+1, c ≤ f₄ ≤ c+1` (edges `(½,½,0), (½,0,½), (0,½,½)`, all at 60°)
  cut by the planes `f₁ = s+1`, `f₁ = s+2` into a regular tetrahedron (`k = 0`, the copy `t − ¼ · teSet`), a
  regular octahedron (`k = 1`, `t + ½ · ocSet`) and a regular tetrahedron (`k = 2`, `t + ¼ · teSet`), with
  `t = ((a+b)/2 + (k+1)/4, (a+c)/2 + (k+1)/4, (b+c)/2 + (k+1)/4)`.

Each tile is written as `sol N B` with the face normals of the cube (`cuN`) or of the octahedron (`ocN`, the eight
vectors `(±1, ±1, ±1)`, i.e. `±f₁, …, ±f₄`), which gives `IsPoly` at once; `mkTiling` turns interior points
(strict inequalities), covering (integer parts), uniqueness of the integer parts on the strict inequalities
(disjoint interiors) and a finiteness count near each point into a `ConvexTiling`.
No `sorry`.
-/
module

public import PlatonicFill.Fill

@[expose] public section

open Set Module Real Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace PlatonicFill

open Packets PacketsGen
open DehnCanon.Library (R3 sol IsPoly)

/-! ### Generic tools -/

lemma inner_vec (a b c : ℝ) (x : R3) : ⟪!₂[a, b, c], x⟫ = a * x 0 + b * x 1 + c * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma mem_sol {m : Type} {N : m → R3} {B : m → ℝ} {x : R3} : x ∈ sol N B ↔ ∀ j, ⟪N j, x⟫ ≤ B j := Iff.rfl

/-- A point inside a polytope satisfies every inequality with a nonzero normal strictly. -/
lemma lt_of_mem_interior_sol {m : Type} {N : m → R3} {B : m → ℝ} {x : R3}
    (hx : x ∈ interior (sol N B)) (k : m) (hN : N k ≠ 0) : ⟪N k, x⟫ < B k := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hw : 0 < ‖N k‖ := norm_pos_iff.2 hN
  have hy : x + (ε / 2 / ‖N k‖) • N k ∈ sol N B := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw.ne']
    linarith)
  have h : ⟪N k, x + (ε / 2 / ‖N k‖) • N k⟫ ≤ B k := mem_sol.1 hy k
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have : 0 < ε / 2 / ‖N k‖ * ‖N k‖ ^ 2 := by positivity
  linarith

/-- A point satisfying every inequality strictly is an interior point. -/
lemma interior_sol_nonempty {m : Type} [Finite m] {N : m → R3} {B : m → ℝ} (z : R3)
    (hz : ∀ k, ⟪N k, z⟫ < B k) : (interior (sol N B)).Nonempty :=
  ⟨z, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset ((isOpen_iInter_of_finite
    fun k => isOpen_lt (by fun_prop : Continuous fun x : R3 => ⟪N k, x⟫) continuous_const).mem_nhds
    (Set.mem_iInter.2 hz)) fun x hx k => (Set.mem_iInter.1 hx k).le)⟩

/-- **A tiling from inequalities.** Tiles `sol N (B i)` (fixed normals), bounded, with a point satisfying the
inequalities strictly, covering space, such that a point satisfying the inequalities of two tiles strictly
determines the tile, and such that near each point (all forms within 1) only finitely many tiles occur. -/
def mkTiling {ι m : Type} [Fintype m] (N : m → R3) (B : ι → m → ℝ) (hN : ∀ k, N k ≠ 0)
    (hbd : ∀ i, Bornology.IsBounded (sol N (B i)))
    (hint : ∀ i, ∃ z, ∀ k, ⟪N k, z⟫ < B i k)
    (hcov : ∀ x, ∃ i, x ∈ sol N (B i))
    (hdisj : ∀ i j x, (∀ k, ⟪N k, x⟫ < B i k) → (∀ k, ⟪N k, x⟫ < B j k) → i = j)
    (hfin : ∀ x, {i | ∃ y ∈ sol N (B i), ∀ k, |⟪N k, y⟫ - ⟪N k, x⟫| < 1}.Finite) :
    ConvexTiling ι R3 where
  P i := sol N (B i)
  poly i := ⟨hbd i, m, inferInstance, N, B i, rfl⟩
  nonempty_interior i := let ⟨z, hz⟩ := hint i; interior_sol_nonempty z hz
  cover := hcov
  disjoint i j hij := Set.disjoint_left.2 fun x hi hj => hij (hdisj i j x
    (fun k => lt_of_mem_interior_sol hi k (hN k)) (fun k => lt_of_mem_interior_sol hj k (hN k)))
  locallyFinite x := by
    refine ⟨⋂ k, {y | |⟪N k, y⟫ - ⟪N k, x⟫| < 1}, (isOpen_iInter_of_finite fun k =>
      isOpen_lt (by fun_prop) continuous_const).mem_nhds (Set.mem_iInter.2 fun k => by simp),
      (hfin x).subset ?_⟩
    rintro i ⟨y, hyP, hyU⟩
    exact ⟨y, hyP, fun k => by have := Set.mem_iInter.1 hyU k; exact this⟩

/-- The rigid motion `y ↦ t − y` (point reflection, then translation). -/
noncomputable def negT (t : R3) : R3 ≃ᵃⁱ[ℝ] R3 :=
  (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ R3 t)

lemma image_constVAdd (t : R3) {c : ℝ} (hc : c ≠ 0) (S : Set R3) :
    (AffineIsometryEquiv.constVAdd ℝ R3 t) '' (c • S) = {x | c⁻¹ • (x - t) ∈ S} := by
  ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_sub, neg_add_eq_sub]

lemma image_negT (t : R3) {c : ℝ} (hc : c ≠ 0) (S : Set R3) :
    negT t '' (c • S) = {x | c⁻¹ • (t - x) ∈ S} := by
  ext x
  simp only [negT, Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨t - x, h, by simp⟩

lemma bounded_of_eq {Q S : Set R3} (g : R3 ≃ᵃⁱ[ℝ] R3) (c : ℝ) (h : Q = g '' (c • S))
    (hS : Bornology.IsBounded S) : Bornology.IsBounded Q :=
  h ▸ g.isometry.lipschitzWith.isBounded_image (hS.smul₀ c)

lemma int_eq_of {a a' : ℤ} {u : ℝ} (h1 : (a : ℝ) < u) (h2 : u < a + 1) (h3 : (a' : ℝ) < u)
    (h4 : u < a' + 1) : a = a' := by
  have h5 : a < a' + 1 := by exact_mod_cast (by linarith : (a : ℝ) < a' + 1)
  have h6 : a' < a + 1 := by exact_mod_cast (by linarith : (a' : ℝ) < a + 1)
  omega

lemma nat_eq_of {a a' : ℕ} {u : ℝ} (h1 : (a : ℝ) < u) (h2 : u < a + 1) (h3 : (a' : ℝ) < u)
    (h4 : u < a' + 1) : a = a' := by
  have h5 : a < a' + 1 := by exact_mod_cast (by linarith : (a : ℝ) < a' + 1)
  have h6 : a' < a + 1 := by exact_mod_cast (by linarith : (a' : ℝ) < a + 1)
  omega

lemma int_near {a : ℤ} {u v : ℝ} (h1 : (a : ℝ) ≤ u) (h2 : u ≤ a + 1) (h3 : u - v < 1) (h4 : -1 < u - v) :
    a ∈ Set.Icc (⌊v⌋ - 2) (⌊v⌋ + 2) := by
  have f1 := Int.floor_le v
  have f2 := Int.lt_floor_add_one v
  constructor
  · have : ((⌊v⌋ - 2 : ℤ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  · have : (a : ℝ) ≤ ((⌊v⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-! ### The cube fills space -/

/-- Offsets of the unit cube `[n₁, n₁+1] × [n₂, n₂+1] × [n₃, n₃+1]`, for the normals `cuN` (±eᵢ). -/
noncomputable def cubeB (n : ℤ × ℤ × ℤ) : Fin 6 → ℝ :=
  ![n.1 + 1, -n.1, n.2.1 + 1, -n.2.1, n.2.2 + 1, -n.2.2]

/-- Centre of the unit cube `n`. -/
noncomputable def cubeT (n : ℤ × ℤ × ℤ) : R3 := !₂[n.1 + 1/2, n.2.1 + 1/2, n.2.2 + 1/2]

/-- The unit cube `n` is the copy `(n + ½) + ½ · cuSet`. -/
lemma cube_eq (n : ℤ × ℤ × ℤ) :
    sol cuN (cubeB n) = AffineIsometryEquiv.constVAdd ℝ R3 (cubeT n) '' ((2⁻¹ : ℝ) • cuSet) := by
  rw [image_constVAdd _ (by norm_num)]
  ext x
  simp only [Set.mem_ofPred_eq, cuSet, mem_sol]
  constructor
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [cuN, cubeB, inner_vec] at h0 h1 h2 h3 h4 h5
    fin_cases j <;> simp [cuN, cuB, cubeT, inner_vec] <;> linarith
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp [cuN, cuB, cubeT, inner_vec] at h0 h1 h2 h3 h4 h5
    fin_cases j <;> simp [cuN, cubeB, inner_vec] <;> linarith

/-- **The tiling of space by unit cubes.** -/
noncomputable def cubeTiling : ConvexTiling (ℤ × ℤ × ℤ) R3 :=
  mkTiling cuN cubeB
    (fun k => by
      intro h
      have := congrArg (fun v : R3 => ⟪v, v⟫) h
      fin_cases k <;> simp [cuN] at this)
    (fun n => bounded_of_eq _ _ (cube_eq n) cu_bounded)
    (fun n => ⟨cubeT n, fun k => by fin_cases k <;> simp [cuN, cubeB, cubeT, inner_vec] <;> linarith⟩)
    (fun x => by
      refine ⟨(⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋), fun j => ?_⟩
      have := Int.floor_le (x 0); have := Int.lt_floor_add_one (x 0)
      have := Int.floor_le (x 1); have := Int.lt_floor_add_one (x 1)
      have := Int.floor_le (x 2); have := Int.lt_floor_add_one (x 2)
      fin_cases j <;> simp [cuN, cubeB, inner_vec] <;> linarith)
    (fun ⟨a, b, c⟩ ⟨a', b', c'⟩ x hi hj => by
      have i0 := hi 0; have i1 := hi 1; have i2 := hi 2; have i3 := hi 3; have i4 := hi 4; have i5 := hi 5
      have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3; have j4 := hj 4; have j5 := hj 5
      simp [cuN, cubeB, inner_vec] at i0 i1 i2 i3 i4 i5 j0 j1 j2 j3 j4 j5
      rw [int_eq_of (u := x 0) (a := a) (a' := a') (by linarith) (by linarith) (by linarith) (by linarith),
        int_eq_of (u := x 1) (a := b) (a' := b') (by linarith) (by linarith) (by linarith) (by linarith),
        int_eq_of (u := x 2) (a := c) (a' := c') (by linarith) (by linarith) (by linarith) (by linarith)])
    (fun x => by
      refine ((Set.finite_Icc (⌊x 0⌋ - 2) (⌊x 0⌋ + 2)).prod ((Set.finite_Icc (⌊x 1⌋ - 2) (⌊x 1⌋ + 2)).prod
        (Set.finite_Icc (⌊x 2⌋ - 2) (⌊x 2⌋ + 2)))).subset ?_
      rintro ⟨a, b, c⟩ ⟨y, hy, hU⟩
      have i0 := hy 0; have i1 := hy 1; have i2 := hy 2; have i3 := hy 3; have i4 := hy 4; have i5 := hy 5
      obtain ⟨l0, r0⟩ := abs_lt.1 (hU 0)
      obtain ⟨l2, r2⟩ := abs_lt.1 (hU 2)
      obtain ⟨l4, r4⟩ := abs_lt.1 (hU 4)
      simp [cuN, cubeB, inner_vec] at i0 i1 i2 i3 i4 i5 l0 r0 l2 r2 l4 r4
      exact ⟨int_near (u := y 0) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := y 1) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := y 2) (by linarith) (by linarith) (by linarith) (by linarith)⟩)

/-- **Corollary 1, positive half (1): the cube fills space alone.** -/
theorem cube_tiling : ∃ (ι : Type) (T : ConvexTiling ι R3), ∀ i, SimilarCopy (T.P i) cuSet :=
  ⟨_, cubeTiling, fun n => ⟨_, 2⁻¹, by norm_num, by exact cube_eq n⟩⟩

/-! ### The regular tetrahedron and the regular octahedron fill space (the octet honeycomb) -/

/-- Offsets of the octet tile `(a, b, c, k)`, for the normals `ocN`
(`f₁, f₂, f₃, −f₄, f₄, −f₃, −f₂, −f₁`): `a ≤ f₂ ≤ a+1, b ≤ f₃ ≤ b+1, c ≤ f₄ ≤ c+1, s+k ≤ f₁ ≤ s+k+1`. -/
noncomputable def octB (i : ℤ × ℤ × ℤ × Fin 3) : Fin 8 → ℝ :=
  ![i.1 + i.2.1 + i.2.2.1 + ((i.2.2.2 : ℕ) : ℝ) + 1, i.1 + 1, i.2.1 + 1, -i.2.2.1, i.2.2.1 + 1, -i.2.1, -i.1,
    -(i.1 + i.2.1 + i.2.2.1 + ((i.2.2.2 : ℕ) : ℝ))]

/-- Centre of the octet tile `(a, b, c, k)`. -/
noncomputable def octT (i : ℤ × ℤ × ℤ × Fin 3) : R3 :=
  !₂[(i.1 + i.2.1) / 2 + (((i.2.2.2 : ℕ) : ℝ) + 1) / 4, (i.1 + i.2.2.1) / 2 + (((i.2.2.2 : ℕ) : ℝ) + 1) / 4,
    (i.2.1 + i.2.2.1) / 2 + (((i.2.2.2 : ℕ) : ℝ) + 1) / 4]

/-- The tile `k = 0` is the regular tetrahedron `t − ¼ · teSet`. -/
lemma octet_eq0 (a b c : ℤ) :
    sol ocN (octB (a, b, c, 0)) = negT (octT (a, b, c, 0)) '' ((4⁻¹ : ℝ) • teSet) := by
  rw [image_negT _ (by norm_num)]
  ext x
  simp only [Set.mem_ofPred_eq, teSet, mem_sol]
  constructor
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [ocN, octB, inner_vec] at h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases j <;> simp [teN, teB, octT, inner_vec] <;> linarith
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [teN, teB, octT, inner_vec] at h0 h1 h2 h3
    fin_cases j <;> simp [ocN, octB, inner_vec] <;> linarith

/-- The tile `k = 1` is the regular octahedron `t + ½ · ocSet`. -/
lemma octet_eq1 (a b c : ℤ) :
    sol ocN (octB (a, b, c, 1)) = AffineIsometryEquiv.constVAdd ℝ R3 (octT (a, b, c, 1)) ''
      ((2⁻¹ : ℝ) • ocSet) := by
  rw [image_constVAdd _ (by norm_num)]
  ext x
  simp only [Set.mem_ofPred_eq, ocSet, mem_sol]
  constructor
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [ocN, octB, inner_vec] at h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases j <;> simp [ocN, ocB, octT, inner_vec] <;> linarith
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [ocN, ocB, octT, inner_vec] at h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases j <;> simp [ocN, octB, inner_vec] <;> linarith

/-- The tile `k = 2` is the regular tetrahedron `t + ¼ · teSet`. -/
lemma octet_eq2 (a b c : ℤ) :
    sol ocN (octB (a, b, c, 2)) = AffineIsometryEquiv.constVAdd ℝ R3 (octT (a, b, c, 2)) ''
      ((4⁻¹ : ℝ) • teSet) := by
  rw [image_constVAdd _ (by norm_num)]
  ext x
  simp only [Set.mem_ofPred_eq, teSet, mem_sol]
  constructor
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [ocN, octB, inner_vec] at h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases j <;> simp [teN, teB, octT, inner_vec] <;> linarith
  · intro h j
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [teN, teB, octT, inner_vec] at h0 h1 h2 h3
    fin_cases j <;> simp [ocN, octB, inner_vec] <;> linarith

/-- **The octet honeycomb**: the tiling of space by regular tetrahedra and regular octahedra. -/
noncomputable def octetTiling : ConvexTiling (ℤ × ℤ × ℤ × Fin 3) R3 :=
  mkTiling ocN octB
    (fun k => by
      intro h
      have := congrArg (fun v : R3 => ⟪v, v⟫) h
      fin_cases k <;> simp [ocN] at this)
    (fun ⟨a, b, c, k⟩ => by
      fin_cases k
      · exact bounded_of_eq _ _ (octet_eq0 a b c) te_bounded
      · exact bounded_of_eq _ _ (octet_eq1 a b c) oc_bounded
      · exact bounded_of_eq _ _ (octet_eq2 a b c) te_bounded)
    (fun ⟨a, b, c, k⟩ => ⟨octT (a, b, c, k), fun j => by
      fin_cases k <;> fin_cases j <;> simp [ocN, octB, octT, inner_vec] <;> norm_num <;> linarith⟩)
    (fun x => by
      obtain ⟨A, hA1, hA2⟩ : ∃ A : ℤ, (A : ℝ) ≤ x 0 + x 1 - x 2 ∧ x 0 + x 1 - x 2 < A + 1 :=
        ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
      obtain ⟨B, hB1, hB2⟩ : ∃ B : ℤ, (B : ℝ) ≤ x 0 - x 1 + x 2 ∧ x 0 - x 1 + x 2 < B + 1 :=
        ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
      obtain ⟨C, hC1, hC2⟩ : ∃ C : ℤ, (C : ℝ) ≤ -x 0 + x 1 + x 2 ∧ -x 0 + x 1 + x 2 < C + 1 :=
        ⟨_, Int.floor_le _, Int.lt_floor_add_one _⟩
      have key : ∀ k : Fin 3, ((k : ℕ) : ℝ) ≤ x 0 + x 1 + x 2 - (A + B + C) →
          x 0 + x 1 + x 2 - (A + B + C) ≤ (k : ℕ) + 1 → x ∈ sol ocN (octB (A, B, C, k)) := by
        intro k h1 h2 j
        fin_cases j <;> simp [ocN, octB, inner_vec] <;> linarith
      by_cases r1 : x 0 + x 1 + x 2 - (A + B + C) < 1
      · exact ⟨_, key 0 (by simp; linarith) (by simp; linarith)⟩
      by_cases r2 : x 0 + x 1 + x 2 - (A + B + C) < 2
      · exact ⟨_, key 1 (by simp; linarith) (by simp; linarith)⟩
      · exact ⟨_, key 2 (by simp; linarith) (by simp; linarith)⟩)
    (fun ⟨a, b, c, k⟩ ⟨a', b', c', k'⟩ x hi hj => by
      have i0 := hi 0; have i1 := hi 1; have i2 := hi 2; have i3 := hi 3
      have i4 := hi 4; have i5 := hi 5; have i6 := hi 6; have i7 := hi 7
      have j0 := hj 0; have j1 := hj 1; have j2 := hj 2; have j3 := hj 3
      have j4 := hj 4; have j5 := hj 5; have j6 := hj 6; have j7 := hj 7
      simp [ocN, octB, inner_vec] at i0 i1 i2 i3 i4 i5 i6 i7 j0 j1 j2 j3 j4 j5 j6 j7
      have ha := int_eq_of (u := x 0 + x 1 - x 2) (a := a) (a' := a')
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hb := int_eq_of (u := x 0 - x 1 + x 2) (a := b) (a' := b')
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hc := int_eq_of (u := -x 0 + x 1 + x 2) (a := c) (a' := c')
        (by linarith) (by linarith) (by linarith) (by linarith)
      subst ha hb hc
      have hk := nat_eq_of (u := x 0 + x 1 + x 2 - (a + b + c)) (a := (k : ℕ)) (a' := (k' : ℕ))
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [Fin.ext hk])
    (fun x => by
      refine ((Set.finite_Icc (⌊x 0 + x 1 - x 2⌋ - 2) (⌊x 0 + x 1 - x 2⌋ + 2)).prod
        ((Set.finite_Icc (⌊x 0 - x 1 + x 2⌋ - 2) (⌊x 0 - x 1 + x 2⌋ + 2)).prod
        ((Set.finite_Icc (⌊-x 0 + x 1 + x 2⌋ - 2) (⌊-x 0 + x 1 + x 2⌋ + 2)).prod
        Set.finite_univ))).subset ?_
      rintro ⟨a, b, c, k⟩ ⟨y, hy, hU⟩
      have i1 := hy 1; have i2 := hy 2; have i3 := hy 3; have i4 := hy 4; have i5 := hy 5; have i6 := hy 6
      obtain ⟨l1, r1⟩ := abs_lt.1 (hU 1)
      obtain ⟨l2, r2⟩ := abs_lt.1 (hU 2)
      obtain ⟨l4, r4⟩ := abs_lt.1 (hU 4)
      simp [ocN, octB, inner_vec] at i1 i2 i3 i4 i5 i6 l1 r1 l2 r2 l4 r4
      exact ⟨int_near (u := y 0 + y 1 - y 2) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := y 0 - y 1 + y 2) (by linarith) (by linarith) (by linarith) (by linarith),
        int_near (u := -y 0 + y 1 + y 2) (by linarith) (by linarith) (by linarith) (by linarith),
        Set.mem_univ _⟩)

/-- Every octet tile is a regular tetrahedron or a regular octahedron. -/
lemma octet_similar (i : ℤ × ℤ × ℤ × Fin 3) :
    SimilarCopy (octetTiling.P i) teSet ∨ SimilarCopy (octetTiling.P i) ocSet := by
  obtain ⟨a, b, c, k⟩ := i
  fin_cases k
  · exact Or.inl ⟨_, 4⁻¹, by norm_num, octet_eq0 a b c⟩
  · exact Or.inr ⟨_, 2⁻¹, by norm_num, octet_eq1 a b c⟩
  · exact Or.inl ⟨_, 4⁻¹, by norm_num, octet_eq2 a b c⟩

/-- **Corollary 1, positive half (2): the regular tetrahedron and the regular octahedron together fill space**
(the octet honeycomb; both solids occur). -/
theorem octet_tiling : ∃ (ι : Type) (T : ConvexTiling ι R3),
    (∀ i, SimilarCopy (T.P i) teSet ∨ SimilarCopy (T.P i) ocSet) ∧
    (∃ i, SimilarCopy (T.P i) teSet) ∧ (∃ i, SimilarCopy (T.P i) ocSet) :=
  ⟨_, octetTiling, octet_similar, ⟨(0, 0, 0, 0), _, 4⁻¹, by norm_num, octet_eq0 0 0 0⟩,
    ⟨(0, 0, 0, 1), _, 2⁻¹, by norm_num, octet_eq1 0 0 0⟩⟩

end PlatonicFill
