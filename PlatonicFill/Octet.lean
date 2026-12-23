/-
Platonic solids filling space, part 4: the octet honeycomb as a lattice tiling, two regular tetrahedra to one
regular octahedron.

`octetTiling` (`PlatonicFill/Positive.lean`) has the tiles `(a, b, c, k)`, `a, b, c ∈ ℤ`, `k ∈ {0, 1, 2}`: the
rhombohedron `a ≤ f₂ ≤ a+1, b ≤ f₃ ≤ b+1, c ≤ f₄ ≤ c+1` cut into a regular tetrahedron (`k = 0`), a regular
octahedron (`k = 1`) and a regular tetrahedron (`k = 2`).

* `octet_translate`: the tile `(a, b, c, k)` is the tile `(0, 0, 0, k)` moved by the vector
  `octV a b c = ((a+b)/2, (a+c)/2, (b+c)/2)` (these vectors form the face-centred cubic lattice).
* `octet_two_to_one`: **the octet honeycomb**: a tiling of space in which every tile is a translate, by a vector
  of that lattice, of one of three tiles: two regular tetrahedra `g '' (¼ · teSet)` and one regular octahedron
  `g '' (½ · ocSet)`, all of edge `√2/2` (`teSet` has edge `2√2`, `ocSet` edge `√2`). Since tiles with distinct
  indices have disjoint interiors, every lattice translate carries exactly two tetrahedra and one octahedron:
  tetrahedra and octahedra in the ratio 2 : 1.
With Claude (Anthropic). No `sorry`.
-/
module

public import PlatonicFill.Positive

@[expose] public section

open Set Module Real
open scoped RealInnerProductSpace Pointwise

namespace PlatonicFill

open Packets PacketsGen
open DehnCanon.Library (R3 sol IsPoly)

/-- The lattice vector of the octet cell `(a, b, c)`. -/
noncomputable def octV (a b c : ℤ) : R3 := !₂[((a : ℝ) + b) / 2, ((a : ℝ) + c) / 2, ((b : ℝ) + c) / 2]

/-- The octet tile `(a, b, c, k)` is the tile `(0, 0, 0, k)` moved by `octV a b c`. -/
lemma octet_translate (a b c : ℤ) (k : Fin 3) :
    octetTiling.P (a, b, c, k) = (fun x => octV a b c + x) '' octetTiling.P (0, 0, 0, k) := by
  show sol ocN (octB (a, b, c, k)) = (fun x => octV a b c + x) '' sol ocN (octB (0, 0, 0, k))
  ext x
  constructor
  · intro h
    refine ⟨x - octV a b c, fun j => ?_, by simp⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [ocN, octB, inner_vec] at h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases j <;> simp [ocN, octB, inner_vec, octV] <;> linarith
  · rintro ⟨y, hy, rfl⟩ j
    have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
    have h4 := hy 4; have h5 := hy 5; have h6 := hy 6; have h7 := hy 7
    simp [ocN, octB, inner_vec] at h0 h1 h2 h3 h4 h5 h6 h7
    fin_cases j <;> simp [ocN, octB, inner_vec, octV] <;> linarith

/-- **The octet honeycomb, two tetrahedra to one octahedron.** A tiling of space indexed by `ℤ³ × {0, 1, 2}`: the
tiles `(a, b, c, 0)` and `(a, b, c, 2)` are regular tetrahedra `g '' (¼ · teSet)`, the tile `(a, b, c, 1)` is a
regular octahedron `g '' (½ · ocSet)` (so all of edge `√2/2`: `teSet` has edge `2√2`, `ocSet` edge `√2`, read from
their corners; the statement gives the scales), and every tile `(a, b, c, k)` is the tile `(0, 0, 0, k)`
moved by `((a+b)/2, (a+c)/2, (b+c)/2)`. -/
theorem octet_two_to_one : ∃ T : ConvexTiling (ℤ × ℤ × ℤ × Fin 3) R3, ∀ a b c : ℤ,
    (∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P (a, b, c, 0) = g '' ((4⁻¹ : ℝ) • teSet)) ∧
    (∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P (a, b, c, 1) = g '' ((2⁻¹ : ℝ) • ocSet)) ∧
    (∃ g : R3 ≃ᵃⁱ[ℝ] R3, T.P (a, b, c, 2) = g '' ((4⁻¹ : ℝ) • teSet)) ∧
    ∀ k : Fin 3, T.P (a, b, c, k) = (fun x => octV a b c + x) '' T.P (0, 0, 0, k) :=
  ⟨octetTiling, fun a b c =>
    ⟨⟨_, octet_eq0 a b c⟩, ⟨_, octet_eq1 a b c⟩, ⟨_, octet_eq2 a b c⟩, octet_translate a b c⟩⟩

end PlatonicFill
