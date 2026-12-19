import Mathlib
import Target

private lemma DE18.prime5 : Nat.Prime 5 := by norm_num

private def DE18.phi (a b : ZMod 5) : (Fin 3 → ZMod 5) →ₗ[ZMod 5] ZMod 5 where
  toFun v := v 0 + a * v 1 + b * v 2
  map_add' u v := by
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def DE18.plane (a b : ZMod 5) : Submodule (ZMod 5) (Fin 3 → ZMod 5) :=
  LinearMap.ker (DE18.phi a b)

private lemma DE18.range_phi (a b : ZMod 5) :
    LinearMap.range (DE18.phi a b) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  refine ⟨![y, 0, 0], ?_⟩
  simp [DE18.phi]

private lemma DE18.finrank_plane [Fact (Nat.Prime 5)] (a b : ZMod 5) :
    Module.finrank (ZMod 5) (DE18.plane a b) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (DE18.phi a b)
  rw [DE18.range_phi, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  change Module.finrank (ZMod 5) (LinearMap.ker (DE18.phi a b)) = 2
  omega

private lemma DE18.plane_injective :
    Function.Injective (fun p : ZMod 5 × ZMod 5 => DE18.plane p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only at h
  have h₁ : (![-a₁, 1, 0] : Fin 3 → ZMod 5) ∈ DE18.plane a₁ b₁ := by
    simp [DE18.plane, DE18.phi]
  rw [h] at h₁
  have ha : -a₁ + a₂ = 0 := by
    simpa [DE18.plane, DE18.phi] using h₁
  have h₂ : (![-b₁, 0, 1] : Fin 3 → ZMod 5) ∈ DE18.plane a₁ b₁ := by
    simp [DE18.plane, DE18.phi]
  rw [h] at h₂
  have hb : -b₁ + b₂ = 0 := by
    simpa [DE18.plane, DE18.phi] using h₂
  ext
  · exact neg_add_eq_zero.mp ha
  · exact neg_add_eq_zero.mp hb

private lemma DE18.finrank_inf_plane [Fact (Nat.Prime 5)] {p₁ p₂ : ZMod 5 × ZMod 5}
    (hne : p₁ ≠ p₂) :
    Module.finrank (ZMod 5) ↥(DE18.plane p₁.1 p₁.2 ⊓ DE18.plane p₂.1 p₂.2) = 1 := by
  set P₁ := DE18.plane p₁.1 p₁.2
  set P₂ := DE18.plane p₂.1 p₂.2
  have hP₁ : Module.finrank (ZMod 5) P₁ = 2 := DE18.finrank_plane p₁.1 p₁.2
  have hP₂ : Module.finrank (ZMod 5) P₂ = 2 := DE18.finrank_plane p₂.1 p₂.2
  have hneP : P₁ ≠ P₂ := fun heq => hne (DE18.plane_injective heq)
  have hlt : P₁ < P₁ ⊔ P₂ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hle : P₂ ≤ P₁ := heq ▸ le_sup_right
    have heq' : P₂ = P₁ := Submodule.eq_of_le_of_finrank_eq hle (by rw [hP₂, hP₁])
    exact hneP heq'.symm
  have hgt : 2 < Module.finrank (ZMod 5) ↥(P₁ ⊔ P₂) := by
    rw [← hP₁]
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hle3 : Module.finrank (ZMod 5) ↥(P₁ ⊔ P₂) ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (P₁ ⊔ P₂)
  have hsup : Module.finrank (ZMod 5) ↥(P₁ ⊔ P₂) = 3 := by omega
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
  rw [hsup, hP₁, hP₂] at hsum
  omega

private def DE18.idx (x : Fin 4 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) +
    4 * (if x 2 then 1 else 0) + 8 * (if x 3 then 1 else 0)

private def DE18.pair (x : Fin 4 → Bool) : ZMod 5 × ZMod 5 :=
  (((DE18.idx x % 5 : ℕ) : ZMod 5), ((DE18.idx x / 5 : ℕ) : ZMod 5))

private lemma DE18.pair_injective : Function.Injective DE18.pair := by
  decide

private def DE18.codeword (x : Fin 4 → Bool) : Submodule (ZMod 5) (Fin 3 → ZMod 5) :=
  if x = (fun _ => false) then ⊥ else DE18.plane (DE18.pair x).1 (DE18.pair x).2

private lemma DE18.codeword_zero : DE18.codeword (fun _ => false) = ⊥ := by
  simp [DE18.codeword]

private lemma DE18.codeword_ne_zero {x : Fin 4 → Bool} (hx : x ≠ (fun _ => false)) :
    DE18.codeword x = DE18.plane (DE18.pair x).1 (DE18.pair x).2 := by
  simp [DE18.codeword, hx]

private lemma DE18.plane_ne_bot (a b : ZMod 5) : DE18.plane a b ≠ ⊥ := by
  have : Fact (Nat.Prime 5) := ⟨DE18.prime5⟩
  intro h
  have h1 := DE18.finrank_plane a b
  rw [h, finrank_bot] at h1
  omega

private lemma DE18.codeword_injective : Function.Injective DE18.codeword := by
  intro x y h
  by_cases hx : x = (fun _ => false)
  · by_cases hy : y = (fun _ => false)
    · rw [hx, hy]
    · rw [hx, DE18.codeword_zero, DE18.codeword_ne_zero hy] at h
      exact absurd h.symm (DE18.plane_ne_bot _ _)
  · by_cases hy : y = (fun _ => false)
    · rw [hy, DE18.codeword_zero, DE18.codeword_ne_zero hx] at h
      exact absurd h (DE18.plane_ne_bot _ _)
    · rw [DE18.codeword_ne_zero hx, DE18.codeword_ne_zero hy] at h
      exact DE18.pair_injective (DE18.plane_injective h)

private lemma DE18.dS_codeword [Fact (Nat.Prime 5)] (x y : Fin 4 → Bool) :
    ((Module.finrank (ZMod 5) (DE18.codeword x) : ℤ) +
      Module.finrank (ZMod 5) (DE18.codeword y) -
      2 * Module.finrank (ZMod 5) ↥(DE18.codeword x ⊓ DE18.codeword y)) =
    if x = y then 0 else 2 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hinf : DE18.codeword x ⊓ DE18.codeword x = DE18.codeword x := inf_idem _
    rw [hinf]
    ring
  · simp only [hxy, ↓reduceIte]
    by_cases hx : x = (fun _ => false)
    · have hy : y ≠ (fun _ => false) := fun h => hxy (hx.trans h.symm)
      rw [hx, DE18.codeword_zero, DE18.codeword_ne_zero hy, bot_inf_eq, finrank_bot,
        DE18.finrank_plane]
      norm_num
    · by_cases hy : y = (fun _ => false)
      · rw [hy, DE18.codeword_zero, DE18.codeword_ne_zero hx, inf_bot_eq, finrank_bot,
          DE18.finrank_plane]
        norm_num
      · rw [DE18.codeword_ne_zero hx, DE18.codeword_ne_zero hy]
        have hne : DE18.pair x ≠ DE18.pair y := fun h => hxy (DE18.pair_injective h)
        rw [DE18.finrank_plane, DE18.finrank_plane, DE18.finrank_inf_plane hne]
        norm_num

private lemma DE18.xor_cancel (a b c : Fin 4 → Bool) :
    ((fun i => xor (a i) (b i)) = (fun i => xor (a i) (c i))) ↔ b = c := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all
  · intro h
    rw [h]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have : Fact (Nat.Prime 5) := ⟨DE18.prime5⟩
  intro htarget
  have h5 := htarget (ZMod 5) inferInstance inferInstance 3
  have hbound := h5.1
  let U : Set (Submodule (ZMod 5) (Fin 3 → ZMod 5)) := Set.range DE18.codeword
  let e : (Fin 4 → Bool) ≃ U := Equiv.ofInjective DE18.codeword DE18.codeword_injective
  have hzero : (⊥ : Submodule (ZMod 5) (Fin 3 → ZMod 5)) ∈ U := ⟨fun _ => false, DE18.codeword_zero⟩
  have he_zero : e (fun _ => false) = ⟨⊥, hzero⟩ := by
    apply Subtype.ext
    exact DE18.codeword_zero
  let op : U → U → U := fun u v => e (fun i => xor (e.symm u i) (e.symm v i))
  have hlin :
      ∃ hzero' : (⊥ : Submodule (ZMod 5) (Fin 3 → ZMod 5)) ∈ U, ∃ op' : U → U → U,
        let zero : U := ⟨⊥, hzero'⟩
        (∀ x y z : U, op' (op' x y) z = op' x (op' y z)) ∧
        (∀ x y : U, op' x y = op' y x) ∧
        (∀ x : U, op' zero x = x ∧ op' x zero = x) ∧
        (∀ x : U, op' x x = zero) ∧
        (∀ x y z : U,
          ((Module.finrank (ZMod 5) (op' x y).val : ℤ) +
            Module.finrank (ZMod 5) (op' x z).val -
            2 * Module.finrank (ZMod 5) ↥((op' x y).val ⊓ (op' x z).val)) =
          ((Module.finrank (ZMod 5) y.val : ℤ) +
            Module.finrank (ZMod 5) z.val -
            2 * Module.finrank (ZMod 5) ↥(y.val ⊓ z.val))) := by
    refine ⟨hzero, op, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      simp only [op, Equiv.symm_apply_apply]
      congr 1; funext i
      exact Bool.xor_assoc _ _ _
    · intro x y
      simp only [op]
      congr 1; funext i
      exact Bool.xor_comm _ _
    · intro x
      have hsym0 : e.symm ⟨⊥, hzero⟩ = (fun _ => false) := by
        rw [← he_zero, Equiv.symm_apply_apply]
      constructor
      · simp only [op, hsym0, Bool.false_xor]
        exact e.apply_symm_apply x
      · simp only [op, hsym0, Bool.xor_false]
        exact e.apply_symm_apply x
    · intro x
      simp only [op, Bool.xor_self]
      exact he_zero
    · intro x y z
      have h1 : (op x y).val = DE18.codeword (fun i => xor (e.symm x i) (e.symm y i)) := rfl
      have h2 : (op x z).val = DE18.codeword (fun i => xor (e.symm x i) (e.symm z i)) := rfl
      have hy : y.val = DE18.codeword (e.symm y) := (congrArg Subtype.val (e.apply_symm_apply y)).symm
      have hz : z.val = DE18.codeword (e.symm z) := (congrArg Subtype.val (e.apply_symm_apply z)).symm
      rw [h1, h2, hy, hz, DE18.dS_codeword, DE18.dS_codeword]
      simp only [DE18.xor_cancel]
  have hcard_le : Nat.card ↥U ≤ 2 ^ 3 := hbound U hlin
  have hcard_eq : Nat.card ↥U = 16 := by
    rw [Nat.card_congr e.symm]
    simp
  omega
