import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F : Type) (_ : Field F) (_ : Fintype F) (n : ℕ),
    let W := Submodule F (Fin n → F)
    let dS : W → W → ℤ := fun X Y =>
      (Module.finrank F X : ℤ) + Module.finrank F Y -
        2 * Module.finrank F ↥(X ⊓ Y)
    let IsLinearCode : Set W → Prop := fun U =>
      ∃ hzero : (⊥ : W) ∈ U, ∃ op : U → U → U,
        let zero : U := ⟨⊥, hzero⟩
        (∀ x y z : U, op (op x y) z = op x (op y z)) ∧
        (∀ x y : U, op x y = op y x) ∧
        (∀ x : U, op zero x = x ∧ op x zero = x) ∧
        (∀ x : U, op x x = zero) ∧
        (∀ x y z : U, dS (op x y).val (op x z).val = dS y.val z.val)
    (∀ U : Set W, IsLinearCode U → Nat.card ↥U ≤ 2 ^ n) ∧
    (∃ U : Set W, IsLinearCode U ∧ Nat.card ↥U = 2 ^ n)
