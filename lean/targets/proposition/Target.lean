import Mathlib

def wishpool_target_prop : Prop :=
  ∃ decides : ℕ → ℕ → ℕ → Bool,
    ∀ (d : ℕ) (G : Type) [Group G] [Fintype G]
      (π : G → Matrix (Fin d) (Fin d) ℂ)
      (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))),
      let V := EuclideanSpace ℂ (Fin d)
      let act : G → V →ₗ[ℂ] V := fun g => Matrix.toEuclideanLin (π g)
      let invariant : Set G → Submodule ℂ V → Prop :=
        fun H Y => ∀ g ∈ H, ∀ v ∈ Y, act g v ∈ Y
      let isModel : Prop :=
        (∀ g, π g ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
        (∀ x y, ∃ c : ℂ, ‖c‖ = 1 ∧ π x * π y = c • π (x * y)) ∧
        (∀ x y, (∃ c : ℂ, ‖c‖ = 1 ∧ π x = c • π y) → x = y) ∧
        (∀ Y : Submodule ℂ V, invariant Set.univ Y → Y = ⊥ ∨ Y = ⊤)
      let L : Set G :=
        {g | ∀ v : V, W.starProjection (act g v) = act g (W.starProjection v)}
      let S : Set G :=
        {g | ∃ c : ℂ, ‖c‖ = 1 ∧
          ∀ v : V, W.starProjection (act g (W.starProjection v)) = c • W.starProjection v}
      let clifford : Prop :=
        W ≠ ⊥ ∧
          ∃ H : Subgroup G,
            invariant (H : Set G) W ∧
            (∀ Y : Submodule ℂ V, Y ≤ W → invariant (H : Set G) Y → Y = ⊥ ∨ Y = W) ∧
            d * (H : Set G).ncard = Fintype.card G * Module.finrank ℂ W
      let weakStabilizer : Prop :=
        W ≠ ⊥ ∧
          ∃ (H : Subgroup G) (f : H → ℂ),
            (∀ h, ‖f h‖ = 1) ∧
            ∀ v : V, v ∈ W ↔ ∀ h : H, act (h : G) v = f h • v
      0 < d → isModel → clifford →
        (decides L.ncard S.ncard (Fintype.card G) = true ↔ weakStabilizer)
