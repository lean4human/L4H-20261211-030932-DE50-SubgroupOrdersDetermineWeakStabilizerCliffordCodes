import Target

-- Part 1: Phased permutation (monomial) matrices on Fin 8 and coordinate subspaces

def de_bit0 (i : Fin 8) : Bool := (i.1 / 4) % 2 == 1
def de_bit1 (i : Fin 8) : Bool := (i.1 / 2) % 2 == 1
def de_bit2 (i : Fin 8) : Bool := i.1 % 2 == 1

def de_mkFin8 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 4 else 0) + (if b1 then 2 else 0) + (if b2 then 1 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

def de_flip (f0 f1 f2 : Bool) : Equiv.Perm (Fin 8) where
  toFun i := de_mkFin8 (xor (de_bit0 i) f0) (xor (de_bit1 i) f1) (xor (de_bit2 i) f2)
  invFun i := de_mkFin8 (xor (de_bit0 i) f0) (xor (de_bit1 i) f1) (xor (de_bit2 i) f2)
  left_inv i := by fin_cases i <;> cases f0 <;> cases f1 <;> cases f2 <;> decide
  right_inv i := by fin_cases i <;> cases f0 <;> cases f1 <;> cases f2 <;> decide

lemma de_flip_mul (a0 a1 a2 b0 b1 b2 : Bool) :
    de_flip a0 a1 a2 * de_flip b0 b1 b2 = de_flip (xor a0 b0) (xor a1 b1) (xor a2 b2) := by
  ext i
  fin_cases i <;> cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

lemma de_flip_inj {a0 a1 a2 b0 b1 b2 : Bool}
    (h : de_flip a0 a1 a2 = de_flip b0 b1 b2) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  have h0 : (de_flip a0 a1 a2 0).1 = (de_flip b0 b1 b2 0).1 :=
    congr_arg (fun σ : Equiv.Perm (Fin 8) => (σ 0).1) h
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
    simp [de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2] at h0 ⊢

lemma de_bit0_flip (f0 f1 f2 : Bool) (j : Fin 8) :
    de_bit0 (de_flip f0 f1 f2 j) = xor (de_bit0 j) f0 := by
  fin_cases j <;> cases f0 <;> cases f1 <;> cases f2 <;> decide

lemma de_bit1_flip (f0 f1 f2 : Bool) (j : Fin 8) :
    de_bit1 (de_flip f0 f1 f2 j) = xor (de_bit1 j) f1 := by
  fin_cases j <;> cases f0 <;> cases f1 <;> cases f2 <;> decide

lemma de_bit2_flip (f0 f1 f2 : Bool) (j : Fin 8) :
    de_bit2 (de_flip f0 f1 f2 j) = xor (de_bit2 j) f2 := by
  fin_cases j <;> cases f0 <;> cases f1 <;> cases f2 <;> decide

def de_phase (k : ZMod 4) : ℂ := Complex.I ^ k.val

lemma de_phase_0 : de_phase 0 = 1 := by simp [de_phase]
lemma de_phase_1 : de_phase 1 = Complex.I := by
  unfold de_phase
  rw [show (1 : ZMod 4).val = 1 by decide, pow_one]
lemma de_phase_2 : de_phase 2 = -1 := by
  unfold de_phase
  rw [show (2 : ZMod 4).val = 2 by decide]
  exact Complex.I_sq
lemma de_phase_3 : de_phase 3 = -Complex.I := by
  unfold de_phase
  rw [show (3 : ZMod 4).val = 3 by decide, pow_succ, Complex.I_sq]
  ring

lemma de_phase_norm (k : ZMod 4) : ‖de_phase k‖ = 1 := by
  unfold de_phase
  simp [Complex.norm_I]

lemma de_phase_ne_zero (k : ZMod 4) : de_phase k ≠ 0 := by
  intro h
  have h1 := de_phase_norm k
  rw [h, norm_zero] at h1
  norm_num at h1

lemma de_I_pow_mod4 (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

lemma de_phase_mul (a b : ZMod 4) : de_phase a * de_phase b = de_phase (a + b) := by
  unfold de_phase
  rw [← pow_add, de_I_pow_mod4, ZMod.val_add]

lemma de_phase_star_mul (a : ZMod 4) : star (de_phase a) * de_phase a = 1 := by
  unfold de_phase
  rw [star_pow, ← mul_pow]
  have h : star Complex.I * Complex.I = 1 := by simp
  rw [h, one_pow]

lemma de_phase_inj {a b : ZMod 4} (h : de_phase a = de_phase b) : a = b := by
  have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by
    rcases x with ⟨n, hn⟩
    interval_cases n
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp only [de_phase_0, de_phase_1, de_phase_2, de_phase_3] at h;
       first
       | (have hre := congr_arg Complex.re h; norm_num at hre; done)
       | (have him := congr_arg Complex.im h; norm_num at him))

def de_monomial (σ : Equiv.Perm (Fin 8)) (φ : Fin 8 → ZMod 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => if i = σ j then de_phase (φ j) else 0

lemma de_monomial_unitary (σ : Equiv.Perm (Fin 8)) (φ : Fin 8 → ZMod 4) :
    de_monomial σ φ ∈ Matrix.unitaryGroup (Fin 8) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, de_monomial, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact de_phase_star_mul (φ i)
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hne]
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma de_monomial_mul (σ₁ σ₂ : Equiv.Perm (Fin 8)) (φ₁ φ₂ : Fin 8 → ZMod 4) :
    de_monomial σ₁ φ₁ * de_monomial σ₂ φ₂ =
      de_monomial (σ₁ * σ₂) (fun j => φ₁ (σ₂ j) + φ₂ j) := by
  ext i j
  simp only [Matrix.mul_apply, de_monomial, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ₂ j)]
  · by_cases h : i = σ₁ (σ₂ j)
    · simp [h, de_phase_mul]
    · simp [h]
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma de_monomial_smul (σ : Equiv.Perm (Fin 8)) (φ : Fin 8 → ZMod 4) (c : ZMod 4) :
    de_phase c • de_monomial σ φ = de_monomial σ (fun j => c + φ j) := by
  ext i j
  simp only [Matrix.smul_apply, de_monomial, smul_eq_mul]
  split_ifs
  · exact de_phase_mul c (φ j)
  · simp

lemma de_monomial_toEuclideanLin (σ : Equiv.Perm (Fin 8)) (φ : Fin 8 → ZMod 4)
    (v : EuclideanSpace ℂ (Fin 8)) (i : Fin 8) :
    (Matrix.toEuclideanLin (de_monomial σ φ) v) i = de_phase (φ (σ.symm i)) * v (σ.symm i) := by
  change (Matrix.mulVec (de_monomial σ φ) v.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, de_monomial]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro b _ hb
    have hne : i ≠ σ b := fun h => hb ((σ.symm_apply_eq).mpr h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma de_monomial_eq_smul_iff (σ₁ σ₂ : Equiv.Perm (Fin 8)) (φ₁ φ₂ : Fin 8 → ZMod 4) (c : ℂ)
    (_hc : ‖c‖ = 1) :
    de_monomial σ₁ φ₁ = c • de_monomial σ₂ φ₂ ↔
      σ₁ = σ₂ ∧ ∀ j : Fin 8, de_phase (φ₁ j) = c * de_phase (φ₂ j) := by
  constructor
  · intro heq
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun j => ?_
      have h := congr_fun (congr_fun heq (σ₁ j)) j
      simp only [de_monomial, Matrix.smul_apply, smul_eq_mul, ↓reduceIte] at h
      by_contra hne
      simp only [hne, ↓reduceIte, mul_zero] at h
      exact de_phase_ne_zero (φ₁ j) h
    refine ⟨hσ, fun j => ?_⟩
    subst hσ
    have h := congr_fun (congr_fun heq (σ₁ j)) j
    simpa [de_monomial] using h
  · rintro ⟨rfl, hφ⟩
    ext i j
    simp only [de_monomial, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact hφ j
    · simp

lemma de_monomial_eq_smul_zmod (σ₁ σ₂ : Equiv.Perm (Fin 8)) (φ₁ φ₂ : Fin 8 → ZMod 4)
    (h : ∃ c : ℂ, ‖c‖ = 1 ∧ de_monomial σ₁ φ₁ = c • de_monomial σ₂ φ₂) :
    σ₁ = σ₂ ∧ ∀ j : Fin 8, φ₁ j - φ₂ j = φ₁ 0 - φ₂ 0 := by
  rcases h with ⟨c, hc, heq⟩
  rcases (de_monomial_eq_smul_iff σ₁ σ₂ φ₁ φ₂ c hc).mp heq with ⟨hσ, hφ⟩
  refine ⟨hσ, fun j => ?_⟩
  have hc0 : c = de_phase (φ₁ 0 - φ₂ 0) := by
    have h0 := hφ 0
    have hm : de_phase (φ₁ 0) * de_phase (-φ₂ 0) = (c * de_phase (φ₂ 0)) * de_phase (-φ₂ 0) :=
      congr_arg (fun z => z * de_phase (-φ₂ 0)) h0
    rw [de_phase_mul, mul_assoc, de_phase_mul, add_neg_cancel, de_phase_0, mul_one] at hm
    simpa [sub_eq_add_neg] using hm.symm
  have hj := hφ j
  rw [hc0, de_phase_mul] at hj
  have hEq : φ₁ j = φ₁ 0 - φ₂ 0 + φ₂ j := de_phase_inj hj
  exact sub_eq_of_eq_add hEq

-- Coordinate subspace W_I = {v | forall i not in I, v i = 0}

def de_coordSub (I : Finset (Fin 8)) : Submodule ℂ (EuclideanSpace ℂ (Fin 8)) where
  carrier := {v | ∀ i, i ∉ I → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb i hi => by
    change a i + b i = 0
    simp [ha i hi, hb i hi]
  smul_mem' := fun c {a} ha i hi => by
    change c * a i = 0
    simp [ha i hi]

def de_stdBasis (k : Fin 8) : EuclideanSpace ℂ (Fin 8) :=
  WithLp.toLp 2 (fun i => if i = k then (1 : ℂ) else 0)

lemma de_stdBasis_apply (k i : Fin 8) : de_stdBasis k i = if i = k then 1 else 0 := rfl

lemma de_stdBasis_ne_zero (k : Fin 8) : de_stdBasis k ≠ 0 := by
  intro h
  have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 8) => v k) h
  change (if k = k then (1 : ℂ) else 0) = 0 at h1
  simp at h1

lemma de_stdBasis_mem_coordSub {I : Finset (Fin 8)} {k : Fin 8} (hk : k ∈ I) :
    de_stdBasis k ∈ de_coordSub I := by
  intro i hi
  change (if i = k then (1 : ℂ) else 0) = 0
  have hne : i ≠ k := fun h => hi (h ▸ hk)
  simp [hne]

lemma de_coordSub_starProjection (I : Finset (Fin 8)) (v : EuclideanSpace ℂ (Fin 8)) (i : Fin 8) :
    ((de_coordSub I).starProjection v) i = if i ∈ I then v i else 0 := by
  let w : EuclideanSpace ℂ (Fin 8) := WithLp.toLp 2 (fun j => if j ∈ I then v j else 0)
  have hw_mem : w ∈ de_coordSub I := by
    intro j hj
    change (if j ∈ I then v j else 0) = 0
    simp [hj]
  have hw_orth : v - w ∈ (de_coordSub I)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ I
    · have : (v - w) j = 0 := by change v j - (if j ∈ I then v j else 0) = 0; simp [hj]
      simp [this]
    · have : u j = 0 := hu j hj
      simp [this]
  have hproj : (de_coordSub I).starProjection v = w := by
    have h2 : (de_coordSub I).starProjection w = w :=
      Submodule.starProjection_eq_self_iff.mpr hw_mem
    have h3 : (de_coordSub I).starProjection (v - w) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (de_coordSub I)).mpr hw_orth
    have h4 : (de_coordSub I).starProjection v = (de_coordSub I).starProjection w +
        (de_coordSub I).starProjection (v - w) := by
      rw [← map_add, add_sub_cancel]
    rw [h4, h2, h3, add_zero]
  rw [hproj]

lemma de_monomial_mem_L_iff (I : Finset (Fin 8)) (σ : Equiv.Perm (Fin 8)) (φ : Fin 8 → ZMod 4) :
    (∀ v : EuclideanSpace ℂ (Fin 8),
      (de_coordSub I).starProjection (Matrix.toEuclideanLin (de_monomial σ φ) v) =
      Matrix.toEuclideanLin (de_monomial σ φ) ((de_coordSub I).starProjection v)) ↔
      ∀ j : Fin 8, j ∈ I ↔ σ j ∈ I := by
  constructor
  · intro hL j
    have hv := congr_arg (fun w : EuclideanSpace ℂ (Fin 8) => w (σ j)) (hL (de_stdBasis j))
    rw [de_coordSub_starProjection, de_monomial_toEuclideanLin, de_monomial_toEuclideanLin,
      de_coordSub_starProjection] at hv
    simp only [Equiv.symm_apply_apply, de_stdBasis_apply, ↓reduceIte, mul_one] at hv
    by_cases hj : j ∈ I <;> by_cases hsj : σ j ∈ I <;> simp [hj, hsj] at hv ⊢
    · exact absurd hv.symm (de_phase_ne_zero (φ j))
    · exact absurd hv (de_phase_ne_zero (φ j))
  · intro hI v
    ext i
    rw [de_coordSub_starProjection, de_monomial_toEuclideanLin, de_monomial_toEuclideanLin,
      de_coordSub_starProjection]
    have hiff : σ.symm i ∈ I ↔ i ∈ I := by
      simpa using hI (σ.symm i)
    by_cases hi : i ∈ I
    · simp [hi, hiff.mpr hi]
    · simp [hi, mt hiff.mp hi]

lemma de_monomial_mem_S_iff (I : Finset (Fin 8)) (σ : Equiv.Perm (Fin 8)) (φ : Fin 8 → ZMod 4) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
      (de_coordSub I).starProjection (Matrix.toEuclideanLin (de_monomial σ φ) ((de_coordSub I).starProjection v)) =
      c • (de_coordSub I).starProjection v) ↔
      (∀ j ∈ I, σ j = j) ∧ (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ j ∈ I, de_phase (φ j) = c) := by
  constructor
  · rintro ⟨c, hc, hS⟩
    have hfix : ∀ j ∈ I, σ j = j ∧ de_phase (φ j) = c := by
      intro j hj
      have h1 := congr_arg (fun w : EuclideanSpace ℂ (Fin 8) => w j) (hS (de_stdBasis j))
      rw [de_coordSub_starProjection, de_monomial_toEuclideanLin, de_coordSub_starProjection] at h1
      change (if j ∈ I then de_phase (φ (σ.symm j)) *
        (if σ.symm j ∈ I then de_stdBasis j (σ.symm j) else 0) else 0) =
        c * ((de_coordSub I).starProjection (de_stdBasis j) j) at h1
      rw [de_coordSub_starProjection, de_stdBasis_apply] at h1
      simp only [hj, ↓reduceIte] at h1
      have hne0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; norm_num at hc
      have hsymm : σ.symm j = j := by
        by_contra hne
        simp only [de_stdBasis_apply, hne, ↓reduceIte, ite_self, mul_zero, mul_one] at h1
        exact hne0 h1.symm
      have hσj : σ j = j := by
        have := congr_arg σ hsymm
        simpa using this.symm
      rw [hsymm] at h1
      simp only [hj, de_stdBasis_apply, ↓reduceIte, mul_one] at h1
      exact ⟨hσj, h1⟩
    exact ⟨fun j hj => (hfix j hj).1, ⟨c, hc, fun j hj => (hfix j hj).2⟩⟩
  · rintro ⟨hfix, c, hc, hφ⟩
    refine ⟨c, hc, fun v => ?_⟩
    ext i
    rw [de_coordSub_starProjection, de_monomial_toEuclideanLin, de_coordSub_starProjection]
    change (if i ∈ I then de_phase (φ (σ.symm i)) * (if σ.symm i ∈ I then v (σ.symm i) else 0) else 0) =
      c * ((de_coordSub I).starProjection v i)
    rw [de_coordSub_starProjection]
    by_cases hi : i ∈ I
    · have hsymm : σ.symm i = i := (σ.symm_apply_eq).mpr (hfix i hi).symm
      rw [hsymm, hφ i hi]
      simp [hi]
    · simp [hi]

lemma de_coordSub_finrank (I : Finset (Fin 8)) :
    Module.finrank ℂ (de_coordSub I) = I.card := by
  let e : (de_coordSub I) ≃ₗ[ℂ] ({i : Fin 8 // i ∈ I} → ℂ) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨WithLp.toLp 2 (fun i => if h : i ∈ I then f ⟨i, h⟩ else 0), by
        intro i hi; change (if h : i ∈ I then f ⟨i, h⟩ else 0) = 0; simp [hi]⟩
      left_inv := fun v => by
        ext i
        change (if h : i ∈ I then v.1 i else 0) = v.1 i
        split_ifs with h
        · rfl
        · exact (v.2 i h).symm
      right_inv := fun f => by
        ext ⟨i, hi⟩
        change (if h : i ∈ I then f ⟨i, h⟩ else 0) = f ⟨i, hi⟩
        simp [hi] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]

lemma de_eq_top_of_stdBasis {Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8))}
    (h : ∀ k : Fin 8, de_stdBasis k ∈ Y) : Y = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ k : Fin 8, v k • de_stdBasis k := by
    ext i
    change v i = (∑ k : Fin 8, v k • de_stdBasis k) i
    have hsum : (∑ k : Fin 8, v k • de_stdBasis k) i = ∑ k : Fin 8, v k * de_stdBasis k i := by
      rw [WithLp.ofLp_sum]
      simp [Finset.sum_apply]
    rw [hsum, Finset.sum_eq_single i]
    · simp [de_stdBasis_apply]
    · intro k _ hk; simp [de_stdBasis_apply, hk.symm]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [hv]
  exact Submodule.sum_mem Y fun k _ => Y.smul_mem (v k) (h k)

lemma de_sub_eq_coordSub_of_two {a b : Fin 8} (hab : a ≠ b)
    {Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8))}
    (hY : Y ≤ de_coordSub ({a, b} : Finset (Fin 8)))
    (ha : de_stdBasis a ∈ Y) (hb : de_stdBasis b ∈ Y) :
    Y = de_coordSub ({a, b} : Finset (Fin 8)) := by
  apply le_antisymm hY
  intro v hv
  have hsum : v = v a • de_stdBasis a + v b • de_stdBasis b := by
    ext i
    change v i = v a * de_stdBasis a i + v b * de_stdBasis b i
    by_cases hia : i = a
    · subst hia; simp [de_stdBasis_apply, hab]
    · by_cases hib : i = b
      · subst hib; simp [de_stdBasis_apply, hab.symm]
      · have hnot : i ∉ ({a, b} : Finset (Fin 8)) := by simp [hia, hib]
        simp [de_stdBasis_apply, hia, hib, hv i hnot]
  rw [hsum]
  exact Y.add_mem (Y.smul_mem (v a) ha) (Y.smul_mem (v b) hb)

lemma de_irred_two {a b : Fin 8} (hab : a ≠ b)
    {Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8))}
    (hY : Y ≤ de_coordSub ({a, b} : Finset (Fin 8)))
    (Z X : Matrix (Fin 8) (Fin 8) ℂ)
    (hZ_mem : ∀ v ∈ Y, Matrix.toEuclideanLin Z v ∈ Y)
    (hX_mem : ∀ v ∈ Y, Matrix.toEuclideanLin X v ∈ Y)
    (hZa : ∀ v ∈ de_coordSub ({a, b} : Finset (Fin 8)), (Matrix.toEuclideanLin Z v) a = v a)
    (hZb : ∀ v ∈ de_coordSub ({a, b} : Finset (Fin 8)), (Matrix.toEuclideanLin Z v) b = -v b)
    (hZout : ∀ v ∈ de_coordSub ({a, b} : Finset (Fin 8)),
      ∀ i, i ≠ a → i ≠ b → (Matrix.toEuclideanLin Z v) i = 0)
    (hXa : Matrix.toEuclideanLin X (de_stdBasis a) = de_stdBasis b)
    (hXb : Matrix.toEuclideanLin X (de_stdBasis b) = de_stdBasis a) :
    Y = ⊥ ∨ Y = de_coordSub ({a, b} : Finset (Fin 8)) := by
  by_cases hbot : Y = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ v ∈ Y, v ≠ 0 := by
      by_contra hall
      apply hbot
      rw [eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hall ⟨v, hv, hv0⟩
    rcases hne with ⟨v, hvY, hv0⟩
    have hv_in := hY hvY
    have hva_mem : v a • de_stdBasis a ∈ Y := by
      have h1 : ((2 : ℂ)⁻¹) • (v + Matrix.toEuclideanLin Z v) ∈ Y :=
        Y.smul_mem _ (Y.add_mem hvY (hZ_mem v hvY))
      have heq : ((2 : ℂ)⁻¹) • (v + Matrix.toEuclideanLin Z v) = v a • de_stdBasis a := by
        ext i
        change (2 : ℂ)⁻¹ * (v i + (Matrix.toEuclideanLin Z v) i) = v a * de_stdBasis a i
        rw [de_stdBasis_apply]
        by_cases hia : i = a
        · subst hia; rw [hZa v hv_in]; simp; ring
        · by_cases hib : i = b
          · subst hib; rw [hZb v hv_in]; simp [hab.symm]
          · rw [hZout v hv_in i hia hib, hv_in i (by simp [hia, hib])]; simp [hia]
      rwa [heq] at h1
    have hvb_mem : v b • de_stdBasis b ∈ Y := by
      have h1 : ((2 : ℂ)⁻¹) • (v - Matrix.toEuclideanLin Z v) ∈ Y :=
        Y.smul_mem _ (Y.sub_mem hvY (hZ_mem v hvY))
      have heq : ((2 : ℂ)⁻¹) • (v - Matrix.toEuclideanLin Z v) = v b • de_stdBasis b := by
        ext i
        change (2 : ℂ)⁻¹ * (v i - (Matrix.toEuclideanLin Z v) i) = v b * de_stdBasis b i
        rw [de_stdBasis_apply]
        by_cases hib : i = b
        · subst hib; rw [hZb v hv_in]; simp; ring
        · by_cases hia : i = a
          · subst hia; rw [hZa v hv_in]; simp [hab]
          · rw [hZout v hv_in i hia hib, hv_in i (by simp [hia, hib])]; simp [hib]
      rwa [heq] at h1
    have hor : v a ≠ 0 ∨ v b ≠ 0 := by
      by_contra hboth
      have hva : v a = 0 := by by_contra h; exact hboth (Or.inl h)
      have hvb : v b = 0 := by by_contra h; exact hboth (Or.inr h)
      apply hv0; ext i
      by_cases hia : i = a
      · subst hia; exact hva
      · by_cases hib : i = b
        · subst hib; exact hvb
        · exact hv_in i (by simp [hia, hib])
    rcases hor with hva0 | hvb0
    · have ha : de_stdBasis a ∈ Y := by
        have h1 := Y.smul_mem (v a)⁻¹ hva_mem
        rwa [smul_smul, inv_mul_cancel₀ hva0, one_smul] at h1
      have hb : de_stdBasis b ∈ Y := by
        rw [← hXa]; exact hX_mem _ ha
      exact de_sub_eq_coordSub_of_two hab hY ha hb
    · have hb : de_stdBasis b ∈ Y := by
        have h1 := Y.smul_mem (v b)⁻¹ hvb_mem
        rwa [smul_smul, inv_mul_cancel₀ hvb0, one_smul] at h1
      have ha : de_stdBasis a ∈ Y := by
        rw [← hXb]; exact hX_mem _ hb
      exact de_sub_eq_coordSub_of_two hab hY ha hb

-- Helper: irreducibility on C^8 from 3 diagonal sign-separators and 3 bit-flips
lemma de_irred_fin8 {Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8))}
    (hZ1 : ∀ v ∈ Y, Matrix.toEuclideanLin (de_monomial 1 (fun j => if de_bit1 j then 2 else 0)) v ∈ Y)
    (hZ2 : ∀ v ∈ Y, Matrix.toEuclideanLin (de_monomial 1 (fun j => if de_bit2 j then 2 else 0)) v ∈ Y)
    (hD0 : ∀ v ∈ Y, ∃ φ0 : Fin 8 → ZMod 4,
      Matrix.toEuclideanLin (de_monomial 1 φ0) v ∈ Y ∧
      ∀ j : Fin 8, φ0 (de_flip true false false j) = φ0 j + 2)
    (hX0 : ∀ v ∈ Y, Matrix.toEuclideanLin (de_monomial (de_flip true false false) (fun _ => 0)) v ∈ Y)
    (hX1 : ∀ v ∈ Y, Matrix.toEuclideanLin (de_monomial (de_flip false true false) (fun _ => 0)) v ∈ Y)
    (hX2 : ∀ v ∈ Y, Matrix.toEuclideanLin (de_monomial (de_flip false false true) (fun _ => 0)) v ∈ Y) :
    Y = ⊥ ∨ Y = ⊤ := by
  by_cases hbot : Y = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ v ∈ Y, v ≠ 0 := by
      by_contra hall
      apply hbot
      rw [eq_bot_iff]
      intro v hv
      by_contra hv0
      exact hall ⟨v, hv, hv0⟩
    rcases hne with ⟨v, hvY, hv0⟩
    have hex : ∃ i0 : Fin 8, v i0 ≠ 0 := by
      by_contra hall
      apply hv0; ext i
      by_contra hi; exact hall ⟨i, hi⟩
    rcases hex with ⟨i0, hi0⟩
    -- Project onto de_bit2 = de_bit2 i0
    let s2 : ℂ := if de_bit2 i0 then -1 else 1
    let v1 : EuclideanSpace ℂ (Fin 8) :=
      ((2 : ℂ)⁻¹) • (v + s2 • Matrix.toEuclideanLin (de_monomial 1 (fun j => if de_bit2 j then 2 else 0)) v)
    have hv1Y : v1 ∈ Y := Y.smul_mem _ (Y.add_mem hvY (Y.smul_mem s2 (hZ2 v hvY)))
    have hv1_eq : ∀ i : Fin 8, v1 i = if de_bit2 i = de_bit2 i0 then v i else 0 := by
      intro i
      change (2 : ℂ)⁻¹ * (v i + s2 * (Matrix.toEuclideanLin (de_monomial 1 (fun j => if de_bit2 j then 2 else 0)) v) i) = _
      rw [de_monomial_toEuclideanLin]
      rw [show (1 : Equiv.Perm (Fin 8)).symm i = i from rfl]
      dsimp only [s2]
      cases de_bit2 i <;> cases de_bit2 i0 <;> simp [de_phase_0, de_phase_2] <;> ring
    -- Project onto de_bit1 = de_bit1 i0
    let s1 : ℂ := if de_bit1 i0 then -1 else 1
    let v2 : EuclideanSpace ℂ (Fin 8) :=
      ((2 : ℂ)⁻¹) • (v1 + s1 • Matrix.toEuclideanLin (de_monomial 1 (fun j => if de_bit1 j then 2 else 0)) v1)
    have hv2Y : v2 ∈ Y := Y.smul_mem _ (Y.add_mem hv1Y (Y.smul_mem s1 (hZ1 v1 hv1Y)))
    have hv2_eq : ∀ i : Fin 8, v2 i = if de_bit1 i = de_bit1 i0 ∧ de_bit2 i = de_bit2 i0 then v i else 0 := by
      intro i
      change (2 : ℂ)⁻¹ * (v1 i + s1 * (Matrix.toEuclideanLin (de_monomial 1 (fun j => if de_bit1 j then 2 else 0)) v1) i) = _
      rw [de_monomial_toEuclideanLin]
      rw [show (1 : Equiv.Perm (Fin 8)).symm i = i from rfl, hv1_eq i]
      dsimp only [s1]
      cases de_bit1 i <;> cases de_bit1 i0 <;> cases de_bit2 i <;> cases de_bit2 i0 <;>
        simp [de_phase_0, de_phase_2] <;> ring
    -- Project onto i = i0 using hD0
    rcases hD0 v2 hv2Y with ⟨φ0, hD0v2, hφ0_flip⟩
    let s0 : ℂ := de_phase (-φ0 i0)
    let v3 : EuclideanSpace ℂ (Fin 8) :=
      ((2 : ℂ)⁻¹) • (v2 + s0 • Matrix.toEuclideanLin (de_monomial 1 φ0) v2)
    have hv3Y : v3 ∈ Y := Y.smul_mem _ (Y.add_mem hv2Y (Y.smul_mem s0 hD0v2))
    have hv3_eq : v3 = v i0 • de_stdBasis i0 := by
      ext i
      change (2 : ℂ)⁻¹ * (v2 i + s0 * (Matrix.toEuclideanLin (de_monomial 1 φ0) v2) i) =
        v i0 * de_stdBasis i0 i
      rw [de_monomial_toEuclideanLin, show (1 : Equiv.Perm (Fin 8)).symm i = i from rfl,
        hv2_eq i, de_stdBasis_apply]
      by_cases hii : i = i0
      · subst hii
        dsimp only [s0]
        rw [← mul_assoc, de_phase_mul, neg_add_cancel, de_phase_0]
        simp; ring
      · by_cases hb12 : de_bit1 i = de_bit1 i0 ∧ de_bit2 i = de_bit2 i0
        · have hflip_eq : i = de_flip true false false i0 := by
            fin_cases i <;> fin_cases i0 <;> simp [de_bit1, de_bit2, de_flip, de_mkFin8, de_bit0] at hii hb12 ⊢
          simp only [hb12, hii, ↓reduceIte, and_self]; rw [hflip_eq, hφ0_flip i0]
          dsimp only [s0]
          rw [← mul_assoc, de_phase_mul, show -φ0 i0 + (φ0 i0 + 2) = 2 by ring, de_phase_2]
          ring
        · simp only [hb12, hii, ↓reduceIte]; ring
    have hi0_mem : de_stdBasis i0 ∈ Y := by
      rw [hv3_eq] at hv3Y
      have h1 := Y.smul_mem (v i0)⁻¹ hv3Y
      rwa [smul_smul, inv_mul_cancel₀ hi0, one_smul] at h1
    have hflip_mem : ∀ (f0 f1 f2 : Bool) (k : Fin 8), de_stdBasis k ∈ Y →
        de_stdBasis (de_flip f0 f1 f2 k) ∈ Y := by
      have hstep : ∀ (σ : Equiv.Perm (Fin 8)) (hσ : ∀ v ∈ Y, Matrix.toEuclideanLin (de_monomial σ (fun _ => 0)) v ∈ Y)
          (k : Fin 8), de_stdBasis k ∈ Y → de_stdBasis (σ k) ∈ Y := by
        intro σ hσ k hk
        have heq : Matrix.toEuclideanLin (de_monomial σ (fun _ => 0)) (de_stdBasis k) = de_stdBasis (σ k) := by
          ext i
          rw [de_monomial_toEuclideanLin, de_stdBasis_apply, de_stdBasis_apply, de_phase_0, one_mul]
          by_cases h : i = σ k
          · subst h; simp
          · have hne : σ.symm i ≠ k := fun he => h (by rw [← he, Equiv.apply_symm_apply])
            simp [h, hne]
        rw [← heq]
        exact hσ _ hk
      intro f0 f1 f2 k hk
      have h0 : de_stdBasis (de_flip f0 false false k) ∈ Y := by
        cases f0
        · simpa [show de_flip false false false k = k by fin_cases k <;> decide] using hk
        · exact hstep _ hX0 k hk
      have h1 : de_stdBasis (de_flip f0 f1 false k) ∈ Y := by
        cases f1
        · exact h0
        · have heq : de_flip false true false (de_flip f0 false false k) = de_flip f0 true false k := by
            fin_cases k <;> cases f0 <;> decide
          rw [← heq]; exact hstep _ hX1 _ h0
      cases f2
      · exact h1
      · have heq : de_flip false false true (de_flip f0 f1 false k) = de_flip f0 f1 true k := by
          fin_cases k <;> cases f0 <;> cases f1 <;> decide
        rw [← heq]; exact hstep _ hX2 _ h1
    apply de_eq_top_of_stdBasis
    intro k
    have heq : de_flip (xor (de_bit0 i0) (de_bit0 k)) (xor (de_bit1 i0) (de_bit1 k))
        (xor (de_bit2 i0) (de_bit2 k)) i0 = k := by
      fin_cases i0 <;> fin_cases k <;> decide
    rw [← heq]
    exact hflip_mem _ _ _ i0 hi0_mem

-- Part 2: DihedralGroup 4 and Multiplicative (ZMod 2) building blocks

abbrev DE_D8 := DihedralGroup 4
abbrev DE_Z2 := Multiplicative (ZMod 2)

def de_d8_flip : DE_D8 → Bool
  | .r _ => false
  | .sr _ => true

def de_d8_rot : DE_D8 → ZMod 4
  | .r k => k
  | .sr k => k

def de_z2_flip (t : DE_Z2) : Bool := t.toAdd == 1

def de_z2_rot (t : DE_Z2) : ZMod 4 := if t.toAdd == 1 then 2 else 0

lemma de_z2_cases (t : DE_Z2) : t.toAdd = 0 ∨ t.toAdd = 1 := by
  rcases h : t.toAdd with ⟨n, hn⟩
  interval_cases n
  · left; rfl
  · right; rfl

lemma de_d8_flip_mul (a b : DE_D8) :
    de_d8_flip (a * b) = xor (de_d8_flip a) (de_d8_flip b) := by
  cases a <;> cases b <;> rfl

lemma de_z2_flip_mul (a b : DE_Z2) :
    de_z2_flip (a * b) = xor (de_z2_flip a) (de_z2_flip b) := by
  rcases de_z2_cases a with ha | ha <;> rcases de_z2_cases b with hb | hb <;>
    simp [de_z2_flip, toAdd_mul, ha, hb]

lemma de_d8_phase_step (a b : DE_D8) (bit : Bool) :
    (if xor bit (de_d8_flip b) then de_d8_rot a else 0) + (if bit then de_d8_rot b else 0) =
    (if de_d8_flip b then de_d8_rot a else 0) + (if bit then de_d8_rot (a * b) else 0) := by
  cases a with
  | r ka =>
    cases b with
    | r kb => cases bit <;> simp [de_d8_flip, de_d8_rot]
    | sr kb => cases bit <;> simp [de_d8_flip, de_d8_rot]
  | sr ka =>
    cases b with
    | r kb => cases bit <;> simp [de_d8_flip, de_d8_rot]
    | sr kb => cases bit <;> simp [de_d8_flip, de_d8_rot]

lemma de_d8_phase_2step (a b : DE_D8) (f bit : Bool) :
    (if xor bit f then 2 * de_d8_rot a else 0) + (if bit then 2 * de_d8_rot b else 0) =
    (if f then 2 * de_d8_rot a else 0) + (if bit then 2 * de_d8_rot (a * b) else 0) := by
  have h2_neg : ∀ k : ZMod 4, 2 * k + 2 * k = 0 := by intro k; fin_cases k <;> decide
  have h2_sub : ∀ k1 k2 : ZMod 4, 2 * (k2 - k1) = 2 * k1 + 2 * k2 := by
    intro k1 k2; fin_cases k1 <;> fin_cases k2 <;> decide
  cases a with
  | r ka =>
    cases b with
    | r kb =>
      cases f <;> cases bit <;> simp [de_d8_rot, mul_add]
      rw [← add_assoc, h2_neg, zero_add]
    | sr kb =>
      cases f <;> cases bit <;> simp [de_d8_rot, h2_sub]
      rw [← add_assoc, h2_neg, zero_add]
  | sr ka =>
    cases b with
    | r kb =>
      cases f <;> cases bit <;> simp [de_d8_rot, mul_add]
      rw [← add_assoc, h2_neg, zero_add]
    | sr kb =>
      cases f <;> cases bit <;> simp [de_d8_rot, h2_sub]
      rw [← add_assoc, h2_neg, zero_add]

lemma de_z2_phase_step (z1 z2 : DE_Z2) (f bit : Bool) :
    (if xor bit f then de_z2_rot z1 else 0) + (if bit then de_z2_rot z2 else 0) =
    (if f then de_z2_rot z1 else 0) + (if bit then de_z2_rot (z1 * z2) else 0) := by
  rcases de_z2_cases z1 with h1 | h1 <;> rcases de_z2_cases z2 with h2 | h2 <;>
    cases f <;> cases bit <;> simp [de_z2_rot, toAdd_mul, h1, h2] <;> decide

-- Part 3: Model 1 — G1 = (D8 x Z2) x D8, |G1| = 128, |L1| = 32, |S1| = 4, Clifford, NOT weakStabilizer

abbrev DE_G1 := (DE_D8 × DE_Z2) × DE_D8

def de_σ1 (g : DE_G1) : Equiv.Perm (Fin 8) :=
  de_flip (de_z2_flip g.1.2) (de_d8_flip g.1.1) (de_d8_flip g.2)

def de_φ1 (g : DE_G1) (j : Fin 8) : ZMod 4 :=
  (if de_bit0 j then 2 * de_d8_rot g.1.1 else 0) +
  (if de_bit1 j then de_d8_rot g.1.1 else 0) +
  (if de_bit2 j then de_d8_rot g.2 else 0)

def de_π1 (g : DE_G1) : Matrix (Fin 8) (Fin 8) ℂ :=
  de_monomial (de_σ1 g) (de_φ1 g)

lemma de_π1_mul (x y : DE_G1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ de_π1 x * de_π1 y = c • de_π1 (x * y) := by
  let c : ZMod 4 :=
    (if de_z2_flip y.1.2 then 2 * de_d8_rot x.1.1 else 0) +
    (if de_d8_flip y.1.1 then de_d8_rot x.1.1 else 0) +
    (if de_d8_flip y.2 then de_d8_rot x.2 else 0)
  refine ⟨de_phase c, de_phase_norm c, ?_⟩
  unfold de_π1
  rw [de_monomial_mul, de_monomial_smul]
  have hσ : de_σ1 x * de_σ1 y = de_σ1 (x * y) := by
    unfold de_σ1
    rw [de_flip_mul]
    change de_flip _ _ _ = de_flip (de_z2_flip (x.1.2 * y.1.2))
      (de_d8_flip (x.1.1 * y.1.1)) (de_d8_flip (x.2 * y.2))
    rw [de_z2_flip_mul, de_d8_flip_mul, de_d8_flip_mul]
  rw [hσ]
  congr 1
  funext j
  simp only [de_φ1, de_σ1, de_bit0_flip, de_bit1_flip, de_bit2_flip]
  have h0 := de_d8_phase_2step x.1.1 y.1.1 (de_z2_flip y.1.2) (de_bit0 j)
  have h1 := de_d8_phase_step x.1.1 y.1.1 (de_bit1 j)
  have h2 := de_d8_phase_step x.2 y.2 (de_bit2 j)
  change _ = c + _
  dsimp only [c]
  linear_combination h0 + h1 + h2

lemma de_π1_faithful (x y : DE_G1) (h : ∃ c : ℂ, ‖c‖ = 1 ∧ de_π1 x = c • de_π1 y) : x = y := by
  rcases de_monomial_eq_smul_zmod (de_σ1 x) (de_σ1 y) (de_φ1 x) (de_φ1 y) h with ⟨hσ, hφ⟩
  rcases de_flip_inj hσ with ⟨hf0, hf1, hf2⟩
  have h1 : de_d8_rot x.1.1 = de_d8_rot y.1.1 := by
    have h2 := hφ 2
    simp [de_φ1, de_bit0, de_bit1, de_bit2] at h2
    exact sub_eq_zero.mp h2
  have h2 : de_d8_rot x.2 = de_d8_rot y.2 := by
    have h1' := hφ 1
    simp [de_φ1, de_bit0, de_bit1, de_bit2] at h1'
    exact sub_eq_zero.mp h1'
  have ha : x.1.1 = y.1.1 := by
    cases hx : x.1.1 <;> cases hy : y.1.1 <;> simp [hx, hy, de_d8_flip, de_d8_rot] at hf1 h1 ⊢
    all_goals exact h1
  have hb : x.2 = y.2 := by
    cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy, de_d8_flip, de_d8_rot] at hf2 h2 ⊢
    all_goals exact h2
  have ht : x.1.2 = y.1.2 := by
    apply Multiplicative.toAdd.injective
    rcases de_z2_cases x.1.2 with hx | hx <;> rcases de_z2_cases y.1.2 with hy | hy <;>
      simp [de_z2_flip, hx, hy] at hf0 ⊢
  rcases x with ⟨⟨_, _⟩, _⟩; rcases y with ⟨⟨_, _⟩, _⟩
  simp only at ha hb ht
  subst ha hb ht; rfl

lemma de_π1_irred (Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8)))
    (hY : ∀ g : DE_G1, ∀ v ∈ Y, Matrix.toEuclideanLin (de_π1 g) v ∈ Y) :
    Y = ⊥ ∨ Y = ⊤ := by
  refine de_irred_fin8 ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have h := hY ((DihedralGroup.r 2, 1), DihedralGroup.r 0) v hv
    have heq : de_π1 ((DihedralGroup.r 2, 1), DihedralGroup.r 0) =
        de_monomial 1 (fun j => if de_bit1 j then 2 else 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    have h := hY ((DihedralGroup.r 0, 1), DihedralGroup.r 2) v hv
    have heq : de_π1 ((DihedralGroup.r 0, 1), DihedralGroup.r 2) =
        de_monomial 1 (fun j => if de_bit2 j then 2 else 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    refine ⟨de_φ1 ((DihedralGroup.r 1, 1), DihedralGroup.r 0), ?_, ?_⟩
    · have h := hY ((DihedralGroup.r 1, 1), DihedralGroup.r 0) v hv
      have hσ : de_σ1 ((DihedralGroup.r 1, 1), DihedralGroup.r 0) = 1 := by
        ext i; fin_cases i <;> decide
      unfold de_π1 at h; rwa [hσ] at h
    · intro j; fin_cases j <;> decide
  · intro v hv
    have h := hY ((DihedralGroup.r 0, Multiplicative.ofAdd 1), DihedralGroup.r 0) v hv
    have heq : de_π1 ((DihedralGroup.r 0, Multiplicative.ofAdd 1), DihedralGroup.r 0) =
        de_monomial (de_flip true false false) (fun _ => 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    have h := hY ((DihedralGroup.sr 0, 1), DihedralGroup.r 0) v hv
    have heq : de_π1 ((DihedralGroup.sr 0, 1), DihedralGroup.r 0) =
        de_monomial (de_flip false true false) (fun _ => 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    have h := hY ((DihedralGroup.r 0, 1), DihedralGroup.sr 0) v hv
    have heq : de_π1 ((DihedralGroup.r 0, 1), DihedralGroup.sr 0) =
        de_monomial (de_flip false false true) (fun _ => 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h

def de_I1 : Finset (Fin 8) := {0, 2}
def de_W1 : Submodule ℂ (EuclideanSpace ℂ (Fin 8)) := de_coordSub de_I1

lemma de_L1_mem (g : DE_G1) :
    (∀ v : EuclideanSpace ℂ (Fin 8),
      de_W1.starProjection (Matrix.toEuclideanLin (de_π1 g) v) =
      Matrix.toEuclideanLin (de_π1 g) (de_W1.starProjection v)) ↔
      de_z2_flip g.1.2 = false ∧ de_d8_flip g.2 = false := by
  unfold de_W1 de_π1
  rw [de_monomial_mem_L_iff]
  constructor
  · intro h
    have h0 := (h 0).mp (by decide)
    unfold de_σ1 at h0
    cases h0' : de_z2_flip g.1.2 <;> cases h1' : de_d8_flip g.1.1 <;> cases h2' : de_d8_flip g.2 <;>
      simp [h0', h1', h2', de_I1, de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2] at h0 ⊢
  · rintro ⟨hf0, hf2⟩ j
    unfold de_σ1
    rw [hf0, hf2]
    fin_cases j <;> cases de_d8_flip g.1.1 <;> decide

lemma de_S1_mem (g : DE_G1) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
      de_W1.starProjection (Matrix.toEuclideanLin (de_π1 g) (de_W1.starProjection v)) =
      c • de_W1.starProjection v) ↔
      g.1.1 = DihedralGroup.r 0 ∧ de_z2_flip g.1.2 = false ∧ de_d8_flip g.2 = false := by
  unfold de_W1 de_π1
  rw [de_monomial_mem_S_iff]
  constructor
  · rintro ⟨hfix, c, hc, hφ⟩
    have h0 : de_σ1 g 0 = 0 := hfix 0 (by decide)
    have hfl : de_z2_flip g.1.2 = false ∧ de_d8_flip g.1.1 = false ∧ de_d8_flip g.2 = false := by
      unfold de_σ1 at h0
      cases h0' : de_z2_flip g.1.2 <;> cases h1' : de_d8_flip g.1.1 <;> cases h2' : de_d8_flip g.2 <;>
        simp [h0', h1', h2', de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2] at h0 ⊢
    have hφ0 := hφ 0 (by decide)
    have hφ2 := hφ 2 (by decide)
    have hph : de_phase (de_φ1 g 2) = de_phase (de_φ1 g 0) := by rw [hφ2, hφ0]
    have hrot : de_d8_rot g.1.1 = 0 := by
      have := de_phase_inj hph
      simpa [de_φ1, de_bit0, de_bit1, de_bit2] using this
    have ha : g.1.1 = DihedralGroup.r 0 := by
      cases hx : g.1.1 with
      | r k => simp [hx, de_d8_rot] at hrot; rw [hrot]
      | sr k => simp [hx, de_d8_flip] at hfl
    exact ⟨ha, hfl.1, hfl.2.2⟩
  · rintro ⟨ha, hf0, hf2⟩
    refine ⟨?_, 1, by simp, ?_⟩
    · intro j hj
      unfold de_σ1; rw [ha, hf0, hf2]
      fin_cases j <;> simp [de_I1] at hj <;> decide
    · intro j hj
      unfold de_φ1; rw [ha]
      fin_cases j <;> simp [de_I1] at hj <;> simp [de_d8_rot, de_bit0, de_bit1, de_bit2, de_phase_0]

def de_H1 : Subgroup DE_G1 where
  carrier := {g | de_z2_flip g.1.2 = false ∧ de_d8_flip g.2 = false}
  one_mem' := by constructor <;> decide
  mul_mem' := fun {a b} ha hb => by
    change de_z2_flip (a.1.2 * b.1.2) = false ∧ de_d8_flip (a.2 * b.2) = false
    rw [de_z2_flip_mul, de_d8_flip_mul, ha.1, hb.1, ha.2, hb.2]; exact ⟨rfl, rfl⟩
  inv_mem' := fun {a} ha => by
    change de_z2_flip a.1.2⁻¹ = false ∧ de_d8_flip a.2⁻¹ = false
    constructor
    · rcases de_z2_cases a.1.2 with h | h <;> simp [de_z2_flip, h] at ha ⊢
    · cases hb : a.2 <;> simp [hb, de_d8_flip] at ha ⊢

lemma de_z2_flip_eq_false {t : DE_Z2} (h : de_z2_flip t = false) : t = 1 := by
  apply Multiplicative.toAdd.injective
  rcases de_z2_cases t with ht | ht
  · exact ht
  · simp [de_z2_flip, ht] at h

lemma de_d8_flip_eq_false {a : DE_D8} (h : de_d8_flip a = false) : a = DihedralGroup.r (de_d8_rot a) := by
  cases a with
  | r k => rfl
  | sr k => simp [de_d8_flip] at h

lemma de_H1_ncard : (de_H1 : Set DE_G1).ncard = 32 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e : (DE_D8 × ZMod 4) ≃ {g : DE_G1 // g ∈ (de_H1 : Set DE_G1)} :=
    { toFun := fun p => ⟨((p.1, 1), DihedralGroup.r p.2), ⟨show de_z2_flip 1 = false by decide, rfl⟩⟩
      invFun := fun g => (g.1.1.1, de_d8_rot g.1.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨⟨a, t⟩, b⟩, ht, hb⟩ => by
        apply Subtype.ext
        have ht1 : t = 1 := de_z2_flip_eq_false ht
        have hb1 : b = DihedralGroup.r (de_d8_rot b) := de_d8_flip_eq_false hb
        subst ht1; exact Prod.ext rfl hb1.symm }
  rw [← Fintype.card_congr e]
  simp [Fintype.card_prod, ZMod.card, DihedralGroup.card]

lemma de_S1_ncard :
    ({g : DE_G1 | g.1.1 = DihedralGroup.r 0 ∧ de_z2_flip g.1.2 = false ∧ de_d8_flip g.2 = false}).ncard = 4 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e : ZMod 4 ≃ {g : DE_G1 // g ∈ ({g : DE_G1 | g.1.1 = DihedralGroup.r 0 ∧ de_z2_flip g.1.2 = false ∧ de_d8_flip g.2 = false})} :=
    { toFun := fun k => ⟨((DihedralGroup.r 0, 1), DihedralGroup.r k), ⟨rfl, show de_z2_flip 1 = false by decide, rfl⟩⟩
      invFun := fun g => de_d8_rot g.1.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨⟨a, t⟩, b⟩, ha, ht, hb⟩ => by
        apply Subtype.ext
        have ht1 : t = 1 := de_z2_flip_eq_false ht
        have hb1 : b = DihedralGroup.r (de_d8_rot b) := de_d8_flip_eq_false hb
        subst ht1; exact Prod.ext (Prod.ext ha.symm rfl) hb1.symm }
  rw [← Fintype.card_congr e]
  simp [ZMod.card]

lemma de_G1_card : Fintype.card DE_G1 = 128 := by
  simp [Fintype.card_prod, ZMod.card, DihedralGroup.card, Fintype.card_multiplicative]

lemma de_clifford1 :
    de_W1 ≠ ⊥ ∧
    ∃ H : Subgroup DE_G1,
      (∀ g ∈ (H : Set DE_G1), ∀ v ∈ de_W1, Matrix.toEuclideanLin (de_π1 g) v ∈ de_W1) ∧
      (∀ Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8)), Y ≤ de_W1 →
        (∀ g ∈ (H : Set DE_G1), ∀ v ∈ Y, Matrix.toEuclideanLin (de_π1 g) v ∈ Y) →
        Y = ⊥ ∨ Y = de_W1) ∧
      8 * (H : Set DE_G1).ncard = Fintype.card DE_G1 * Module.finrank ℂ de_W1 := by
  refine ⟨?_, de_H1, ?_, ?_, ?_⟩
  · intro h
    have h0 : de_stdBasis 0 ∈ de_W1 := de_stdBasis_mem_coordSub (by decide)
    rw [h, Submodule.mem_bot] at h0
    exact de_stdBasis_ne_zero 0 h0
  · intro g hg v hv
    have hL := (de_L1_mem g).mpr hg
    have hv' : de_W1.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
    have h1 := hL v
    rw [hv'] at h1
    rw [← h1]
    exact Submodule.starProjection_apply_mem de_W1 _
  · intro Y hY hYinv
    refine de_irred_two (a := 0) (b := 2) (by decide) hY
      (de_π1 ((DihedralGroup.r 2, 1), DihedralGroup.r 0))
      (de_π1 ((DihedralGroup.sr 0, 1), DihedralGroup.r 0))
      (hYinv _ ⟨by decide, by decide⟩) (hYinv _ ⟨by decide, by decide⟩) ?_ ?_ ?_ ?_ ?_
    · intro v _; unfold de_π1; rw [de_monomial_toEuclideanLin]
      have hσ : (de_σ1 ((DihedralGroup.r 2, 1), DihedralGroup.r 0)).symm 0 = 0 := by decide
      rw [hσ]; simp [de_φ1, de_bit0, de_bit1, de_bit2, de_phase_0]
    · intro v _; unfold de_π1; rw [de_monomial_toEuclideanLin]
      have hσ : (de_σ1 ((DihedralGroup.r 2, 1), DihedralGroup.r 0)).symm 2 = 2 := by decide
      rw [hσ]; simp [de_φ1, de_d8_rot, de_bit0, de_bit1, de_bit2, de_phase_2]
    · intro v hv i hi0 hi2; unfold de_π1; rw [de_monomial_toEuclideanLin]
      have hσ : (de_σ1 ((DihedralGroup.r 2, 1), DihedralGroup.r 0)).symm i = i := by
        fin_cases i <;> decide
      rw [hσ, hv i (by simp [hi0, hi2]), mul_zero]
    · ext i; unfold de_π1; rw [de_monomial_toEuclideanLin, de_stdBasis_apply, de_stdBasis_apply]
      fin_cases i <;> simp [de_σ1, de_φ1, de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2,
        de_z2_flip, de_d8_flip, de_d8_rot, de_phase_0]
    · ext i; unfold de_π1; rw [de_monomial_toEuclideanLin, de_stdBasis_apply, de_stdBasis_apply]
      fin_cases i <;> simp [de_σ1, de_φ1, de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2,
        de_z2_flip, de_d8_flip, de_d8_rot, de_phase_0]
  · rw [de_H1_ncard, de_G1_card]
    unfold de_W1
    rw [de_coordSub_finrank]
    decide

lemma de_not_weakStab1 :
    ¬ (de_W1 ≠ ⊥ ∧ ∃ (H : Subgroup DE_G1) (f : H → ℂ),
      (∀ h, ‖f h‖ = 1) ∧
      ∀ v : EuclideanSpace ℂ (Fin 8), v ∈ de_W1 ↔ ∀ h : H, Matrix.toEuclideanLin (de_π1 (h : DE_G1)) v = f h • v) := by
  rintro ⟨_, H, f, hf, hiff⟩
  have hS : ∀ h : H, (h : DE_G1).1.1 = DihedralGroup.r 0 ∧
      de_z2_flip (h : DE_G1).1.2 = false ∧ de_d8_flip (h : DE_G1).2 = false := by
    intro h
    rw [← de_S1_mem]
    refine ⟨f h, hf h, fun v => ?_⟩
    have hv : de_W1.starProjection v ∈ de_W1 := Submodule.starProjection_apply_mem de_W1 v
    have hact := (hiff _).mp hv h
    rw [hact, map_smul, Submodule.starProjection_eq_self_iff.mpr hv]
  have hf1 : ∀ h : H, f h = 1 := by
    intro h
    have h0 : de_stdBasis 0 ∈ de_W1 := de_stdBasis_mem_coordSub (by decide)
    have hact := congr_arg (fun w : EuclideanSpace ℂ (Fin 8) => w 0) ((hiff _).mp h0 h)
    rcases hS h with ⟨ha, hf0, hf2⟩
    unfold de_π1 at hact
    rw [de_monomial_toEuclideanLin] at hact
    have hσ0 : (de_σ1 (h : DE_G1)).symm 0 = 0 := by
      have : de_σ1 (h : DE_G1) 0 = 0 := by
        unfold de_σ1; rw [ha, hf0, hf2]; decide
      exact (Equiv.symm_apply_eq _).mpr this.symm
    rw [hσ0, de_stdBasis_apply] at hact
    change de_phase (de_φ1 (h : DE_G1) 0) * (if (0 : Fin 8) = 0 then 1 else 0) = f h * de_stdBasis 0 0 at hact
    simp [de_φ1, de_bit0, de_bit1, de_bit2, de_phase_0, de_stdBasis_apply] at hact
    exact hact.symm
  have he4 : de_stdBasis 4 ∈ de_W1 := by
    rw [hiff]
    intro h
    rw [hf1 h, one_smul]
    rcases hS h with ⟨ha, hf0, hf2⟩
    ext i
    unfold de_π1
    rw [de_monomial_toEuclideanLin, de_stdBasis_apply, de_stdBasis_apply]
    have hσ : de_σ1 (h : DE_G1) = 1 := by
      ext j; unfold de_σ1; rw [ha, hf0, hf2]; fin_cases j <;> decide
    rw [hσ, show (1 : Equiv.Perm (Fin 8)).symm i = i from rfl]
    by_cases hi : i = 4
    · subst hi; unfold de_φ1; rw [ha]; simp [de_d8_rot, de_bit0, de_bit1, de_bit2, de_phase_0]
    · simp [hi]
  have h40 : de_stdBasis 4 4 = 0 := he4 4 (by decide)
  change (if (4 : Fin 8) = 4 then (1 : ℂ) else 0) = 0 at h40
  simp at h40

-- Part 4: Model 2 — G2 = D8 x (Z2 x Z2) x (Z2 x Z2), |G2| = 128, |L2| = 32, |S2| = 4, Clifford, weakStabilizer

abbrev DE_G2 := DE_D8 × (DE_Z2 × DE_Z2) × (DE_Z2 × DE_Z2)

def de_σ2 (g : DE_G2) : Equiv.Perm (Fin 8) :=
  de_flip (de_d8_flip g.1) (de_z2_flip g.2.1.2) (de_z2_flip g.2.2.2)

def de_φ2 (g : DE_G2) (j : Fin 8) : ZMod 4 :=
  (if de_bit0 j then de_d8_rot g.1 else 0) +
  (if de_bit1 j then de_z2_rot g.2.1.1 else 0) +
  (if de_bit2 j then de_z2_rot g.2.2.1 else 0)

def de_π2 (g : DE_G2) : Matrix (Fin 8) (Fin 8) ℂ :=
  de_monomial (de_σ2 g) (de_φ2 g)

lemma de_π2_mul (x y : DE_G2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ de_π2 x * de_π2 y = c • de_π2 (x * y) := by
  let c : ZMod 4 :=
    (if de_d8_flip y.1 then de_d8_rot x.1 else 0) +
    (if de_z2_flip y.2.1.2 then de_z2_rot x.2.1.1 else 0) +
    (if de_z2_flip y.2.2.2 then de_z2_rot x.2.2.1 else 0)
  refine ⟨de_phase c, de_phase_norm c, ?_⟩
  unfold de_π2
  rw [de_monomial_mul, de_monomial_smul]
  have hσ : de_σ2 x * de_σ2 y = de_σ2 (x * y) := by
    unfold de_σ2
    rw [de_flip_mul]
    change de_flip _ _ _ = de_flip (de_d8_flip (x.1 * y.1))
      (de_z2_flip (x.2.1.2 * y.2.1.2)) (de_z2_flip (x.2.2.2 * y.2.2.2))
    rw [de_d8_flip_mul, de_z2_flip_mul, de_z2_flip_mul]
  rw [hσ]
  congr 1
  funext j
  simp only [de_φ2, de_σ2, de_bit0_flip, de_bit1_flip, de_bit2_flip]
  have h0 := de_d8_phase_step x.1 y.1 (de_bit0 j)
  have h1 := de_z2_phase_step x.2.1.1 y.2.1.1 (de_z2_flip y.2.1.2) (de_bit1 j)
  have h2 := de_z2_phase_step x.2.2.1 y.2.2.1 (de_z2_flip y.2.2.2) (de_bit2 j)
  change _ = c + _
  dsimp only [c]
  linear_combination h0 + h1 + h2

lemma de_π2_faithful (x y : DE_G2) (h : ∃ c : ℂ, ‖c‖ = 1 ∧ de_π2 x = c • de_π2 y) : x = y := by
  rcases de_monomial_eq_smul_zmod (de_σ2 x) (de_σ2 y) (de_φ2 x) (de_φ2 y) h with ⟨hσ, hφ⟩
  rcases de_flip_inj hσ with ⟨hf0, hf1, hf2⟩
  have h0 : de_d8_rot x.1 = de_d8_rot y.1 := by
    have h4 := hφ 4
    simp [de_φ2, de_bit0, de_bit1, de_bit2] at h4
    exact sub_eq_zero.mp h4
  have h1 : de_z2_rot x.2.1.1 = de_z2_rot y.2.1.1 := by
    have h2 := hφ 2
    simp [de_φ2, de_bit0, de_bit1, de_bit2] at h2
    exact sub_eq_zero.mp h2
  have h2 : de_z2_rot x.2.2.1 = de_z2_rot y.2.2.1 := by
    have h1' := hφ 1
    simp [de_φ2, de_bit0, de_bit1, de_bit2] at h1'
    exact sub_eq_zero.mp h1'
  have ha : x.1 = y.1 := by
    cases hx : x.1 <;> cases hy : y.1 <;> simp [hx, hy, de_d8_flip, de_d8_rot] at hf0 h0 ⊢
    all_goals exact h0
  have hz1 : x.2.1.1 = y.2.1.1 := by
    apply Multiplicative.toAdd.injective
    rcases de_z2_cases x.2.1.1 with hx | hx <;> rcases de_z2_cases y.2.1.1 with hy | hy <;>
      simp [de_z2_rot, hx, hy] at h1 ⊢
    all_goals exact absurd h1 (by decide)
  have hx1 : x.2.1.2 = y.2.1.2 := by
    apply Multiplicative.toAdd.injective
    rcases de_z2_cases x.2.1.2 with hx | hx <;> rcases de_z2_cases y.2.1.2 with hy | hy <;>
      simp [de_z2_flip, hx, hy] at hf1 ⊢
  have hz2 : x.2.2.1 = y.2.2.1 := by
    apply Multiplicative.toAdd.injective
    rcases de_z2_cases x.2.2.1 with hx | hx <;> rcases de_z2_cases y.2.2.1 with hy | hy <;>
      simp [de_z2_rot, hx, hy] at h2 ⊢
    all_goals exact absurd h2 (by decide)
  have hx2 : x.2.2.2 = y.2.2.2 := by
    apply Multiplicative.toAdd.injective
    rcases de_z2_cases x.2.2.2 with hx | hx <;> rcases de_z2_cases y.2.2.2 with hy | hy <;>
      simp [de_z2_flip, hx, hy] at hf2 ⊢
  rcases x with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩; rcases y with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩
  simp only at ha hz1 hx1 hz2 hx2
  subst ha hz1 hx1 hz2 hx2; rfl

lemma de_π2_irred (Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8)))
    (hY : ∀ g : DE_G2, ∀ v ∈ Y, Matrix.toEuclideanLin (de_π2 g) v ∈ Y) :
    Y = ⊥ ∨ Y = ⊤ := by
  refine de_irred_fin8 ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have h := hY (DihedralGroup.r 0, (Multiplicative.ofAdd 1, 1), (1, 1)) v hv
    have heq : de_π2 (DihedralGroup.r 0, (Multiplicative.ofAdd 1, 1), (1, 1)) =
        de_monomial 1 (fun j => if de_bit1 j then 2 else 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    have h := hY (DihedralGroup.r 0, (1, 1), (Multiplicative.ofAdd 1, 1)) v hv
    have heq : de_π2 (DihedralGroup.r 0, (1, 1), (Multiplicative.ofAdd 1, 1)) =
        de_monomial 1 (fun j => if de_bit2 j then 2 else 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    refine ⟨de_φ2 (DihedralGroup.r 2, (1, 1), (1, 1)), ?_, ?_⟩
    · have h := hY (DihedralGroup.r 2, (1, 1), (1, 1)) v hv
      have hσ : de_σ2 (DihedralGroup.r 2, (1, 1), (1, 1)) = 1 := by
        ext i; fin_cases i <;> decide
      unfold de_π2 at h; rwa [hσ] at h
    · intro j; fin_cases j <;> decide
  · intro v hv
    have h := hY (DihedralGroup.sr 0, (1, 1), (1, 1)) v hv
    have heq : de_π2 (DihedralGroup.sr 0, (1, 1), (1, 1)) =
        de_monomial (de_flip true false false) (fun _ => 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    have h := hY (DihedralGroup.r 0, (1, Multiplicative.ofAdd 1), (1, 1)) v hv
    have heq : de_π2 (DihedralGroup.r 0, (1, Multiplicative.ofAdd 1), (1, 1)) =
        de_monomial (de_flip false true false) (fun _ => 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h
  · intro v hv
    have h := hY (DihedralGroup.r 0, (1, 1), (1, Multiplicative.ofAdd 1)) v hv
    have heq : de_π2 (DihedralGroup.r 0, (1, 1), (1, Multiplicative.ofAdd 1)) =
        de_monomial (de_flip false false true) (fun _ => 0) := by
      exact congrArg₂ de_monomial (by ext i; fin_cases i <;> decide) (by funext j; fin_cases j <;> decide)
    rwa [heq] at h

def de_I2 : Finset (Fin 8) := {0, 4}
def de_W2 : Submodule ℂ (EuclideanSpace ℂ (Fin 8)) := de_coordSub de_I2

lemma de_L2_mem (g : DE_G2) :
    (∀ v : EuclideanSpace ℂ (Fin 8),
      de_W2.starProjection (Matrix.toEuclideanLin (de_π2 g) v) =
      Matrix.toEuclideanLin (de_π2 g) (de_W2.starProjection v)) ↔
      de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false := by
  unfold de_W2 de_π2
  rw [de_monomial_mem_L_iff]
  constructor
  · intro h
    have h0 := (h 0).mp (by decide)
    unfold de_σ2 at h0
    cases h0' : de_d8_flip g.1 <;> cases h1' : de_z2_flip g.2.1.2 <;> cases h2' : de_z2_flip g.2.2.2 <;>
      simp [h0', h1', h2', de_I2, de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2] at h0 ⊢
  · rintro ⟨hf1, hf2⟩ j
    unfold de_σ2
    rw [hf1, hf2]
    fin_cases j <;> cases de_d8_flip g.1 <;> decide

lemma de_S2_mem (g : DE_G2) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
      de_W2.starProjection (Matrix.toEuclideanLin (de_π2 g) (de_W2.starProjection v)) =
      c • de_W2.starProjection v) ↔
      g.1 = DihedralGroup.r 0 ∧ de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false := by
  unfold de_W2 de_π2
  rw [de_monomial_mem_S_iff]
  constructor
  · rintro ⟨hfix, c, hc, hφ⟩
    have h0 : de_σ2 g 0 = 0 := hfix 0 (by decide)
    have hfl : de_d8_flip g.1 = false ∧ de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false := by
      unfold de_σ2 at h0
      cases h0' : de_d8_flip g.1 <;> cases h1' : de_z2_flip g.2.1.2 <;> cases h2' : de_z2_flip g.2.2.2 <;>
        simp [h0', h1', h2', de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2] at h0 ⊢
    have hφ0 := hφ 0 (by decide)
    have hφ4 := hφ 4 (by decide)
    have hph : de_phase (de_φ2 g 4) = de_phase (de_φ2 g 0) := by rw [hφ4, hφ0]
    have hrot : de_d8_rot g.1 = 0 := by
      have := de_phase_inj hph
      simpa [de_φ2, de_bit0, de_bit1, de_bit2] using this
    have ha : g.1 = DihedralGroup.r 0 := by
      cases hx : g.1 with
      | r k => simp [hx, de_d8_rot] at hrot; rw [hrot]
      | sr k => simp [hx, de_d8_flip] at hfl
    exact ⟨ha, hfl.2.1, hfl.2.2⟩
  · rintro ⟨ha, hf1, hf2⟩
    refine ⟨?_, 1, by simp, ?_⟩
    · intro j hj
      unfold de_σ2; rw [ha, hf1, hf2]
      fin_cases j <;> simp [de_I2] at hj <;> decide
    · intro j hj
      unfold de_φ2; rw [ha]
      fin_cases j <;> simp [de_I2] at hj <;> simp [de_d8_rot, de_bit0, de_bit1, de_bit2, de_phase_0]

def de_H2 : Subgroup DE_G2 where
  carrier := {g | de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false}
  one_mem' := by constructor <;> decide
  mul_mem' := fun {a b} ha hb => by
    change de_z2_flip (a.2.1.2 * b.2.1.2) = false ∧ de_z2_flip (a.2.2.2 * b.2.2.2) = false
    rw [de_z2_flip_mul, de_z2_flip_mul, ha.1, hb.1, ha.2, hb.2]; exact ⟨rfl, rfl⟩
  inv_mem' := fun {a} ha => by
    change de_z2_flip a.2.1.2⁻¹ = false ∧ de_z2_flip a.2.2.2⁻¹ = false
    constructor
    · rcases de_z2_cases a.2.1.2 with h | h <;> simp [de_z2_flip, h] at ha ⊢
    · rcases de_z2_cases a.2.2.2 with h | h <;> simp [de_z2_flip, h] at ha ⊢

def de_K2 : Subgroup DE_G2 where
  carrier := {g | g.1 = DihedralGroup.r 0 ∧ de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false}
  one_mem' := ⟨rfl, by decide, by decide⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨?_, ?_, ?_⟩
    · change a.1 * b.1 = DihedralGroup.r 0; rw [ha.1, hb.1]; decide
    · change de_z2_flip (a.2.1.2 * b.2.1.2) = false; rw [de_z2_flip_mul, ha.2.1, hb.2.1]; rfl
    · change de_z2_flip (a.2.2.2 * b.2.2.2) = false; rw [de_z2_flip_mul, ha.2.2, hb.2.2]; rfl
  inv_mem' := fun {a} ha => by
    refine ⟨?_, ?_, ?_⟩
    · change a.1⁻¹ = DihedralGroup.r 0; rw [ha.1]; decide
    · change de_z2_flip a.2.1.2⁻¹ = false
      rcases de_z2_cases a.2.1.2 with h | h <;> simp [de_z2_flip, h] at ha ⊢
    · change de_z2_flip a.2.2.2⁻¹ = false
      rcases de_z2_cases a.2.2.2 with h | h <;> simp [de_z2_flip, h] at ha ⊢

lemma de_H2_ncard : (de_H2 : Set DE_G2).ncard = 32 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e : (DE_D8 × DE_Z2 × DE_Z2) ≃ {g : DE_G2 // g ∈ (de_H2 : Set DE_G2)} :=
    { toFun := fun p => ⟨(p.1, (p.2.1, 1), (p.2.2, 1)), ⟨show de_z2_flip 1 = false by decide, show de_z2_flip 1 = false by decide⟩⟩
      invFun := fun g => (g.1.1, g.1.2.1.1, g.1.2.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨a, ⟨z1, x1⟩, ⟨z2, x2⟩⟩, hx1, hx2⟩ => by
        apply Subtype.ext
        have h1 : x1 = 1 := de_z2_flip_eq_false hx1
        have h2 : x2 = 1 := de_z2_flip_eq_false hx2
        subst h1 h2; rfl }
  rw [← Fintype.card_congr e]
  simp [Fintype.card_prod, ZMod.card, DihedralGroup.card, Fintype.card_multiplicative]

lemma de_S2_ncard :
    ({g : DE_G2 | g.1 = DihedralGroup.r 0 ∧ de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false}).ncard = 4 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e : (DE_Z2 × DE_Z2) ≃ {g : DE_G2 // g ∈ ({g : DE_G2 | g.1 = DihedralGroup.r 0 ∧ de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false})} :=
    { toFun := fun p => ⟨(DihedralGroup.r 0, (p.1, 1), (p.2, 1)), ⟨rfl, show de_z2_flip 1 = false by decide, show de_z2_flip 1 = false by decide⟩⟩
      invFun := fun g => (g.1.2.1.1, g.1.2.2.1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨a, ⟨z1, x1⟩, ⟨z2, x2⟩⟩, ha, hx1, hx2⟩ => by
        apply Subtype.ext
        have h1 : x1 = 1 := de_z2_flip_eq_false hx1
        have h2 : x2 = 1 := de_z2_flip_eq_false hx2
        subst h1 h2; exact Prod.ext ha.symm rfl }
  rw [← Fintype.card_congr e]
  simp [Fintype.card_prod, ZMod.card, Fintype.card_multiplicative]

lemma de_G2_card : Fintype.card DE_G2 = 128 := by
  simp [Fintype.card_prod, ZMod.card, DihedralGroup.card, Fintype.card_multiplicative]

lemma de_clifford2 :
    de_W2 ≠ ⊥ ∧
    ∃ H : Subgroup DE_G2,
      (∀ g ∈ (H : Set DE_G2), ∀ v ∈ de_W2, Matrix.toEuclideanLin (de_π2 g) v ∈ de_W2) ∧
      (∀ Y : Submodule ℂ (EuclideanSpace ℂ (Fin 8)), Y ≤ de_W2 →
        (∀ g ∈ (H : Set DE_G2), ∀ v ∈ Y, Matrix.toEuclideanLin (de_π2 g) v ∈ Y) →
        Y = ⊥ ∨ Y = de_W2) ∧
      8 * (H : Set DE_G2).ncard = Fintype.card DE_G2 * Module.finrank ℂ de_W2 := by
  refine ⟨?_, de_H2, ?_, ?_, ?_⟩
  · intro h
    have h0 : de_stdBasis 0 ∈ de_W2 := de_stdBasis_mem_coordSub (by decide)
    rw [h, Submodule.mem_bot] at h0
    exact de_stdBasis_ne_zero 0 h0
  · intro g hg v hv
    have hL := (de_L2_mem g).mpr hg
    have hv' : de_W2.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
    have h1 := hL v
    rw [hv'] at h1
    rw [← h1]
    exact Submodule.starProjection_apply_mem de_W2 _
  · intro Y hY hYinv
    refine de_irred_two (a := 0) (b := 4) (by decide) hY
      (de_π2 (DihedralGroup.r 2, (1, 1), (1, 1)))
      (de_π2 (DihedralGroup.sr 0, (1, 1), (1, 1)))
      (hYinv _ ⟨by decide, by decide⟩) (hYinv _ ⟨by decide, by decide⟩) ?_ ?_ ?_ ?_ ?_
    · intro v _; unfold de_π2; rw [de_monomial_toEuclideanLin]
      have hσ : (de_σ2 (DihedralGroup.r 2, (1, 1), (1, 1))).symm 0 = 0 := by decide
      rw [hσ]; simp [de_φ2, de_bit0, de_bit1, de_bit2, de_phase_0]
    · intro v _; unfold de_π2; rw [de_monomial_toEuclideanLin]
      have hσ : (de_σ2 (DihedralGroup.r 2, (1, 1), (1, 1))).symm 4 = 4 := by decide
      rw [hσ]; simp [de_φ2, de_d8_rot, de_bit0, de_bit1, de_bit2, de_phase_2]
    · intro v hv i hi0 hi4; unfold de_π2; rw [de_monomial_toEuclideanLin]
      have hσ : (de_σ2 (DihedralGroup.r 2, (1, 1), (1, 1))).symm i = i := by
        fin_cases i <;> decide
      rw [hσ, hv i (by simp [hi0, hi4]), mul_zero]
    · ext i; unfold de_π2; rw [de_monomial_toEuclideanLin, de_stdBasis_apply, de_stdBasis_apply]
      fin_cases i <;> simp [de_σ2, de_φ2, de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2,
        de_z2_flip, de_z2_rot, de_d8_flip, de_d8_rot, de_phase_0]
    · ext i; unfold de_π2; rw [de_monomial_toEuclideanLin, de_stdBasis_apply, de_stdBasis_apply]
      fin_cases i <;> simp [de_σ2, de_φ2, de_flip, de_mkFin8, de_bit0, de_bit1, de_bit2,
        de_z2_flip, de_z2_rot, de_d8_flip, de_d8_rot, de_phase_0]
  · rw [de_H2_ncard, de_G2_card]
    unfold de_W2
    rw [de_coordSub_finrank]
    decide

lemma de_weakStab2 :
    de_W2 ≠ ⊥ ∧ ∃ (H : Subgroup DE_G2) (f : H → ℂ),
      (∀ h, ‖f h‖ = 1) ∧
      ∀ v : EuclideanSpace ℂ (Fin 8), v ∈ de_W2 ↔
        ∀ h : H, Matrix.toEuclideanLin (de_π2 (h : DE_G2)) v = f h • v := by
  refine ⟨de_clifford2.1, de_K2, fun _ => 1, fun _ => by simp, fun v => ?_⟩
  constructor
  · intro hv h
    rw [one_smul]
    rcases h.2 with ⟨ha, hf1, hf2⟩
    ext i
    unfold de_π2
    rw [de_monomial_toEuclideanLin]
    have hσ : de_σ2 (h : DE_G2) = 1 := by
      ext j; unfold de_σ2; rw [ha, hf1, hf2]; fin_cases j <;> decide
    rw [hσ, show (1 : Equiv.Perm (Fin 8)).symm i = i from rfl]
    by_cases hi : i ∈ de_I2
    · unfold de_φ2; rw [ha]
      fin_cases i <;> simp [de_I2] at hi <;>
        simp [de_d8_rot, de_bit0, de_bit1, de_bit2, de_phase_0]
    · rw [hv i hi, mul_zero]
  · intro hall i hi
    have hneg : ∀ z : ℂ, -z = z → z = 0 := fun z hz => by
      have h2z : (2 : ℂ) * z = 0 := by linear_combination -hz
      exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
    have h1 := hall ⟨(DihedralGroup.r 0, (Multiplicative.ofAdd 1, 1), (1, 1)), ⟨rfl, by decide, by decide⟩⟩
    have h2 := hall ⟨(DihedralGroup.r 0, (1, 1), (Multiplicative.ofAdd 1, 1)), ⟨rfl, by decide, by decide⟩⟩
    have h1i := congr_arg (fun w : EuclideanSpace ℂ (Fin 8) => w i) h1
    have h2i := congr_arg (fun w : EuclideanSpace ℂ (Fin 8) => w i) h2
    unfold de_π2 at h1i h2i
    have hσ1 : de_σ2 (DihedralGroup.r 0, (Multiplicative.ofAdd 1, 1), (1, 1)) = 1 := by
      ext j; fin_cases j <;> decide
    have hσ2 : de_σ2 (DihedralGroup.r 0, (1, 1), (Multiplicative.ofAdd 1, 1)) = 1 := by
      ext j; fin_cases j <;> decide
    rw [de_monomial_toEuclideanLin, one_smul] at h1i h2i
    change de_phase (de_φ2 _ ((de_σ2 _).symm i)) * v ((de_σ2 _).symm i) = v i at h1i h2i
    rw [hσ1] at h1i
    rw [hσ2] at h2i
    rw [show (1 : Equiv.Perm (Fin 8)).symm i = i from rfl] at h1i h2i
    fin_cases i <;> simp [de_I2] at hi
    all_goals
      simp [de_φ2, de_bit0, de_bit1, de_bit2, de_z2_rot, de_d8_rot, de_phase_0, de_phase_2] at h1i h2i
      first
      | exact hneg _ h1i
      | exact hneg _ h2i

-- Part 5: Main disproof theorem

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨decides, hdec⟩
  have h1 := hdec 8 DE_G1 de_π1 de_W1 (by omega)
    ⟨fun g => de_monomial_unitary _ _, de_π1_mul, de_π1_faithful, fun Y hY => de_π1_irred Y (fun g => hY g trivial)⟩
    de_clifford1
  have h2 := hdec 8 DE_G2 de_π2 de_W2 (by omega)
    ⟨fun g => de_monomial_unitary _ _, de_π2_mul, de_π2_faithful, fun Y hY => de_π2_irred Y (fun g => hY g trivial)⟩
    de_clifford2
  have hL1 : ({g : DE_G1 | ∀ v : EuclideanSpace ℂ (Fin 8),
      de_W1.starProjection (Matrix.toEuclideanLin (de_π1 g) v) =
      Matrix.toEuclideanLin (de_π1 g) (de_W1.starProjection v)}).ncard = 32 := by
    have heq : ({g : DE_G1 | ∀ v : EuclideanSpace ℂ (Fin 8),
        de_W1.starProjection (Matrix.toEuclideanLin (de_π1 g) v) =
        Matrix.toEuclideanLin (de_π1 g) (de_W1.starProjection v)}) = (de_H1 : Set DE_G1) := by
      ext g; exact de_L1_mem g
    rw [heq, de_H1_ncard]
  have hS1 : ({g : DE_G1 | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
      de_W1.starProjection (Matrix.toEuclideanLin (de_π1 g) (de_W1.starProjection v)) =
      c • de_W1.starProjection v}).ncard = 4 := by
    have heq : ({g : DE_G1 | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
        de_W1.starProjection (Matrix.toEuclideanLin (de_π1 g) (de_W1.starProjection v)) =
        c • de_W1.starProjection v}) =
        {g : DE_G1 | g.1.1 = DihedralGroup.r 0 ∧ de_z2_flip g.1.2 = false ∧ de_d8_flip g.2 = false} := by
      ext g; exact de_S1_mem g
    rw [heq, de_S1_ncard]
  have hL2 : ({g : DE_G2 | ∀ v : EuclideanSpace ℂ (Fin 8),
      de_W2.starProjection (Matrix.toEuclideanLin (de_π2 g) v) =
      Matrix.toEuclideanLin (de_π2 g) (de_W2.starProjection v)}).ncard = 32 := by
    have heq : ({g : DE_G2 | ∀ v : EuclideanSpace ℂ (Fin 8),
        de_W2.starProjection (Matrix.toEuclideanLin (de_π2 g) v) =
        Matrix.toEuclideanLin (de_π2 g) (de_W2.starProjection v)}) = (de_H2 : Set DE_G2) := by
      ext g; exact de_L2_mem g
    rw [heq, de_H2_ncard]
  have hS2 : ({g : DE_G2 | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
      de_W2.starProjection (Matrix.toEuclideanLin (de_π2 g) (de_W2.starProjection v)) =
      c • de_W2.starProjection v}).ncard = 4 := by
    have heq : ({g : DE_G2 | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : EuclideanSpace ℂ (Fin 8),
        de_W2.starProjection (Matrix.toEuclideanLin (de_π2 g) (de_W2.starProjection v)) =
        c • de_W2.starProjection v}) =
        {g : DE_G2 | g.1 = DihedralGroup.r 0 ∧ de_z2_flip g.2.1.2 = false ∧ de_z2_flip g.2.2.2 = false} := by
      ext g; exact de_S2_mem g
    rw [heq, de_S2_ncard]
  rw [hL1, hS1, de_G1_card] at h1
  rw [hL2, hS2, de_G2_card] at h2
  exact de_not_weakStab1 (h1.mp (h2.mpr de_weakStab2))
