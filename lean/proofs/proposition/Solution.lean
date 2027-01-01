import Target
open PowerSeries Finset

lemma geom_mul (s : ℤ) (k : ℕ) (hk : 0 < k) : tripodGeometric s k * (1 - C s * X ^ k) = 1 := by
  ext t
  rw [mul_sub, mul_one, map_sub]
  simp only [tripodGeometric, coeff_mk]
  have hmul : coeff t (mk (fun t => if k ∣ t then s ^ (t / k) else 0) * (C s * X ^ k))
      = if k ≤ t then (if k ∣ (t - k) then s ^ ((t - k) / k) else 0) * s else 0 := by
    rw [mul_comm (C s) (X ^ k), ← mul_assoc, coeff_mul_C, coeff_mul_X_pow']
    by_cases h : k ≤ t
    · rw [ite_eq_left h, coeff_mk, ite_eq_left h]
    · rw [ite_eq_right h, zero_mul, ite_eq_right h]
  rw [hmul]
  by_cases ht : t = 0
  · subst ht
    rw [coeff_one, ite_eq_left rfl, ite_eq_left (dvd_zero k), Nat.zero_div, pow_zero,
      ite_eq_right (by omega), sub_zero]
  · rw [coeff_one, ite_eq_right ht]
    by_cases hkt : k ∣ t
    · rw [ite_eq_left hkt]
      have hle : k ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hkt
      rw [ite_eq_left hle]
      have hdvd : k ∣ (t - k) := Nat.dvd_sub hkt dvd_rfl
      rw [ite_eq_left hdvd]
      obtain ⟨q, hq⟩ := hkt
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hq; omega
        · exact h
      have e1 : t / k = q := by rw [hq, Nat.mul_div_cancel_left _ hk]
      have e2 : (t - k) / k = q - 1 := by
        rw [hq, show k * q - k = k * (q - 1) by rw [Nat.mul_sub, mul_one]]
        rw [Nat.mul_div_cancel_left _ hk]
      rw [e1, e2, ← pow_succ, Nat.sub_add_cancel hq1, sub_self]
    · rw [ite_eq_right hkt]
      by_cases hle : k ≤ t
      · rw [ite_eq_left hle]
        have : ¬ k ∣ (t - k) := by
          intro h
          apply hkt
          have := Nat.dvd_add h (dvd_refl k)
          rwa [Nat.sub_add_cancel hle] at this
        rw [ite_eq_right this, zero_mul, sub_zero]
      · rw [ite_eq_right hle, sub_zero]

lemma geom_one (k : ℕ) (hk : 0 < k) : tripodGeometric 1 k * (1 - X ^ k) = 1 := by
  have := geom_mul 1 k hk
  simpa using this

lemma geom_neg (k : ℕ) (hk : 0 < k) : tripodGeometric (-1) k * (1 + X ^ k) = 1 := by
  have := geom_mul (-1) k hk
  simpa [sub_neg_eq_add] using this

lemma geom_pair (k : ℕ) (hk : 0 < k) : tripodGeometric 1 k * tripodGeometric (-1) k = tripodGeometric 1 (2 * k) := by
  have h1 := geom_one k hk
  have h2 := geom_neg k hk
  have h3 := geom_one (2 * k) (by omega)
  have hfac : ((1 : PowerSeries ℤ) - X ^ k) * (1 + X ^ k) = 1 - X ^ (2 * k) := by
    rw [two_mul, pow_add]; ring
  have key : tripodGeometric 1 k * tripodGeometric (-1) k * (1 - X ^ (2 * k)) = 1 := by
    rw [← hfac]
    calc tripodGeometric 1 k * tripodGeometric (-1) k * ((1 - X ^ k) * (1 + X ^ k))
        = (tripodGeometric 1 k * (1 - X ^ k)) * (tripodGeometric (-1) k * (1 + X ^ k)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  calc tripodGeometric 1 k * tripodGeometric (-1) k
      = tripodGeometric 1 k * tripodGeometric (-1) k * (tripodGeometric 1 (2 * k) * (1 - X ^ (2 * k))) := by
        rw [h3, mul_one]
    _ = (tripodGeometric 1 k * tripodGeometric (-1) k * (1 - X ^ (2 * k))) * tripodGeometric 1 (2 * k) := by ring
    _ = tripodGeometric 1 (2 * k) := by rw [key, one_mul]



def Agree (D : ℕ) (f g : PowerSeries ℤ) : Prop := ∀ t ≤ D, coeff t f = coeff t g

lemma Agree.refl (D : ℕ) (f : PowerSeries ℤ) : Agree D f f := fun _ _ => rfl
lemma Agree.symm {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) : Agree D g f := fun t ht => (h t ht).symm
lemma Agree.trans {D : ℕ} {f g h : PowerSeries ℤ} (h1 : Agree D f g) (h2 : Agree D g h) : Agree D f h :=
  fun t ht => (h1 t ht).trans (h2 t ht)

lemma Agree.mul_right {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) (k : PowerSeries ℤ) :
    Agree D (f * k) (g * k) := by
  intro t ht
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = t := Finset.mem_antidiagonal.mp hp
  rw [h p.1 (by omega)]

lemma Agree.mul_left {D : ℕ} {f g : PowerSeries ℤ} (h : Agree D f g) (k : PowerSeries ℤ) :
    Agree D (k * f) (k * g) := by
  rw [mul_comm k f, mul_comm k g]; exact h.mul_right k

lemma Agree.mul {D : ℕ} {f g f' g' : PowerSeries ℤ} (h : Agree D f g) (h' : Agree D f' g') :
    Agree D (f * f') (g * g') :=
  (h.mul_right f').trans (h'.mul_left g)

lemma Agree.sum {D : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, Agree D (f i) (g i)) : Agree D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro t ht
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi t ht

lemma Agree.prod {D : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, Agree D (f i) (g i)) : Agree D (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Agree.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Agree.mono {D D' : ℕ} {f g : PowerSeries ℤ} (h : Agree D' f g) (hD : D ≤ D') : Agree D f g :=
  fun t ht => h t (le_trans ht hD)

lemma geom_high (s : ℤ) (k D : ℕ) (hk : D < k) : Agree D (tripodGeometric s k) 1 := by
  intro t ht
  simp only [tripodGeometric, coeff_mk]
  by_cases ht0 : t = 0
  · subst ht0
    rw [ite_eq_left (dvd_zero k), Nat.zero_div, pow_zero, coeff_one, ite_eq_left rfl]
  · have hnd : ¬ k ∣ t := by
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
      omega
    rw [ite_eq_right hnd, coeff_one, ite_eq_right ht0]

lemma pow_high (k D : ℕ) (hk : D < k) : Agree D ((X : PowerSeries ℤ) ^ k) 0 := by
  intro t ht
  rw [coeff_X_pow, ite_eq_right (by omega), map_zero]


lemma prod_range_add' {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∏ j ∈ range (a + b), f j = (∏ j ∈ range a, f j) * ∏ j ∈ range b, f (a + j) := by
  rw [Finset.prod_range_add]

noncomputable def E2 (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, tripodGeometric 1 (2 * (j + 1))
noncomputable def EN (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, tripodGeometric (-1) (2 * (j + 1))
noncomputable def Q2 (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, (1 - (X : PowerSeries ℤ) ^ (2 * (j + 1)))
noncomputable def TO (r L : ℕ) : PowerSeries ℤ := ∏ j ∈ range L, tripodGeometric 1 (r + 2 * j)
noncomputable def UO (r L : ℕ) : PowerSeries ℤ := ∏ j ∈ range L, (1 - (X : PowerSeries ℤ) ^ (r + 2 * j))
noncomputable def BE (m n : ℕ) : PowerSeries ℤ := ∏ i ∈ range n, (1 - (X : PowerSeries ℤ) ^ (2 * m + 1 + 2 * i))
noncomputable def UE (m n : ℕ) : PowerSeries ℤ := X ^ (2 * n) * E2 n * BE m n
noncomputable def PSE (m M : ℕ) : PowerSeries ℤ := ∑ n ∈ range (M + 1), UE m n
noncomputable def RRE (m M : ℕ) : PowerSeries ℤ := (∏ j ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) * E2 M

lemma E2_succ (k : ℕ) : E2 (k + 1) = E2 k * tripodGeometric 1 (2 * (k + 1)) := by
  unfold E2; rw [Finset.prod_range_succ]

lemma E2_mul_Q2 (k : ℕ) : E2 k * Q2 k = 1 := by
  unfold E2 Q2
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => geom_one (2 * (j + 1)) (by omega)

lemma qbinom_even (m M : ℕ) : PSE m M = RRE m M := by
  induction M with
  | zero => simp [PSE, RRE, UE, E2, BE]
  | succ M ih =>
    have hP : E2 (M + 1) * (1 - X ^ (2 * (M + 1))) = E2 M := by
      calc E2 (M + 1) * (1 - X ^ (2 * (M + 1))) = E2 M * (tripodGeometric 1 (2 * (M + 1)) * (1 - X ^ (2 * (M + 1)))) := by
            rw [E2_succ]; ring
        _ = E2 M := by rw [geom_one (2 * (M + 1)) (by omega), mul_one]
    have hU : UE m (M + 1) * (1 - X ^ (2 * (M + 1))) = X ^ (2 * (M + 1)) * E2 M * BE m (M + 1) := by
      unfold UE
      calc X ^ (2 * (M + 1)) * E2 (M + 1) * BE m (M + 1) * (1 - X ^ (2 * (M + 1)))
          = X ^ (2 * (M + 1)) * (E2 (M + 1) * (1 - X ^ (2 * (M + 1)))) * BE m (M + 1) := by ring
        _ = _ := by rw [hP]
    have hB : BE m (M + 1) = (1 - X ^ (2 * m + 1)) * ∏ j ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j)) := by
      unfold BE
      rw [Finset.prod_range_succ']
      have : (∏ i ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 1 + 2 * (i + 1)))) =
          ∏ j ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        omega
      rw [this]
      simp only [Nat.mul_zero, Nat.add_zero]
      ring
    have hRsucc : RRE m (M + 1) * (1 - X ^ (2 * (M + 1))) =
        (∏ j ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) * (1 - X ^ (2 * m + 3 + 2 * M)) * E2 M := by
      unfold RRE
      rw [Finset.prod_range_succ]
      calc (∏ j ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) * (1 - X ^ (2 * m + 3 + 2 * M)) * E2 (M + 1) * (1 - X ^ (2 * (M + 1)))
          = (∏ j ∈ range M, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) * (1 - X ^ (2 * m + 3 + 2 * M)) * (E2 (M + 1) * (1 - X ^ (2 * (M + 1)))) := by ring
        _ = _ := by rw [hP]
    have hPS : PSE m (M + 1) = PSE m M + UE m (M + 1) := by
      unfold PSE; rw [Finset.sum_range_succ]
    have key : PSE m (M + 1) * (1 - X ^ (2 * (M + 1))) = RRE m (M + 1) * (1 - X ^ (2 * (M + 1))) := by
      rw [hPS, add_mul, ih, hU, hRsucc, hB]
      unfold RRE
      ring
    have hunit : (1 - (X : PowerSeries ℤ) ^ (2 * (M + 1))) * tripodGeometric 1 (2 * (M + 1)) = 1 := by
      rw [mul_comm]; exact geom_one (2 * (M + 1)) (by omega)
    calc PSE m (M + 1) = PSE m (M + 1) * ((1 - X ^ (2 * (M + 1))) * tripodGeometric 1 (2 * (M + 1))) := by rw [hunit, mul_one]
      _ = (PSE m (M + 1) * (1 - X ^ (2 * (M + 1)))) * tripodGeometric 1 (2 * (M + 1)) := by ring
      _ = (RRE m (M + 1) * (1 - X ^ (2 * (M + 1)))) * tripodGeometric 1 (2 * (M + 1)) := by rw [key]
      _ = RRE m (M + 1) * ((1 - X ^ (2 * (M + 1))) * tripodGeometric 1 (2 * (M + 1))) := by ring
      _ = RRE m (M + 1) := by rw [hunit, mul_one]

noncomputable def GP (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, tripodGeometric 1 (2 * j + 1)
noncomputable def OD (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, (1 - (X : PowerSeries ℤ) ^ (2 * j + 1))

lemma GP_mul_OD (k : ℕ) : GP k * OD k = 1 := by
  unfold GP OD
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => geom_one (2 * j + 1) (by omega)

lemma TO1_eq_GP (L : ℕ) : TO 1 L = GP L := by
  unfold TO GP
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

lemma GP_split (r L : ℕ) : GP (r + L) = GP r * TO (2 * r + 1) L := by
  unfold GP TO
  rw [prod_range_add']
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  omega

lemma TO_eq_OD_mul (r L : ℕ) : TO (2 * r + 1) L = OD r * TO 1 (r + L) := by
  have hs := GP_split r L
  rw [TO1_eq_GP]
  calc TO (2 * r + 1) L = (OD r * GP r) * TO (2 * r + 1) L := by rw [mul_comm (OD r) (GP r), GP_mul_OD, one_mul]
    _ = OD r * (GP r * TO (2 * r + 1) L) := by ring
    _ = OD r * GP (r + L) := by rw [← hs]

lemma TO_agree_extend (s L L' D : ℕ) (hL : D < L) (hLL : L ≤ L') : Agree D (TO s L') (TO s L) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hLL
  rw [hb]
  unfold TO
  rw [prod_range_add']
  have hone : Agree D (∏ j ∈ range b, tripodGeometric 1 (s + 2 * (L + j))) (∏ j ∈ range b, (1 : PowerSeries ℤ)) := by
    apply Agree.prod
    intro j _
    apply geom_high
    omega
  have := Agree.mul_left (k := ∏ j ∈ range L, tripodGeometric 1 (s + 2 * j)) (by simpa using hone)
  simpa using this

lemma TO_trunc_eq (r D : ℕ) : Agree D (TO (2 * r + 1) (D + 1)) (OD r * TO 1 (D + 1)) := by
  rw [TO_eq_OD_mul]
  apply Agree.mul_left
  exact TO_agree_extend 1 (D + 1) (r + (D + 1)) D (by omega) (by omega)

lemma OD_add (a b : ℕ) : OD (a + b) = OD a * ∏ j ∈ range b, (1 - (X : PowerSeries ℤ) ^ (2 * (a + j) + 1)) := by
  unfold OD
  rw [prod_range_add']

lemma OD_eq_mul_BE (m n : ℕ) : OD (m + n) = OD m * BE m n := by
  rw [OD_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  omega

lemma minus_high (e D : ℕ) (h : D < e) : Agree D ((1 : PowerSeries ℤ) - X ^ e) 1 := by
  intro t ht
  rw [map_sub, coeff_one]
  have : coeff t ((X : PowerSeries ℤ) ^ e) = 0 := by rw [coeff_X_pow, ite_eq_right (by omega)]
  rw [this, sub_zero]

lemma UO_agree_short (r L L' D : ℕ) (hL : ∀ j, L ≤ j → D < r + 2 * j) (hLL : L ≤ L') :
    Agree D (UO r L') (UO r L) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hLL
  rw [hb]
  unfold UO
  rw [prod_range_add']
  have hone : Agree D (∏ j ∈ range b, ((1 : PowerSeries ℤ) - X ^ (r + 2 * (L + j)))) (∏ j ∈ range b, (1 : PowerSeries ℤ)) := by
    apply Agree.prod
    intro j _
    exact minus_high _ _ (hL _ (by omega))
  have := Agree.mul_left (k := ∏ j ∈ range L, ((1 : PowerSeries ℤ) - X ^ (r + 2 * j))) (by simpa using hone)
  simpa using this

lemma E2_agree_inf (D : ℕ) : Agree D (E2 D) (E2 (D + 1)) := by
  unfold E2
  rw [Finset.prod_range_succ]
  have hh : Agree D (tripodGeometric 1 (2 * (D + 1))) 1 := geom_high 1 _ _ (by omega)
  have := Agree.mul_left (k := ∏ j ∈ range D, tripodGeometric 1 (2 * (j + 1))) hh
  simpa using this.symm

lemma RRE_agree (m D : ℕ) : Agree D (RRE m D) (UO (2 * m + 3) (D + 1) * E2 (D + 1)) := by
  unfold RRE UO
  have h1 : Agree D (∏ j ∈ range D, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j)))
      (∏ j ∈ range (D + 1), (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) := by
    rw [Finset.prod_range_succ]
    have hh : Agree D ((1 : PowerSeries ℤ) - X ^ (2 * m + 3 + 2 * D)) 1 := minus_high _ _ (by omega)
    have := Agree.mul_left (k := ∏ j ∈ range D, (1 - (X : PowerSeries ℤ) ^ (2 * m + 3 + 2 * j))) hh
    simpa using this.symm
  exact h1.mul (E2_agree_inf D)

noncomputable def SA (a : ℤ) (m : ℕ) : PowerSeries ℤ := ∏ j ∈ range m, tripodGeometric a (2 * (j + 1))

lemma inner_sum_even (a : ℤ) (m D : ℕ) :
    Agree D (∑ n ∈ range (D + 1), (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1))
      (X ^ (2 * m) * SA a m * OD m * TO 1 (D + 1) * PSE m D) := by
  have hterm : ∀ n ∈ range (D + 1),
      Agree D ((X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1))
        (X ^ (2 * m) * SA a m * OD m * TO 1 (D + 1) * UE m n) := by
    intro n _
    have ht := TO_trunc_eq (m + n) D
    have h1 := Agree.mul_left (k := (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n) ht
    refine h1.trans ?_
    rw [OD_eq_mul_BE]
    unfold UE
    rw [pow_add]
    intro t ht
    congr 1
    ring
  refine (Agree.sum _ hterm).trans ?_
  rw [← Finset.mul_sum]
  exact Agree.refl _ _

lemma TO1_mul_OD (L : ℕ) : TO 1 L * OD L = 1 := by
  rw [TO1_eq_GP]; exact GP_mul_OD L

lemma OD_succ (k : ℕ) : OD (k + 1) = OD k * (1 - X ^ (2 * k + 1)) := by
  unfold OD; rw [Finset.prod_range_succ]

lemma cancel_odd (m D : ℕ) (hm : m ≤ D) :
    Agree D (OD m * TO 1 (D + 1) * UO (2 * m + 3) (D + 1)) (tripodGeometric 1 (2 * m + 1)) := by
  have hsplit : OD (D + 1) = OD (m + 1) * UO (2 * m + 3) (D - m) := by
    have hd : D + 1 = (m + 1) + (D - m) := by omega
    conv_lhs => rw [hd]
    rw [OD_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    omega
  have hU : Agree D (UO (2 * m + 3) (D + 1)) (UO (2 * m + 3) (D - m)) := by
    apply UO_agree_short
    · intro j hj
      omega
    · omega
  have h1 : TO 1 (D + 1) * (OD m * (1 - X ^ (2 * m + 1)) * UO (2 * m + 3) (D - m)) = 1 := by
    have := TO1_mul_OD (D + 1)
    rw [hsplit, OD_succ] at this
    exact this
  have hpos := geom_one (2 * m + 1) (by omega)
  have hmain : OD m * TO 1 (D + 1) * UO (2 * m + 3) (D - m) = tripodGeometric 1 (2 * m + 1) := by
    calc OD m * TO 1 (D + 1) * UO (2 * m + 3) (D - m)
        = OD m * TO 1 (D + 1) * UO (2 * m + 3) (D - m) * (tripodGeometric 1 (2 * m + 1) * (1 - X ^ (2 * m + 1))) := by
          rw [hpos, mul_one]
      _ = (TO 1 (D + 1) * (OD m * (1 - X ^ (2 * m + 1)) * UO (2 * m + 3) (D - m))) * tripodGeometric 1 (2 * m + 1) := by ring
      _ = tripodGeometric 1 (2 * m + 1) := by rw [h1, one_mul]
  have := Agree.mul_left (k := OD m * TO 1 (D + 1)) hU
  rw [hmain] at this
  exact this

lemma inner_eval (a : ℤ) (m D : ℕ) (hm : m ≤ D) :
    Agree D (∑ n ∈ range (D + 1), (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1))
      ((X : PowerSeries ℤ) ^ (2 * m) * SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) := by
  refine (inner_sum_even a m D).trans ?_
  rw [qbinom_even]
  have hRR := RRE_agree m D
  have h1 := Agree.mul_left (k := (X : PowerSeries ℤ) ^ (2 * m) * SA a m * OD m * TO 1 (D + 1)) hRR
  refine h1.trans ?_
  have hc := cancel_odd m D hm
  have eq1 : (X : PowerSeries ℤ) ^ (2 * m) * SA a m * OD m * TO 1 (D + 1) * (UO (2 * m + 3) (D + 1) * E2 (D + 1))
      = (X ^ (2 * m) * SA a m) * (OD m * TO 1 (D + 1) * UO (2 * m + 3) (D + 1)) * E2 (D + 1) := by ring
  rw [eq1]
  have h2 := Agree.mul (Agree.mul_left (k := (X : PowerSeries ℤ) ^ (2 * m) * SA a m) hc) (Agree.refl D (E2 (D + 1)))
  refine h2.trans ?_
  intro t ht
  congr 1

def CoeffNN (f : PowerSeries ℤ) : Prop := ∀ t, 0 ≤ coeff t f

lemma nonneg_one : CoeffNN (1 : PowerSeries ℤ) := by
  intro t
  rw [coeff_one]
  split_ifs <;> omega

lemma nonneg_mul {f g : PowerSeries ℤ} (hf : CoeffNN f) (hg : CoeffNN g) : CoeffNN (f * g) := by
  intro t
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

lemma nonneg_sum {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℤ} (h : ∀ i ∈ s, CoeffNN (f i)) :
    CoeffNN (∑ i ∈ s, f i) := by
  intro t
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => h i hi t

lemma nonneg_prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℤ} (h : ∀ i ∈ s, CoeffNN (f i)) :
    CoeffNN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonneg_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonneg_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma nonneg_Xpow (k : ℕ) : CoeffNN ((X : PowerSeries ℤ) ^ k) := by
  intro t
  rw [coeff_X_pow]
  split_ifs <;> omega

lemma nonneg_geom_one (k : ℕ) : CoeffNN (tripodGeometric 1 k) := by
  intro t
  simp only [tripodGeometric, coeff_mk]
  split_ifs <;> simp

lemma nonneg_E2 (k : ℕ) : CoeffNN (E2 k) := by
  unfold E2
  exact nonneg_prod _ fun j _ => nonneg_geom_one _

lemma geom_coeff_zero (s : ℤ) (k : ℕ) : coeff 0 (tripodGeometric s k) = 1 := by
  simp [tripodGeometric, coeff_mk]

lemma prod_coeff_zero {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, coeff 0 (f i) = 1) : coeff 0 (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul]
    have : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := by decide
    rw [this]
    simp [h a (Finset.mem_insert_self a s), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma E2_coeff_zero (k : ℕ) : coeff 0 (E2 k) = 1 := by
  unfold E2
  exact prod_coeff_zero _ fun j _ => geom_coeff_zero _ _

noncomputable def E4 (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, tripodGeometric 1 (4 * (j + 1))

lemma EN_mul_E2 (m : ℕ) : EN m * E2 m = E4 m := by
  unfold EN E2 E4
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have := geom_pair (2 * (j + 1)) (by omega)
  rw [mul_comm]
  rw [this]
  congr 1
  omega

lemma E2_split (m L : ℕ) : E2 (m + L) = E2 m * ∏ j ∈ range L, tripodGeometric 1 (2 * (m + j + 1)) := by
  unfold E2
  rw [prod_range_add']

lemma E2_agree_split (m D : ℕ) : Agree D (E2 (D + 1)) (E2 m * ∏ j ∈ range (D + 1), tripodGeometric 1 (2 * (m + j + 1))) := by
  have hs := E2_split m (D + 1)
  have hext : Agree D (E2 (m + (D + 1))) (E2 (D + 1)) := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show D + 1 ≤ m + (D + 1) by omega)
    -- E2 (m+D+1) = E2 (D+1) * extra high
    unfold E2
    rw [hb, prod_range_add']
    have hone : Agree D (∏ j ∈ range b, tripodGeometric 1 (2 * ((D + 1) + j + 1))) (∏ j ∈ range b, (1 : PowerSeries ℤ)) := by
      apply Agree.prod
      intro j _
      apply geom_high
      omega
    have := Agree.mul_left (k := ∏ j ∈ range (D + 1), tripodGeometric 1 (2 * (j + 1))) (by simpa using hone)
    simpa using this
  rw [hs] at hext
  exact hext.symm

lemma nonneg_E4 (k : ℕ) : CoeffNN (E4 k) := by
  unfold E4
  exact nonneg_prod _ fun j _ => nonneg_geom_one _

lemma SA_one (m : ℕ) : SA 1 m = E2 m := rfl
lemma SA_neg (m : ℕ) : SA (-1) m = EN m := rfl

lemma nonneg_inner_one (m D : ℕ) : CoeffNN ((X : PowerSeries ℤ) ^ (2 * m) * SA 1 m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) := by
  rw [SA_one]
  exact nonneg_mul (nonneg_mul (nonneg_mul (nonneg_Xpow _) (nonneg_E2 _)) (nonneg_geom_one _)) (nonneg_E2 _)


def CoeffNNTo (D : ℕ) (f : PowerSeries ℤ) : Prop := ∀ t ≤ D, 0 ≤ coeff t f

lemma CoeffNN.to (D : ℕ) {f : PowerSeries ℤ} (h : CoeffNN f) : CoeffNNTo D f := fun t _ => h t

lemma CoeffNNTo.of_agree {D : ℕ} {f g : PowerSeries ℤ} (ha : Agree D f g) (hg : CoeffNNTo D g) : CoeffNNTo D f :=
  fun t ht => by rw [ha t ht]; exact hg t ht

lemma nonneg_inner_neg (m D : ℕ) : CoeffNNTo D ((X : PowerSeries ℤ) ^ (2 * m) * SA (-1) m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) := by
  rw [SA_neg]
  have hsplit := E2_agree_split m D
  have hmul := Agree.mul_left (k := (X : PowerSeries ℤ) ^ (2 * m) * EN m * tripodGeometric 1 (2 * m + 1)) hsplit
  apply CoeffNNTo.of_agree hmul
  have heq : (X : PowerSeries ℤ) ^ (2 * m) * EN m * tripodGeometric 1 (2 * m + 1) *
      (E2 m * ∏ j ∈ range (D + 1), tripodGeometric 1 (2 * (m + j + 1))) =
      (X : PowerSeries ℤ) ^ (2 * m) * E4 m * tripodGeometric 1 (2 * m + 1) *
      ∏ j ∈ range (D + 1), tripodGeometric 1 (2 * (m + j + 1)) := by
    rw [← EN_mul_E2 m]; ring
  rw [heq]
  apply CoeffNN.to
  refine nonneg_mul (nonneg_mul (nonneg_mul (nonneg_Xpow _) (nonneg_E4 _)) (nonneg_geom_one _)) ?_
  exact nonneg_prod _ fun j _ => nonneg_geom_one _

lemma geom_one_step_one (t : ℕ) : coeff t (tripodGeometric 1 1) = 1 := by
  simp [tripodGeometric, coeff_mk]

lemma strict_m0 (a : ℤ) (D : ℕ) : 0 < coeff D ((X : PowerSeries ℤ) ^ (2 * 0) * SA a 0 * tripodGeometric 1 (2 * 0 + 1) * E2 (D + 1)) := by
  have hSA : SA a 0 = 1 := by simp [SA]
  rw [hSA]
  simp only [mul_one, pow_zero, one_mul, Nat.mul_zero, Nat.zero_add]
  rw [coeff_mul]
  have hpos : ∀ p ∈ antidiagonal D, 0 ≤ coeff p.1 (tripodGeometric 1 1) * coeff p.2 (E2 (D + 1)) := by
    intro p _
    rw [geom_one_step_one, one_mul]
    exact nonneg_E2 _ _
  have hmem : (D, 0) ∈ antidiagonal D := by simp
  have hterm : coeff D (tripodGeometric 1 1) * coeff 0 (E2 (D + 1)) = 1 := by
    rw [geom_one_step_one, E2_coeff_zero, mul_one]
  have := Finset.single_le_sum hpos hmem
  rw [hterm] at this
  exact lt_of_lt_of_le (by omega) this

lemma trunc_symm (a b : ℤ) (D : ℕ) : tripodTrunc 2 2 2 a b 1 D = tripodTrunc 2 2 2 b a 1 D := by
  unfold tripodTrunc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [Nat.mul_comm 2]
  ring_nf

lemma trunc_even (a b : ℤ) (D : ℕ) : tripodTrunc 2 2 2 a b 1 D =
    ∑ m ∈ range (D + 1), ∑ n ∈ range (D + 1),
      (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * SA b n * TO (2 * (m + n) + 1) (D + 1) := by
  unfold tripodTrunc
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  unfold SA TO
  ring_nf

lemma Xpow_mul_high (k D : ℕ) (hk : D < k) (f : PowerSeries ℤ) : Agree D ((X : PowerSeries ℤ) ^ k * f) 0 := by
  intro t ht
  rw [coeff_X_pow_mul', ite_eq_right (by omega), map_zero]

lemma inner_high (a : ℤ) (m D : ℕ) (hm : D < m) :
    Agree D (∑ n ∈ range (D + 1), (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1)) 0 := by
  have : ∀ n ∈ range (D + 1),
      Agree D ((X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1)) 0 := by
    intro n _
    have := Xpow_mul_high (2 * m + 2 * n) D (by omega)
      (SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1))
    rw [show (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1) =
        (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * (SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1)) by ring]
    exact this
  have hs := Agree.sum (range (D + 1)) this
  simpa using hs

lemma eval_high (a : ℤ) (m D : ℕ) (hm : D < m) :
    Agree D ((X : PowerSeries ℤ) ^ (2 * m) * SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) 0 := by
  have := Xpow_mul_high (2 * m) D (by omega) (SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1))
  rw [show (X : PowerSeries ℤ) ^ (2 * m) * SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1) =
      (X : PowerSeries ℤ) ^ (2 * m) * (SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) by ring]
  exact this

lemma inner_all (a : ℤ) (m D : ℕ) :
    Agree D (∑ n ∈ range (D + 1), (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * E2 n * TO (2 * (m + n) + 1) (D + 1))
      ((X : PowerSeries ℤ) ^ (2 * m) * SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) := by
  by_cases hm : m ≤ D
  · exact inner_eval a m D hm
  · have hm' : D < m := by omega
    exact (inner_high a m D hm').trans (eval_high a m D hm').symm

lemma SA_b_one (n : ℕ) : SA 1 n = E2 n := rfl

lemma coeff_sum_pos (a : ℤ) (ha : a = 1 ∨ a = -1) (D : ℕ) :
    0 < coeff D (tripodTrunc 2 2 2 a 1 1 D) := by
  rw [trunc_even]
  have hagree : Agree D
      (∑ m ∈ range (D + 1), ∑ n ∈ range (D + 1),
        (X : PowerSeries ℤ) ^ (2 * m + 2 * n) * SA a m * SA 1 n * TO (2 * (m + n) + 1) (D + 1))
      (∑ m ∈ range (D + 1),
        (X : PowerSeries ℤ) ^ (2 * m) * SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) := by
    apply Agree.sum
    intro m _
    simpa [SA_b_one] using inner_all a m D
  rw [hagree D le_rfl]
  rw [map_sum]
  have hnn : ∀ m ∈ range (D + 1),
      0 ≤ coeff D ((X : PowerSeries ℤ) ^ (2 * m) * SA a m * tripodGeometric 1 (2 * m + 1) * E2 (D + 1)) := by
    intro m _
    rcases ha with h | h
    · subst h
      exact nonneg_inner_one m D D
    · subst h
      exact nonneg_inner_neg m D D le_rfl
  have h0 : 0 ∈ range (D + 1) := by simp
  have hstrict := strict_m0 a D
  have := Finset.single_le_sum hnn h0
  exact lt_of_lt_of_le hstrict this

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hb hab D
  unfold tripodCoeff
  rcases hab with ha1 | hb1
  · subst ha1
    have hs : tripodTrunc 2 2 2 1 b 1 D = tripodTrunc 2 2 2 b 1 1 D := trunc_symm 1 b D
    rw [hs]
    exact coeff_sum_pos b hb D
  · subst hb1
    exact coeff_sum_pos a ha D
