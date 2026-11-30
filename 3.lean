import Mathlib

set_option maxHeartbeats 1600000

namespace UnifiedRHCriteria3_Milestone1

noncomputable section

namespace TransitionCore

def localSigma (p a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (a + 1), (p : ℝ) ^ j

def posPowSum (x : ℝ) (a : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) (a + 1), x ^ k

def localFactor (ε : ℝ) (p a : ℕ) : ℝ :=
  localSigma p a / (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε))

def exactTransitionEps (p a : ℕ) : ℝ :=
  Real.log
    ((1 : ℝ) + ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
      ((p : ℝ) ^ (a + 1) - (1 : ℝ))) /
    Real.log (p : ℝ) - (1 : ℝ)

def logTransitionNum (p a : ℕ) : ℝ :=
  Real.log ((1 : ℝ) + (1 : ℝ) / posPowSum (p : ℝ) a)

def divisorSumReal (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ)

def divisorSumNat (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

def RobinInequality (n : ℕ) : Prop :=
  divisorSumReal n <
    Real.exp Real.eulerMascheroniConstant * (n : ℝ) *
      Real.log (Real.log (n : ℝ))

lemma divisorSumReal_eq_cast (n : ℕ) :
    divisorSumReal n = (divisorSumNat n : ℝ) := by
  simp only [divisorSumReal, divisorSumNat]
  exact (map_sum (Nat.castRingHom ℝ) (fun d : ℕ => d) n.divisors).symm

lemma divisorSumReal_one : divisorSumReal 1 = (1 : ℝ) := by
  rw [divisorSumReal, Nat.divisors_one, Finset.sum_singleton]
  exact (@Nat.cast_one ℝ _)

lemma divisorSumNat_one : divisorSumNat 1 = 1 := by
  rw [divisorSumNat, Nat.divisors_one, Finset.sum_singleton]

lemma localSigma_zero (p : ℕ) : localSigma p 0 = (1 : ℝ) := by
  rw [localSigma, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]

lemma localFactor_zero (ε : ℝ) (p : ℕ) : localFactor ε p 0 = (1 : ℝ) := by
  rw [localFactor, localSigma_zero, Nat.cast_zero, zero_mul, Real.rpow_zero, div_one]

lemma localFactor_nonneg (ε : ℝ) {p : ℕ} (_hp : 1 < p) (a : ℕ) :
    0 ≤ localFactor ε p a := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [localFactor, localSigma]
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro j _
    exact pow_nonneg hp0.le j
  · exact le_of_lt (Real.rpow_pos_of_pos hp0 _)

lemma localSigma_eq_geom {p : ℕ} (hp : 1 < p) (a : ℕ) :
    localSigma p a =
      ((p : ℝ) ^ (a + 1) - (1 : ℝ)) /
        ((p : ℝ) - (1 : ℝ)) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [localSigma]
  exact geom_sum_eq hpR.ne' (a + 1)

lemma localSigma_succ_div {p : ℕ} (hp : 1 < p) (a : ℕ) :
    localSigma p (a + 1) / localSigma p a =
      (1 : ℝ) +
        ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
          ((p : ℝ) ^ (a + 1) - (1 : ℝ)) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsub_ne : (p : ℝ) - (1 : ℝ) ≠ 0 :=
    sub_ne_zero.mpr hpR.ne'
  have hpa1_gt1 : (1 : ℝ) < (p : ℝ) ^ (a + 1) :=
    one_lt_pow₀ hpR (by omega)
  have hnum_ne : (p : ℝ) ^ (a + 1) - (1 : ℝ) ≠ 0 :=
    sub_ne_zero.mpr hpa1_gt1.ne'
  have hsig_a : localSigma p a =
      ((p : ℝ) ^ (a + 1) - (1 : ℝ)) /
        ((p : ℝ) - (1 : ℝ)) :=
    localSigma_eq_geom hp a
  have hsig_succ : localSigma p (a + 1) =
      ((p : ℝ) ^ (a + 2) - (1 : ℝ)) /
        ((p : ℝ) - (1 : ℝ)) := by
    have h1 := localSigma_eq_geom hp (a + 1)
    have h2 : (a + 1) + 1 = a + 2 := by omega
    rwa [h2] at h1
  rw [hsig_succ, hsig_a]
  field_simp [hsub_ne, hnum_ne]
  ring

lemma ratio_gt_one {p : ℕ} (hp : 1 < p) (a : ℕ) :
    (1 : ℝ) <
      (1 : ℝ) +
        ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
          ((p : ℝ) ^ (a + 1) - (1 : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpa1 : (1 : ℝ) < (p : ℝ) ^ (a + 1) :=
    one_lt_pow₀ hp1 (by omega)
  have hden : (0 : ℝ) < (p : ℝ) ^ (a + 1) - (1 : ℝ) :=
    sub_pos.mpr hpa1
  have hnum : (0 : ℝ) <
      (p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ)) :=
    mul_pos (pow_pos hp0 _) (sub_pos.mpr hp1)
  have hq : 0 <
      ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
        ((p : ℝ) ^ (a + 1) - (1 : ℝ)) :=
    div_pos hnum hden
  exact lt_add_of_pos_right (1 : ℝ) hq

lemma pos_one_add_ratio {p : ℕ} (hp : 1 < p) (a : ℕ) :
    (0 : ℝ) <
      (1 : ℝ) +
        ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
          ((p : ℝ) ^ (a + 1) - (1 : ℝ)) :=
  lt_trans zero_lt_one (ratio_gt_one hp a)

lemma rpow_one_add_eq_exp {ε : ℝ} {p : ℕ}
    (hp0 : 0 < (p : ℝ)) :
    (p : ℝ) ^ ((1 : ℝ) + ε) =
      Real.exp (((1 : ℝ) + ε) * Real.log (p : ℝ)) := by
  rw [Real.rpow_def_of_pos hp0]
  ring_nf

lemma posPowSum_pos {p : ℕ} (_hp : 1 < p) (a : ℕ) :
    0 < posPowSum (p : ℝ) a := by
  have hp0 : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  rw [posPowSum]
  apply Finset.sum_pos
  · intro _k _
    exact pow_pos hp0 _
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 a⟩⟩

lemma posPowSum_mono_exp {x : ℝ} (hx0 : 0 ≤ x)
    {a b : ℕ} (hab : a ≤ b) :
    posPowSum x a ≤ posPowSum x b := by
  rw [posPowSum, posPowSum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have hmem := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩
  · intro k _ _
    exact pow_nonneg hx0 k

lemma pow_succ_le_posPowSum {p : ℕ} (_hp : 1 < p) (a : ℕ) :
    (p : ℝ) ^ (a + 1) ≤ posPowSum (p : ℝ) a := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [posPowSum]
  have hmem : a + 1 ∈ Finset.Icc (1 : ℕ) (a + 1) :=
    Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 a, le_rfl⟩
  exact Finset.single_le_sum (fun k _ => pow_nonneg hp0 k) hmem

theorem exactTransitionEps_eq_log_one_add_inv_posPowSum
    {x : ℕ} (hx : 1 < x) (a : ℕ) :
    exactTransitionEps x a =
      logTransitionNum x a / Real.log (x : ℝ) := by
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < (x : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hlog_x : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hsub_ne : (x : ℝ) - (1 : ℝ) ≠ 0 :=
    sub_ne_zero.mpr hx1.ne'
  have hpa1_gt1 : (1 : ℝ) < (x : ℝ) ^ (a + 1) :=
    one_lt_pow₀ hx1 (Nat.succ_ne_zero a)
  have hden_ne : (x : ℝ) ^ (a + 1) - (1 : ℝ) ≠ 0 :=
    sub_ne_zero.mpr hpa1_gt1.ne'
  have hpos_sum :
      posPowSum (x : ℝ) a =
        ((x : ℝ) ^ (a + 2) - (x : ℝ)) /
          ((x : ℝ) - (1 : ℝ)) := by
    rw [posPowSum]
    have h_sdiff :
        Finset.Icc (1 : ℕ) (a + 1) =
          (Finset.range (a + 2)).erase 0 := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_erase]
      omega
    have h0_mem : (0 : ℕ) ∈ Finset.range (a + 2) :=
      Finset.mem_range.mpr (Nat.zero_lt_succ (a + 1))
    have h_erase :
        (∑ k ∈ (Finset.range (a + 2)).erase 0, (x : ℝ) ^ k) +
            (x : ℝ) ^ (0 : ℕ) =
          ∑ j ∈ Finset.range (a + 2), (x : ℝ) ^ j := by
      rw [add_comm]
      exact Finset.add_sum_erase
        (Finset.range (a + 2)) (fun k => (x : ℝ) ^ k) h0_mem
    have h_geom2 :
        (∑ j ∈ Finset.range (a + 2), (x : ℝ) ^ j) =
          ((x : ℝ) ^ (a + 2) - (1 : ℝ)) /
            ((x : ℝ) - (1 : ℝ)) :=
      geom_sum_eq hx1.ne' (a + 2)
    have hp0_one : (x : ℝ) ^ (0 : ℕ) = (1 : ℝ) :=
      pow_zero (x : ℝ)
    have h_sum_eq :
        (∑ k ∈ Finset.Icc (1 : ℕ) (a + 1), (x : ℝ) ^ k) =
          (∑ j ∈ Finset.range (a + 2), (x : ℝ) ^ j) - (1 : ℝ) := by
      rw [h_sdiff]
      simp only [hp0_one] at h_erase
      exact eq_sub_of_add_eq h_erase
    rw [h_sum_eq, h_geom2]
    field_simp [hsub_ne]
    ring
  have hpos_ne : posPowSum (x : ℝ) a ≠ 0 :=
    (posPowSum_pos hx a).ne'
  have hnum2_ne :
      (x : ℝ) ^ (a + 2) - (x : ℝ) ≠ 0 := by
    intro h0
    rw [hpos_sum, h0, zero_div] at hpos_ne
    exact hpos_ne rfl
  have h_div_x :
      ((1 : ℝ) +
        ((x : ℝ) ^ (a + 1) * ((x : ℝ) - (1 : ℝ))) /
          ((x : ℝ) ^ (a + 1) - (1 : ℝ))) / (x : ℝ) =
        (1 : ℝ) + (1 : ℝ) / posPowSum (x : ℝ) a := by
    rw [hpos_sum]
    have h_a2 : (x : ℝ) ^ (a + 2) =
        (x : ℝ) * (x : ℝ) ^ (a + 1) :=
      pow_succ' (x : ℝ) (a + 1)
    field_simp [hx_pos.ne', hsub_ne, hden_ne, hnum2_ne]
    rw [h_a2]
    ring
  have hratio_pos :
      0 < (1 : ℝ) +
        ((x : ℝ) ^ (a + 1) * ((x : ℝ) - (1 : ℝ))) /
          ((x : ℝ) ^ (a + 1) - (1 : ℝ)) :=
    pos_one_add_ratio hx a
  rw [exactTransitionEps, logTransitionNum]
  have h_log_div :
      Real.log ((1 : ℝ) + (1 : ℝ) / posPowSum (x : ℝ) a) =
        Real.log
          ((1 : ℝ) +
            ((x : ℝ) ^ (a + 1) * ((x : ℝ) - (1 : ℝ))) /
              ((x : ℝ) ^ (a + 1) - (1 : ℝ))) -
          Real.log (x : ℝ) := by
    rw [← h_div_x, Real.log_div hratio_pos.ne' hx_pos.ne']
  rw [h_log_div, sub_div, div_self hlog_x.ne']

theorem exactTransitionEps_antitone_exp
    {p : ℕ} (hp : 1 < p) {a b : ℕ} (hab : a ≤ b) :
    exactTransitionEps p b ≤ exactTransitionEps p a := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [exactTransitionEps_eq_log_one_add_inv_posPowSum hp b,
      exactTransitionEps_eq_log_one_add_inv_posPowSum hp a]
  have h_sum_le : posPowSum (p : ℝ) a ≤ posPowSum (p : ℝ) b :=
    posPowSum_mono_exp hp0 hab
  have hinv_b_pos :
      0 < (1 : ℝ) / posPowSum (p : ℝ) b :=
    div_pos zero_lt_one (posPowSum_pos hp b)
  have h_arg_b_gt1 :
      (1 : ℝ) < (1 : ℝ) + (1 : ℝ) / posPowSum (p : ℝ) b :=
    lt_add_of_pos_right (1 : ℝ) hinv_b_pos
  have hlog_le : logTransitionNum p b ≤ logTransitionNum p a := by
    rw [logTransitionNum, logTransitionNum]
    apply Real.log_le_log (lt_trans zero_lt_one h_arg_b_gt1)
    have hinv :
        (1 : ℝ) / posPowSum (p : ℝ) b ≤
          (1 : ℝ) / posPowSum (p : ℝ) a :=
      one_div_le_one_div_of_le (posPowSum_pos hp a) h_sum_le
    have hsum :
        (1 : ℝ) / posPowSum (p : ℝ) b + (1 : ℝ) ≤
          (1 : ℝ) / posPowSum (p : ℝ) a + (1 : ℝ) := by
      simpa [add_comm] using (add_le_add_right hinv (1 : ℝ))
    simpa [add_comm] using hsum
  exact div_le_div_of_nonneg_right hlog_le hlog_pos.le

lemma log_one_add_le_self {u : ℝ} (hu : 0 < u) :
    Real.log ((1 : ℝ) + u) ≤ u := by
  have hexp : (1 : ℝ) + u ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    rwa [add_comm] at h
  have h1 :
      Real.log ((1 : ℝ) + u) ≤ Real.log (Real.exp u) :=
    Real.log_le_log (add_pos zero_lt_one hu) hexp
  rwa [Real.log_exp] at h1

lemma exactTransitionEps_le_inv_posPowSum_mul_log
    {p : ℕ} (hp : 1 < p) (a : ℕ) :
    exactTransitionEps p a ≤
      (1 : ℝ) / (posPowSum (p : ℝ) a * Real.log (p : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlog_p : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hsum_pos : 0 < posPowSum (p : ℝ) a :=
    posPowSum_pos hp a
  have hinv_pos :
      0 < (1 : ℝ) / posPowSum (p : ℝ) a :=
    div_pos zero_lt_one hsum_pos
  have hlog_bound :
      logTransitionNum p a ≤ (1 : ℝ) / posPowSum (p : ℝ) a := by
    rw [logTransitionNum]
    exact log_one_add_le_self hinv_pos
  rw [exactTransitionEps_eq_log_one_add_inv_posPowSum hp a]
  have hdiv :
      logTransitionNum p a / Real.log (p : ℝ) ≤
        ((1 : ℝ) / posPowSum (p : ℝ) a) /
          Real.log (p : ℝ) :=
    div_le_div_of_nonneg_right hlog_bound hlog_p.le
  calc
    logTransitionNum p a / Real.log (p : ℝ)
        ≤ ((1 : ℝ) / posPowSum (p : ℝ) a) /
            Real.log (p : ℝ) := hdiv
    _ = (1 : ℝ) /
          (posPowSum (p : ℝ) a * Real.log (p : ℝ)) := by ring

theorem active_transition_bound
    {p : ℕ} (hp : Nat.Prime p) (a : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hactive : ε < exactTransitionEps p a) :
    posPowSum (p : ℝ) a * Real.log (p : ℝ) <
      (1 : ℝ) / ε := by
  have hp1 : 1 < p := Nat.Prime.one_lt hp
  have hp1R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hlog_p : 0 < Real.log (p : ℝ) := Real.log_pos hp1R
  have hsum_pos : 0 < posPowSum (p : ℝ) a :=
    posPowSum_pos hp1 a
  have hprod_pos :
      0 < posPowSum (p : ℝ) a * Real.log (p : ℝ) :=
    mul_pos hsum_pos hlog_p
  have hub :
      exactTransitionEps p a ≤
        (1 : ℝ) / (posPowSum (p : ℝ) a * Real.log (p : ℝ)) :=
    exactTransitionEps_le_inv_posPowSum_mul_log hp1 a
  have hlt :
      ε < (1 : ℝ) / (posPowSum (p : ℝ) a * Real.log (p : ℝ)) :=
    lt_of_lt_of_le hactive hub
  have heps_mul :
      ε * (posPowSum (p : ℝ) a * Real.log (p : ℝ)) < (1 : ℝ) :=
    (lt_div_iff₀ hprod_pos).mp hlt
  have hprod_eps :
      posPowSum (p : ℝ) a * Real.log (p : ℝ) * ε < (1 : ℝ) := by
    rwa [mul_comm] at heps_mul
  exact (lt_div_iff₀ hε).mpr hprod_eps

theorem active_transition_prime_pow_bound
    {p : ℕ} (hp : Nat.Prime p) (a : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hactive : ε < exactTransitionEps p a) :
    (p : ℝ) ^ (a + 1) * Real.log (p : ℝ) <
      (1 : ℝ) / ε := by
  have hp1 : 1 < p := Nat.Prime.one_lt hp
  have hlog_p : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp1)
  have hle :
      (p : ℝ) ^ (a + 1) * Real.log (p : ℝ) ≤
        posPowSum (p : ℝ) a * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right
      (pow_succ_le_posPowSum hp1 a) hlog_p.le
  exact lt_of_le_of_lt hle
    (active_transition_bound hp a hε hactive)

theorem active_prime_cutoff
    {p : ℕ} (hp : Nat.Prime p) {ε : ℝ} (hε : 0 < ε)
    (hactive : ε < exactTransitionEps p 0) :
    (p : ℝ) * Real.log (p : ℝ) < (1 : ℝ) / ε := by
  have h := active_transition_prime_pow_bound hp 0 hε hactive
  simpa only [zero_add, pow_one] using h

lemma log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

lemma one_le_log_three : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
  have h1 : Real.exp (1 : ℝ) ≤ (3 : ℝ) :=
    le_trans Real.exp_one_lt_d9.le (by norm_num)
  have h2 :
      Real.log (Real.exp (1 : ℝ)) ≤ Real.log (3 : ℝ) :=
    Real.log_le_log (Real.exp_pos (1 : ℝ)) h1
  simpa only [Real.log_exp] using h2

lemma one_le_log_of_three_le {p : ℕ} (hp3 : 3 ≤ p) :
    (1 : ℝ) ≤ Real.log (p : ℝ) := by
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  exact le_trans one_le_log_three
    (Real.log_le_log (by norm_num) hp3R)

lemma active_prime_lt_of_cutoff
    {ε : ℝ} (hε : 0 < ε) {B : ℕ}
    (hB_eps : (1 : ℝ) / ε < (B : ℝ))
    (hB_two : 2 < B)
    {p : ℕ} (hp : Nat.Prime p)
    (hact0 : ε < exactTransitionEps p 0) :
    p < B := by
  by_cases hp2 : p = 2
  · subst hp2
    exact hB_two
  · have hp3 : 3 ≤ p := by
      have hp1 : 1 < p := Nat.Prime.one_lt hp
      omega
    have hbnd :
        (p : ℝ) * Real.log (p : ℝ) < (1 : ℝ) / ε :=
      active_prime_cutoff hp hε hact0
    have hp_pos : (0 : ℝ) < (p : ℝ) :=
      Nat.cast_pos.mpr hp.pos
    have hlog_ge_one :
        (1 : ℝ) ≤ Real.log (p : ℝ) :=
      one_le_log_of_three_le hp3
    have hp_le_mul :
        (p : ℝ) ≤ (p : ℝ) * Real.log (p : ℝ) :=
      le_mul_of_one_le_right hp_pos.le hlog_ge_one
    have hmul_lt_B :
        (p : ℝ) * Real.log (p : ℝ) < (B : ℝ) :=
      lt_trans hbnd hB_eps
    have hp_lt_B_real : (p : ℝ) < (B : ℝ) :=
      lt_of_le_of_lt hp_le_mul hmul_lt_B
    exact Nat.cast_lt.mp hp_lt_B_real

lemma active_exp_lt_of_bound
    {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : (((1 : ℝ) / ε) / Real.log (2 : ℝ)) < (M : ℝ))
    {p a : ℕ} (hp : Nat.Prime p)
    (hact : ε < exactTransitionEps p a) :
    a < M := by
  have hbnd :
      (p : ℝ) ^ (a + 1) * Real.log (p : ℝ) <
        (1 : ℝ) / ε :=
    active_transition_prime_pow_bound hp a hε hact
  have hp2R : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp.two_le
  have hpow_le :
      (2 : ℝ) ^ (a + 1) ≤ (p : ℝ) ^ (a + 1) :=
    pow_le_pow_left₀ (by norm_num) hp2R (a + 1)
  have hlog_ge :
      Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) hp2R
  have hp_pow_nonneg :
      (0 : ℝ) ≤ (p : ℝ) ^ (a + 1) :=
    pow_nonneg (Nat.cast_nonneg p) (a + 1)
  have hmul_le :
      (2 : ℝ) ^ (a + 1) * Real.log (2 : ℝ) ≤
        (p : ℝ) ^ (a + 1) * Real.log (p : ℝ) :=
    mul_le_mul hpow_le hlog_ge
      (le_of_lt log_two_pos) hp_pow_nonneg
  have hmul_lt :
      (2 : ℝ) ^ (a + 1) * Real.log (2 : ℝ) <
        (1 : ℝ) / ε :=
    lt_of_le_of_lt hmul_le hbnd
  have h2pow_lt_div :
      (2 : ℝ) ^ (a + 1) <
        ((1 : ℝ) / ε) / Real.log (2 : ℝ) :=
    (lt_div_iff₀ log_two_pos).mpr hmul_lt
  have h2pow_lt_M :
      (2 : ℝ) ^ (a + 1) < (M : ℝ) :=
    lt_trans h2pow_lt_div hM
  have h2pow_nat_real :
      ((2 ^ (a + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (a + 1) := by
    norm_cast
  have h2_lt_M_nat : 2 ^ (a + 1) < M := by
    rw [← h2pow_nat_real] at h2pow_lt_M
    exact Nat.cast_lt.mp h2pow_lt_M
  have ha1_lt_2pow : a + 1 < 2 ^ (a + 1) :=
    Nat.lt_two_pow_self
  omega

theorem active_transitions_finite (ε : ℝ) (hε : 0 < ε) :
    {pa : ℕ × ℕ |
      Nat.Prime pa.1 ∧ ε < exactTransitionEps pa.1 pa.2}.Finite := by
  have h_inv_pos : 0 < (1 : ℝ) / ε :=
    div_pos zero_lt_one hε
  obtain ⟨B, hB⟩ :=
    exists_nat_gt ((1 : ℝ) / ε + (3 : ℝ))
  obtain ⟨M, hM⟩ :=
    exists_nat_gt (((1 : ℝ) / ε) / Real.log 2)
  have hB_eps : (1 : ℝ) / ε < (B : ℝ) := by
    have h3 : (0 : ℝ) < (3 : ℝ) := by norm_num
    have hlt1 :
        (1 : ℝ) / ε < (1 : ℝ) / ε + (3 : ℝ) :=
      lt_add_of_pos_right _ h3
    exact lt_trans hlt1 hB
  have hB_two_nat : 2 < B := by
    have h23 : ((2 : ℕ) : ℝ) < (3 : ℝ) := by norm_num
    have h3B : (3 : ℝ) < (B : ℝ) := by
      have h0 : (0 : ℝ) < (1 : ℝ) / ε := h_inv_pos
      have h1 :
          (3 : ℝ) < (1 : ℝ) / ε + (3 : ℝ) :=
        lt_add_of_pos_left (3 : ℝ) h0
      exact lt_trans h1 hB
    have h2B : ((2 : ℕ) : ℝ) < (B : ℝ) :=
      lt_trans h23 h3B
    exact Nat.cast_lt.mp h2B
  let rectangle : Finset (ℕ × ℕ) :=
    Finset.range B ×ˢ Finset.range M
  have hsub :
      {pa : ℕ × ℕ |
        Nat.Prime pa.1 ∧ ε < exactTransitionEps pa.1 pa.2} ⊆
          (rectangle : Set (ℕ × ℕ)) := by
    intro pa hpa
    rcases hpa with ⟨hp, hact⟩
    have hanti :
        exactTransitionEps pa.1 pa.2 ≤
          exactTransitionEps pa.1 0 :=
      exactTransitionEps_antitone_exp
        (Nat.Prime.one_lt hp) (Nat.zero_le pa.2)
    have hp_lt : pa.1 < B :=
      active_prime_lt_of_cutoff hε hB_eps hB_two_nat hp
        (lt_of_lt_of_le hact hanti)
    have ha_lt : pa.2 < M :=
      active_exp_lt_of_bound hε hM hp hact
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hp_lt, Finset.mem_range.mpr ha_lt⟩
  exact Set.Finite.subset rectangle.finite_toSet hsub

theorem outside_prime_inactive
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ p : ℕ, Nat.Prime p →
      B ≤ p → ∀ i : ℕ,
        exactTransitionEps p i ≤ ε := by
  have hfin := active_transitions_finite ε hε
  let activeFin : Finset (ℕ × ℕ) := hfin.toFinset
  let activePrimes : Finset ℕ := activeFin.image Prod.fst
  let B : ℕ := activePrimes.sup (fun x : ℕ => x) + 1
  refine ⟨B, fun p hp hpB i => ?_⟩
  by_contra hlt
  have hlt' : ε < exactTransitionEps p i := lt_of_not_ge hlt
  have hmem_set :
      (p, i) ∈
        {pa : ℕ × ℕ |
          Nat.Prime pa.1 ∧ ε < exactTransitionEps pa.1 pa.2} :=
    ⟨hp, hlt'⟩
  have hmem_fin : (p, i) ∈ activeFin :=
    hfin.mem_toFinset.mpr hmem_set
  have hp_mem : p ∈ activePrimes :=
    Finset.mem_image_of_mem Prod.fst hmem_fin
  have hp_le_sup :
      p ≤ activePrimes.sup (fun x : ℕ => x) :=
    Finset.le_sup (f := fun x : ℕ => x) hp_mem
  have hp_lt_B : p < B := Nat.lt_succ_of_le hp_le_sup
  exact absurd hp_lt_B (Nat.not_lt.mpr hpB)

def activeExponentSet (ε : ℝ) (p : ℕ) : Set ℕ :=
  {i : ℕ | ε < exactTransitionEps p i}

lemma activeExponentSet_finite_of_prime
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : Nat.Prime p) :
    (activeExponentSet ε p).Finite := by
  have hfin_pair :
      ({pa : ℕ × ℕ |
        Nat.Prime pa.1 ∧ ε < exactTransitionEps pa.1 pa.2}.image
          Prod.snd).Finite :=
    (active_transitions_finite ε hε).image Prod.snd
  have hsub :
      activeExponentSet ε p ⊆
        ({pa : ℕ × ℕ |
          Nat.Prime pa.1 ∧ ε < exactTransitionEps pa.1 pa.2}.image
            Prod.snd) := by
    intro i hi
    exact ⟨(p, i), ⟨hp, hi⟩, rfl⟩
  exact hfin_pair.subset hsub

end TransitionCore

namespace FiniteAtlas

open TransitionCore

structure TransitionEntry where
  prime : ℕ
  oldExponent : ℕ
  newExponent : ℕ
  threshold : ℝ
  deriving DecidableEq

def TransitionEntry.key (e : TransitionEntry) : ℕ × ℕ :=
  (e.prime, e.oldExponent)

def EntryValid (e : TransitionEntry) : Prop :=
  Nat.Prime e.prime ∧
    e.oldExponent < e.newExponent ∧
    e.threshold = exactTransitionEps e.prime e.oldExponent

structure TransitionAtlasData where
  entries : List TransitionEntry

def AtlasValid (A : TransitionAtlasData) : Prop :=
  ∀ e ∈ A.entries, EntryValid e

def AtlasCoversDomain
    (A : TransitionAtlasData) (primes exps : Finset ℕ) : Prop :=
  ∀ p ∈ primes, ∀ a ∈ exps,
    ∃ e ∈ A.entries, e.prime = p ∧ e.oldExponent = a

def AtlasKeysNodup (A : TransitionAtlasData) : Prop :=
  (A.entries.map TransitionEntry.key).Nodup

def AtlasSoundOn
    (A : TransitionAtlasData) (primes exps : Finset ℕ) : Prop :=
  ∀ e ∈ A.entries, e.prime ∈ primes ∧ e.oldExponent ∈ exps

def ExactAtlasOn
    (A : TransitionAtlasData) (primes exps : Finset ℕ) : Prop :=
  AtlasValid A ∧
    AtlasCoversDomain A primes exps ∧
    AtlasKeysNodup A ∧
    AtlasSoundOn A primes exps

def emptyAtlas : TransitionAtlasData :=
  ⟨[]⟩

theorem emptyAtlas_exact :
    ExactAtlasOn emptyAtlas ∅ ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _e he
    exact False.elim (List.not_mem_nil he)
  · intro _p _hp
    exact fun a ha => False.elim (Finset.notMem_empty a ha)
  · simp only [AtlasKeysNodup, emptyAtlas, List.map_nil, List.nodup_nil]
  · intro _e he
    exact False.elim (List.not_mem_nil he)

def makeEntry (p : ℕ) (_hp : Nat.Prime p) (a : ℕ) :
    TransitionEntry :=
  { prime := p
    oldExponent := a
    newExponent := a + 1
    threshold := exactTransitionEps p a }

lemma makeEntry_valid (p : ℕ) (hp : Nat.Prime p) (a : ℕ) :
    EntryValid (makeEntry p hp a) :=
  ⟨hp, Nat.lt_succ_self a, rfl⟩

end FiniteAtlas

namespace CAOptimization

open TransitionCore

lemma localFactor_le_of_ge
    {ε : ℝ} {p : ℕ} {k m : ℕ} (hkm : k ≤ m)
    (hstep : ∀ i ∈ Finset.Ico k m,
      localFactor ε p (i + 1) ≤ localFactor ε p i) :
    localFactor ε p m ≤ localFactor ε p k := by
  induction m, hkm using Nat.le_induction with
  | base =>
      exact le_rfl
  | succ _n hkn ih =>
      have h_step_n :
          localFactor ε p (_n + 1) ≤ localFactor ε p _n :=
        hstep _n
          (Finset.mem_Ico.mpr ⟨hkn, Nat.lt_succ_self _n⟩)
      have h_prev :
          localFactor ε p _n ≤ localFactor ε p k :=
        ih (fun i hi =>
          hstep i
            (Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp hi).1,
                Nat.lt_succ_of_lt (Finset.mem_Ico.mp hi).2⟩))
      exact le_trans h_step_n h_prev

lemma localFactor_le_of_le_target
    {ε : ℝ} {p : ℕ} {k m : ℕ} (hkm : k ≤ m)
    (hstep : ∀ i ∈ Finset.Ico k m,
      localFactor ε p i ≤ localFactor ε p (i + 1)) :
    localFactor ε p k ≤ localFactor ε p m := by
  induction m, hkm using Nat.le_induction with
  | base =>
      exact le_rfl
  | succ _n hkn ih =>
      have h_prev :
          localFactor ε p k ≤ localFactor ε p _n :=
        ih (fun i hi =>
          hstep i
            (Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp hi).1,
                Nat.lt_succ_of_lt (Finset.mem_Ico.mp hi).2⟩))
      have h_step_n :
          localFactor ε p _n ≤ localFactor ε p (_n + 1) :=
        hstep _n
          (Finset.mem_Ico.mpr ⟨hkn, Nat.lt_succ_self _n⟩)
      exact le_trans h_prev h_step_n

lemma localFactor_succ_le_of_ge_eps
    {ε : ℝ} {p : ℕ} (_hp : 1 < p) (a : ℕ)
    (hε : exactTransitionEps p a ≤ ε) :
    localFactor ε p (a + 1) ≤ localFactor ε p a := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast _hp
  have hp0 : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos hp1
  have hratio_gt1 := ratio_gt_one _hp a
  have h_add :
      exactTransitionEps p a + (1 : ℝ) =
        Real.log
          ((1 : ℝ) +
            ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
              ((p : ℝ) ^ (a + 1) - (1 : ℝ))) /
          Real.log (p : ℝ) := by
    rw [exactTransitionEps]
    ring
  have h_step_sum :
      exactTransitionEps p a + (1 : ℝ) ≤ ε + (1 : ℝ) := by
    rw [add_comm (exactTransitionEps p a) (1 : ℝ),
      add_comm ε (1 : ℝ)]
    exact add_le_add_right hε (1 : ℝ)
  have hlog_le :
      Real.log
          ((1 : ℝ) +
            ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ)) /
              ((p : ℝ) ^ (a + 1) - (1 : ℝ)))) ≤
        ((1 : ℝ) + ε) * Real.log (p : ℝ) := by
    have h1 :
        Real.log (p : ℝ) * (exactTransitionEps p a + (1 : ℝ)) ≤
          Real.log (p : ℝ) * (ε + (1 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_step_sum hlog_pos.le
    have h2 :
        Real.log
            ((1 : ℝ) +
              ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
                ((p : ℝ) ^ (a + 1) - (1 : ℝ))) =
          Real.log (p : ℝ) *
            (exactTransitionEps p a + (1 : ℝ)) := by
      rw [h_add, mul_div_cancel₀ _ hlog_pos.ne']
    have h3 :
        ((1 : ℝ) + ε) * Real.log (p : ℝ) =
          Real.log (p : ℝ) * (ε + (1 : ℝ)) := by
      ring
    rw [h2, h3]
    exact h1
  have hp_pow_le :
      (1 : ℝ) +
          ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
            ((p : ℝ) ^ (a + 1) - (1 : ℝ)) ≤
        (p : ℝ) ^ ((1 : ℝ) + ε) := by
    rw [rpow_one_add_eq_exp hp0,
      ← Real.exp_log (lt_trans zero_lt_one hratio_gt1)]
    exact Real.exp_le_exp.mpr hlog_le
  have hsig_pos : 0 < localSigma p a := by
    rw [localSigma]
    apply Finset.sum_pos
    · intro _j _
      exact pow_pos hp0 _
    · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ a)⟩
  have hden_a_pos :
      0 < (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) :=
    Real.rpow_pos_of_pos hp0 _
  have hden_succ_pos :
      0 < (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) :=
    Real.rpow_pos_of_pos hp0 _
  have h_rpow_add :
      (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) =
        (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) *
          (p : ℝ) ^ ((1 : ℝ) + ε) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.rpow_add hp0]
  have h_div_le :
      localSigma p (a + 1) / localSigma p a ≤
        (p : ℝ) ^ ((1 : ℝ) + ε) := by
    rw [localSigma_succ_div _hp a]
    exact hp_pow_le
  have h_cross :
      localSigma p (a + 1) *
          (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) ≤
        localSigma p a *
          (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) := by
    calc
      localSigma p (a + 1) *
          (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε))
          ≤
        ((p : ℝ) ^ ((1 : ℝ) + ε) * localSigma p a) *
          (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) := by
            have h1 :
                localSigma p (a + 1) ≤
                  (p : ℝ) ^ ((1 : ℝ) + ε) * localSigma p a :=
              (div_le_iff₀ hsig_pos).mp h_div_le
            exact mul_le_mul_of_nonneg_right h1 hden_a_pos.le
      _ =
        localSigma p a *
          ((p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) *
            (p : ℝ) ^ ((1 : ℝ) + ε)) := by
              ring
      _ =
        localSigma p a *
          (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) := by
            rw [← h_rpow_add]
  rw [localFactor, localFactor]
  exact (div_le_div_iff₀ hden_succ_pos hden_a_pos).mpr h_cross

lemma localFactor_le_succ_of_le_eps
    {ε : ℝ} {p : ℕ} (hp : 1 < p) (a : ℕ)
    (hε : ε ≤ exactTransitionEps p a) :
    localFactor ε p a ≤ localFactor ε p (a + 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos hp1
  have hratio_gt1 := ratio_gt_one hp a
  have h_add :
      exactTransitionEps p a + (1 : ℝ) =
        Real.log
          ((1 : ℝ) +
            ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
              ((p : ℝ) ^ (a + 1) - (1 : ℝ))) /
          Real.log (p : ℝ) := by
    rw [exactTransitionEps]
    ring
  have h_step_sum :
      ε + (1 : ℝ) ≤ exactTransitionEps p a + (1 : ℝ) := by
    rw [add_comm ε (1 : ℝ),
      add_comm (exactTransitionEps p a) (1 : ℝ)]
    exact add_le_add_right hε (1 : ℝ)
  have hle_log :
      ((1 : ℝ) + ε) * Real.log (p : ℝ) ≤
        Real.log
          ((1 : ℝ) +
            ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
              ((p : ℝ) ^ (a + 1) - (1 : ℝ))) := by
    have h1 :
        Real.log (p : ℝ) * (ε + (1 : ℝ)) ≤
          Real.log (p : ℝ) *
            (exactTransitionEps p a + (1 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_step_sum hlog_pos.le
    have h2 :
        Real.log
            ((1 : ℝ) +
              ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
                ((p : ℝ) ^ (a + 1) - (1 : ℝ))) =
          Real.log (p : ℝ) *
            (exactTransitionEps p a + (1 : ℝ)) := by
      rw [h_add, mul_div_cancel₀ _ hlog_pos.ne']
    calc
      ((1 : ℝ) + ε) * Real.log (p : ℝ) =
          Real.log (p : ℝ) * (ε + (1 : ℝ)) := by ring
      _ ≤
          Real.log (p : ℝ) *
            (exactTransitionEps p a + (1 : ℝ)) := h1
      _ =
          Real.log
            ((1 : ℝ) +
              ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
                ((p : ℝ) ^ (a + 1) - (1 : ℝ))) :=
        h2.symm
  have hp_pow_ge :
      (p : ℝ) ^ ((1 : ℝ) + ε) ≤
        (1 : ℝ) +
          ((p : ℝ) ^ (a + 1) * ((p : ℝ) - (1 : ℝ))) /
            ((p : ℝ) ^ (a + 1) - (1 : ℝ)) := by
    rw [rpow_one_add_eq_exp hp0,
      ← Real.exp_log (lt_trans zero_lt_one hratio_gt1)]
    exact Real.exp_le_exp.mpr hle_log
  have hsig_pos : 0 < localSigma p a := by
    rw [localSigma]
    apply Finset.sum_pos
    · intro _j _
      exact pow_pos hp0 _
    · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ a)⟩
  have hden_a_pos :
      0 < (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) :=
    Real.rpow_pos_of_pos hp0 _
  have hden_succ_pos :
      0 < (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) :=
    Real.rpow_pos_of_pos hp0 _
  have h_rpow_add :
      (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) =
        (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) *
          (p : ℝ) ^ ((1 : ℝ) + ε) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Real.rpow_add hp0]
  have h_ge_div :
      (p : ℝ) ^ ((1 : ℝ) + ε) ≤
        localSigma p (a + 1) / localSigma p a := by
    rw [localSigma_succ_div hp a]
    exact hp_pow_ge
  have h_cross :
      localSigma p a *
          (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε)) ≤
        localSigma p (a + 1) *
          (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) := by
    calc
      localSigma p a *
          (p : ℝ) ^ (((a + 1 : ℕ) : ℝ) * ((1 : ℝ) + ε))
          =
        ((p : ℝ) ^ ((1 : ℝ) + ε) * localSigma p a) *
          (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) := by
            rw [h_rpow_add]
            ring
      _ ≤
        localSigma p (a + 1) *
          (p : ℝ) ^ ((a : ℝ) * ((1 : ℝ) + ε)) := by
            have h1 :
                (p : ℝ) ^ ((1 : ℝ) + ε) * localSigma p a ≤
                  localSigma p (a + 1) :=
              (le_div_iff₀ hsig_pos).mp h_ge_div
            exact mul_le_mul_of_nonneg_right h1 hden_a_pos.le
  rw [localFactor, localFactor]
  exact (div_le_div_iff₀ hden_a_pos hden_succ_pos).mpr h_cross

def LocalMaxAt (ε : ℝ) (p a : ℕ) : Prop :=
  ∀ k : ℕ, localFactor ε p k ≤ localFactor ε p a

theorem local_optimality_from_transition_thresholds
    (ε : ℝ) {p : ℕ} (hp : Nat.Prime p) (a : ℕ)
    (h_below : ∀ i < a, ε ≤ exactTransitionEps p i)
    (h_above : ∀ i ≥ a, exactTransitionEps p i ≤ ε) :
    LocalMaxAt ε p a := by
  intro k
  have hp1 : 1 < p := Nat.Prime.one_lt hp
  rcases le_or_gt k a with hle | hgt
  · apply localFactor_le_of_le_target hle
    intro i hi
    exact localFactor_le_succ_of_le_eps hp1 i
      (h_below i (Finset.mem_Ico.mp hi).2)
  · apply localFactor_le_of_ge (Nat.le_of_lt hgt)
    intro i hi
    exact localFactor_succ_le_of_ge_eps hp1 i
      (h_above i (Finset.mem_Ico.mp hi).1)

theorem zero_optimal_when_threshold_le
    (ε : ℝ) {p : ℕ} (hp : Nat.Prime p)
    (h_above : ∀ i : ℕ, exactTransitionEps p i ≤ ε) :
    LocalMaxAt ε p 0 :=
  local_optimality_from_transition_thresholds ε hp 0
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun i _ => h_above i)

theorem outside_prime_transitions_inactive_of_cutoff
    {ε : ℝ} (_hε : 0 < ε) (B : ℕ)
    (hB : ∀ p : ℕ, Nat.Prime p →
      ε < exactTransitionEps p 0 → p < B)
    {p : ℕ} (hp : Nat.Prime p) (hpB : B ≤ p) (i : ℕ) :
    exactTransitionEps p i ≤ ε := by
  by_contra hlt
  push Not at hlt
  have hanti :
      exactTransitionEps p i ≤ exactTransitionEps p 0 :=
    exactTransitionEps_antitone_exp
      (Nat.Prime.one_lt hp) (Nat.zero_le i)
  have hp_lt : p < B := hB p hp (lt_of_lt_of_le hlt hanti)
  exact absurd hp_lt (Nat.not_lt.mpr hpB)

structure FinitePrimeExponentChoice where
  primes : Finset ℕ
  exponent : ℕ → ℕ
  prime_mem : ∀ p ∈ primes, Nat.Prime p

def choiceObjective (ε : ℝ) (c : FinitePrimeExponentChoice) : ℝ :=
  ∏ p ∈ c.primes, localFactor ε p (c.exponent p)

theorem exists_local_optimal_exponent
    (ε : ℝ) (hε : 0 < ε)
    {p : ℕ} (hp : Nat.Prime p) :
    ∃ a : ℕ,
      (∀ i < a, ε ≤ exactTransitionEps p i) ∧
      (∀ i ≥ a, exactTransitionEps p i ≤ ε) := by
  have hp1 : 1 < p := Nat.Prime.one_lt hp
  have hfin : (activeExponentSet ε p).Finite :=
    activeExponentSet_finite_of_prime hε hp
  let S : Finset ℕ := hfin.toFinset
  let a : ℕ :=
    if hne : S.Nonempty then S.sup (fun x : ℕ => x) + 1 else 0
  have ha_nonempty (hne : S.Nonempty) :
      a = S.sup (fun x : ℕ => x) + 1 := by
    simp [a, hne]
  have ha_empty (hne : ¬ S.Nonempty) : a = 0 := by
    simp [a, hne]
  refine ⟨a, ?_, ?_⟩
  · intro i hia
    by_contra hlt
    have hi_inactive : exactTransitionEps p i < ε :=
      lt_of_not_ge hlt
    have h_not_active :
        ∀ j ≥ i, ¬ (ε < exactTransitionEps p j) := by
      intro j hij hj_active
      have hanti :
          exactTransitionEps p j ≤ exactTransitionEps p i :=
        exactTransitionEps_antitone_exp hp1 hij
      have hi_le_eps : exactTransitionEps p i ≤ ε :=
        le_of_lt hi_inactive
      have hj_le_eps : exactTransitionEps p j ≤ ε :=
        le_trans hanti hi_le_eps
      exact (not_lt_of_ge hj_le_eps) hj_active
    have ha_le_i : a ≤ i := by
      by_cases hne : S.Nonempty
      · have ha_eq := ha_nonempty hne
        have hsup_le_pred :
            S.sup (fun x : ℕ => x) ≤ i - 1 := by
          apply Finset.sup_le
          intro j hjS
          have hj_lt : j < i := by
            by_contra hj
            have hij : i ≤ j := Nat.le_of_not_gt hj
            have hj_active : ε < exactTransitionEps p j :=
              hfin.mem_toFinset.mp hjS
            exact h_not_active j hij hj_active
          exact Nat.le_pred_of_lt hj_lt
        have hi_pos : 0 < i := by
          obtain ⟨j, hjS⟩ := hne
          have hj_active : ε < exactTransitionEps p j :=
            hfin.mem_toFinset.mp hjS
          have hj_lt : j < i := by
            by_contra hj
            exact h_not_active j (Nat.le_of_not_gt hj) hj_active
          exact lt_of_le_of_lt (Nat.zero_le j) hj_lt
        rw [ha_eq]
        calc
          S.sup (fun x : ℕ => x) + 1 ≤ (i - 1) + 1 :=
            Nat.add_le_add_right hsup_le_pred 1
          _ = i := Nat.sub_add_cancel hi_pos
      · rw [ha_empty hne]
        exact Nat.zero_le i
    exact (not_lt_of_ge ha_le_i) hia
  · intro i hai
    by_contra hlt
    have hi_active : ε < exactTransitionEps p i :=
      lt_of_not_ge hlt
    have hi_S : i ∈ S := hfin.mem_toFinset.mpr hi_active
    have hle_sup : i ≤ S.sup (fun x : ℕ => x) :=
      Finset.le_sup (f := fun x : ℕ => x) hi_S
    have hne : S.Nonempty := ⟨i, hi_S⟩
    have ha_eq := ha_nonempty hne
    have hi_lt_a : i < a := by
      rw [ha_eq]
      exact Nat.lt_succ_of_le hle_sup
    exact (not_lt_of_ge hai) hi_lt_a

theorem exists_globally_optimal_finite_choice
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : FinitePrimeExponentChoice,
      (∀ p ∈ c.primes, ∀ i < c.exponent p,
        ε ≤ exactTransitionEps p i) ∧
      (∀ p ∈ c.primes, ∀ i ≥ c.exponent p,
        exactTransitionEps p i ≤ ε) ∧
      (∀ p : ℕ, Nat.Prime p → p ∉ c.primes →
        ∀ i : ℕ, exactTransitionEps p i ≤ ε) := by
  obtain ⟨B, hB⟩ := outside_prime_inactive ε hε
  let primes : Finset ℕ := (Finset.range B).filter Nat.Prime
  let expFn : ℕ → ℕ := fun p =>
    if hp : Nat.Prime p then
      (exists_local_optimal_exponent ε hε hp).choose
    else
      0
  let c : FinitePrimeExponentChoice :=
    { primes := primes
      exponent := expFn
      prime_mem := fun p hp => (Finset.mem_filter.mp hp).2 }
  refine ⟨c, ?_, ?_, ?_⟩
  · intro p hp i hia
    have hp_prime : Nat.Prime p := c.prime_mem p hp
    have hexp_eq :
        expFn p =
          (exists_local_optimal_exponent ε hε hp_prime).choose := by
      simp [expFn, hp_prime]
    have hia' :
        i < (exists_local_optimal_exponent ε hε hp_prime).choose := by
      simpa [c, expFn, hexp_eq] using hia
    exact
      ((exists_local_optimal_exponent ε hε hp_prime).choose_spec).1 i hia'
  · intro p hp i hai
    have hp_prime : Nat.Prime p := c.prime_mem p hp
    have hexp_eq :
        expFn p =
          (exists_local_optimal_exponent ε hε hp_prime).choose := by
      simp [expFn, hp_prime]
    have hai' :
        (exists_local_optimal_exponent ε hε hp_prime).choose ≤ i := by
      simpa [c, expFn, hexp_eq] using hai
    exact
      ((exists_local_optimal_exponent ε hε hp_prime).choose_spec).2 i hai'
  · intro p hp hp_not_mem i
    have hp_not_lt_B : ¬ p < B := by
      intro hpB
      exact hp_not_mem
        (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hpB, hp⟩)
    exact hB p hp (Nat.not_lt.mp hp_not_lt_B) i

theorem prod_le_prod_nonneg
    {α : Type*} [DecidableEq α]
    (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i)
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
      exact le_rfl
  | @insert a s ha ih =>
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfg_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans hfa hfg_a
      have hf_s : ∀ i ∈ s, 0 ≤ f i :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfg_s : ∀ i ∈ s, f i ≤ g i :=
        fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg hf_s
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      calc
        f a * (∏ i ∈ s, f i) ≤ g a * (∏ i ∈ s, f i) :=
          mul_le_mul_of_nonneg_right hfg_a hprod_nonneg
        _ ≤ g a * (∏ i ∈ s, g i) :=
          mul_le_mul_of_nonneg_left (ih hf_s hfg_s) hga

theorem global_optimality_from_finite_support
    (ε : ℝ) (c : FinitePrimeExponentChoice)
    (h_below : ∀ p ∈ c.primes, ∀ i < c.exponent p,
      ε ≤ exactTransitionEps p i)
    (h_above : ∀ p ∈ c.primes, ∀ i ≥ c.exponent p,
      exactTransitionEps p i ≤ ε)
    (h_outside : ∀ p : ℕ, Nat.Prime p →
      p ∉ c.primes → ∀ i : ℕ, exactTransitionEps p i ≤ ε)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ) :
    (∏ p ∈ S, localFactor ε p (e p)) ≤ choiceObjective ε c := by
  let U : Finset ℕ := c.primes ∪ S
  have hU_primes : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hcp | hsp
    · exact c.prime_mem p hcp
    · exact hS p hsp
  let e_ext : ℕ → ℕ :=
    fun p => if p ∈ c.primes then c.exponent p else 0
  have hS_eq_U :
      (∏ p ∈ S, localFactor ε p (e p)) =
        ∏ p ∈ U, localFactor ε p (if p ∈ S then e p else 0) := by
    calc
      (∏ p ∈ S, localFactor ε p (e p)) =
          ∏ p ∈ S,
            (if p ∈ S then localFactor ε p (e p) else 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [hp]
      _ =
          ∏ p ∈ U,
            (if p ∈ S then localFactor ε p (e p) else 1) := by
        dsimp [U]
        apply Finset.prod_subset Finset.subset_union_right
        intro p hp hp_not_S
        simp [hp_not_S]
      _ =
          ∏ p ∈ U, localFactor ε p (if p ∈ S then e p else 0) := by
        apply Finset.prod_congr rfl
        intro p hp
        by_cases hps : p ∈ S
        · simp [hps]
        · simp [hps, localFactor_zero]
  have hc_eq_U :
      choiceObjective ε c =
        ∏ p ∈ U, localFactor ε p (e_ext p) := by
    rw [choiceObjective]
    calc
      (∏ p ∈ c.primes, localFactor ε p (c.exponent p)) =
          ∏ p ∈ c.primes,
            (if p ∈ c.primes then
              localFactor ε p (c.exponent p) else 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [hp]
      _ =
          ∏ p ∈ U,
            (if p ∈ c.primes then
              localFactor ε p (c.exponent p) else 1) := by
        dsimp [U]
        apply Finset.prod_subset Finset.subset_union_left
        intro p hp hp_not_c
        simp [hp_not_c]
      _ =
          ∏ p ∈ U, localFactor ε p (e_ext p) := by
        apply Finset.prod_congr rfl
        intro p hp
        by_cases hpc : p ∈ c.primes
        · simp [e_ext, hpc]
        · simp [e_ext, hpc, localFactor_zero]
  have hfactor :
      ∀ p ∈ U,
        localFactor ε p (if p ∈ S then e p else 0) ≤
          localFactor ε p (e_ext p) := by
    intro p hpU
    have hp : Nat.Prime p := hU_primes p hpU
    by_cases hps : p ∈ S
    · by_cases hpc : p ∈ c.primes
      · have hmax : LocalMaxAt ε p (c.exponent p) :=
          local_optimality_from_transition_thresholds
            ε (c.prime_mem p hpc) (c.exponent p)
            (h_below p hpc) (h_above p hpc)
        simpa [e_ext, hps, hpc] using hmax (e p)
      · have hmax : LocalMaxAt ε p 0 :=
          zero_optimal_when_threshold_le
            ε hp (h_outside p hp hpc)
        simpa [e_ext, hps, hpc] using hmax (e p)
    · by_cases hpc : p ∈ c.primes
      · have hmax : LocalMaxAt ε p (c.exponent p) :=
          local_optimality_from_transition_thresholds
            ε (c.prime_mem p hpc) (c.exponent p)
            (h_below p hpc) (h_above p hpc)
        simpa [e_ext, hps, hpc, localFactor_zero] using hmax 0
      · simp [e_ext, hps, hpc, localFactor_zero]
  have hnonneg :
      ∀ p ∈ U,
        0 ≤ localFactor ε p (if p ∈ S then e p else 0) := by
    intro p hp
    exact localFactor_nonneg ε
      (Nat.Prime.one_lt (hU_primes p hp)) _
  have hprod :
      (∏ p ∈ U,
        localFactor ε p (if p ∈ S then e p else 0)) ≤
      ∏ p ∈ U, localFactor ε p (e_ext p) :=
    prod_le_prod_nonneg U
      (fun p => localFactor ε p (if p ∈ S then e p else 0))
      (fun p => localFactor ε p (e_ext p))
      hnonneg hfactor
  calc
    (∏ p ∈ S, localFactor ε p (e p)) =
        ∏ p ∈ U, localFactor ε p (if p ∈ S then e p else 0) :=
      hS_eq_U
    _ ≤ ∏ p ∈ U, localFactor ε p (e_ext p) := hprod
    _ = choiceObjective ε c := hc_eq_U.symm

lemma divisorSumNat_prime_pow {p : ℕ}
    (hp : Nat.Prime p) (a : ℕ) :
    divisorSumNat (p ^ a) =
      ∑ j ∈ Finset.range (a + 1), p ^ j := by
  rw [divisorSumNat, Nat.sum_divisors_prime_pow hp]

lemma divisorSumNat_prod_prime_pow
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (e : ℕ → ℕ) :
    divisorSumNat (∏ p ∈ s, p ^ e p) =
      ∏ p ∈ s, ∑ j ∈ Finset.range (e p + 1), p ^ j := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, divisorSumNat_one, Finset.prod_empty]
  | @insert p s hp_not_mem ih =>
      have hp_prime : Nat.Prime p := hs p (Finset.mem_insert_self p s)
      have hs_primes : ∀ q ∈ s, Nat.Prime q :=
        fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop :
          Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.prod_right
        intro q hq
        have hq_prime : Nat.Prime q := hs_primes q hq
        have hpq_ne : p ≠ q := fun h => hp_not_mem (h ▸ hq)
        have hpq : Nat.Coprime p q :=
          hp_prime.coprime_iff_not_dvd.mpr
            (fun hdvd =>
              hpq_ne
                ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hdvd))
        exact hpq.pow_right (e q)
      rw [Finset.prod_insert hp_not_mem,
        Finset.prod_insert hp_not_mem,
        divisorSumNat, Nat.Coprime.sum_divisors_mul hcop]
      have h1 :
          (∑ d ∈ (p ^ e p).divisors, d) =
            divisorSumNat (p ^ e p) := rfl
      have h2 :
          (∑ d ∈ (∏ q ∈ s, q ^ e q).divisors, d) =
            divisorSumNat (∏ q ∈ s, q ^ e q) := rfl
      rw [h1, h2, divisorSumNat_prime_pow hp_prime, ih hs_primes]

lemma divisorSumReal_prod_prime_pow
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (e : ℕ → ℕ) :
    divisorSumReal (∏ p ∈ s, p ^ e p) =
      ∏ p ∈ s, localSigma p (e p) := by
  rw [divisorSumReal_eq_cast,
    divisorSumNat_prod_prime_pow s hs e, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p _hp
  simp only [localSigma, Nat.cast_sum, Nat.cast_pow]

end CAOptimization

namespace RobinBridge

open TransitionCore

structure DecomposedRobinObligations where
  globalCAObj : ℕ → ℝ
  ca_dominates_divisor_ratio :
    ∀ n : ℕ, 5040 < n →
      divisorSumReal n / (n : ℝ) ≤ globalCAObj n
  mertens_loglog_bound :
    ∀ n : ℕ, 5040 < n →
      globalCAObj n <
        Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (n : ℝ))

theorem robin_from_decomposed_obligations
    (H : DecomposedRobinObligations) :
    ∀ n : ℕ, 5040 < n → RobinInequality n := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have h_div :
      divisorSumReal n / (n : ℝ) <
        Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (n : ℝ)) :=
    lt_of_le_of_lt
      (H.ca_dominates_divisor_ratio n hn)
      (H.mertens_loglog_bound n hn)
  rw [RobinInequality]
  calc
    divisorSumReal n =
        (divisorSumReal n / (n : ℝ)) * (n : ℝ) :=
      (div_mul_cancel₀ (divisorSumReal n) hn_pos.ne').symm
    _ <
        (Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (n : ℝ))) * (n : ℝ) :=
      mul_lt_mul_of_pos_right h_div hn_pos
    _ =
        Real.exp Real.eulerMascheroniConstant *
          (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      ring

end RobinBridge

end

end UnifiedRHCriteria3_Milestone1

#print axioms UnifiedRHCriteria3_Milestone1.TransitionCore.active_transitions_finite
#print axioms UnifiedRHCriteria3_Milestone1.TransitionCore.outside_prime_inactive
#print axioms UnifiedRHCriteria3_Milestone1.CAOptimization.exists_local_optimal_exponent
#print axioms UnifiedRHCriteria3_Milestone1.CAOptimization.exists_globally_optimal_finite_choice
#print axioms UnifiedRHCriteria3_Milestone1.CAOptimization.global_optimality_from_finite_support
