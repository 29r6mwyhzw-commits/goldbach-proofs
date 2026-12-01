import Mathlib
import Conjectures.Cuts.Task0b1b6b5438d48e6ec02b6121

namespace Conjectures.Goldbach.PacketHalfLevelAudit

open LongLag0b
noncomputable section

open Classical in
def auditHitset (n : ℕ) : Finset ℕ := hit (L n) ((L n : ℝ) / 2)

theorem audit_hit_half : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
    ((hit m ((m : ℝ) / 2)).card : ℝ) ≤ C * (16 / 9 : ℝ) ^ m := by
  refine ⟨Real.exp 7, Real.exp_pos _, fun m => ?_⟩
  have hsub : hit m ((m : ℝ) / 2) ⊆ hit m ((m : ℝ) / 2 - 1) := by
    intro k hk
    obtain ⟨hk, t, ht, hP⟩ := mem_hit.mp hk
    exact mem_hit.mpr ⟨hk, t, ht, by linarith⟩
  have hcard : ((hit m ((m : ℝ) / 2)).card : ℝ) ≤
      ((hit m ((m : ℝ) / 2 - 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans ((cb_hit m).trans_eq (by rw [← mul_pow]; norm_num))

theorem audit_half_area (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t) ≤
      Real.exp (-(L n : ℝ) / 8) := by
  exact Conjectures.Goldbach.PacketEnergyFromRationalRegions_aux.GoldbachPacket.maskedArea n

theorem audit_centre_count (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2) ≤ ε := by
  obtain ⟨N, hN⟩ := res_count ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h0 : 0 ≤ (∑ q ∈ Finset.Icc 2 (Q n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
        (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) := by positivity
  have hsub : Finset.Ioc ((Q n) ^ 2) (R n) ⊆ Finset.Ioc (Q n) (R n) := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq
    have hQ : Q n ≤ (Q n) ^ 2 := Nat.le_self_pow (by norm_num) _
    exact Finset.mem_Ioc.mpr ⟨by omega, h2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => by positivity : ∀ q ∈ Finset.Ioc (Q n) (R n),
      q ∉ Finset.Ioc ((Q n) ^ 2) (R n) →
      0 ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2)
  linarith [hN n hn]

theorem audit_far (n q a k : ℕ) (hR : 6 ≤ R n) (hq : 1 ≤ q)
    (h5 : ∀ t ∈ J (L n) k, |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((R n : ℝ) + 1)))
    (hfar : ∀ t ∈ J (L n) k, 1 / (64 * (2 : ℝ) ^ L n) ≤ |t - (a : ℝ) / (q : ℝ)|) :
    (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n), ‖mdl n q a t‖ ^ 2) ≤
      1024 * (2 : ℝ) ^ L n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hlohi : (k : ℝ) / (2 : ℝ) ^ L n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ L n :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hRR : (6 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hR
  have hhalf : 3 / ((q : ℝ) * ((R n : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb : ∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ L n) (((k : ℝ) + 1) / (2 : ℝ) ^ L n),
      ‖mdl n q a t‖ ^ 2 ≤ 1024 * ((2 : ℝ) ^ L n) ^ 2 := by
    intro t ht
    have hd := hfar t ht
    have hd0 : (0 : ℝ) < 1 / (64 * (2 : ℝ) ^ L n) := by positivity
    have hβ0 : t - (a : ℝ) / (q : ℝ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hd
      linarith
    have hβ1 : |t - (a : ℝ) / (q : ℝ)| < 1 / 2 := lt_of_le_of_lt (h5 t ht) hhalf
    have hk1 := ml_kern_bound n _ hβ0 hβ1
    have hk2 : ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ≤ 32 * (2 : ℝ) ^ L n := by
      refine le_trans hk1 ?_
      rw [div_le_iff₀ (by positivity)]
      have h64 : 1 / (64 * (2 : ℝ) ^ L n) * (64 * (2 : ℝ) ^ L n) = 1 := by
        field_simp
      nlinarith
    have hk3 : ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 ≤ (32 * (2 : ℝ) ^ L n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk2 2
    rw [ml_mdl_sq]
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2
        ≤ 1 * (32 * (2 : ℝ) ^ L n) ^ 2 :=
          mul_le_mul (ml_coef_le q hq) hk3 (by positivity) (by norm_num)
      _ = 1024 * ((2 : ℝ) ^ L n) ^ 2 := by ring
  have hc : Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) := ((mdl_continuous n q a).norm).pow 2
  calc (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n), ‖mdl n q a t‖ ^ 2)
      ≤ ∫ _t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
          1024 * ((2 : ℝ) ^ L n) ^ 2 :=
        intervalIntegral.integral_mono_on hlohi (hc.intervalIntegrable _ _)
          intervalIntegrable_const hb
    _ = (((k : ℝ) + 1) / (2 : ℝ) ^ L n - (k : ℝ) / (2 : ℝ) ^ L n) *
          (1024 * ((2 : ℝ) ^ L n) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 1024 * (2 : ℝ) ^ L n := by
        field_simp
        ring

theorem audit_centre (n k : ℕ) (c : ℝ) (hk : k ∈ auditHitset n)
    (hnear : ∃ t ∈ J (L n) k, |t - c| < 1 / (64 * (2 : ℝ) ^ L n)) :
    (L n : ℝ) / 2 - 13 < P (L n) c := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hk' : k ∈ hit (L n) ((L n : ℝ) / 2) := hk
  rw [mem_hit] at hk'
  obtain ⟨_, s, hs, hPs⟩ := hk'
  obtain ⟨t, ht, hd⟩ := hnear
  rw [mem_J] at hs ht
  have e : ((k : ℝ) + 1) / (2 : ℝ) ^ L n = (k : ℝ) / (2 : ℝ) ^ L n + 1 / (2 : ℝ) ^ L n := by ring
  have hts : |t - s| ≤ 1 / (2 : ℝ) ^ L n := by
    rw [abs_le]
    constructor
    · linarith [ht.1, hs.2]
    · linarith [ht.2, hs.1]
  have hcs : |c - s| ≤ 1 / (64 * (2 : ℝ) ^ L n) + 1 / (2 : ℝ) ^ L n := by
    have h1 : c - s = (c - t) + (t - s) := by ring
    rw [h1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_sub_comm c t]
    linarith
  have hlip := hc_lip (L n) c s
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hc0 : (0 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (L n + 1) := by positivity
  have h2 : 2 * Real.pi * (2 : ℝ) ^ (L n + 1) * |c - s| ≤
      2 * Real.pi * (2 : ℝ) ^ (L n + 1) *
        (1 / (64 * (2 : ℝ) ^ L n) + 1 / (2 : ℝ) ^ L n) :=
    mul_le_mul_of_nonneg_left hcs hc0
  have h3 : 2 * Real.pi * (2 : ℝ) ^ (L n + 1) *
      (1 / (64 * (2 : ℝ) ^ L n) + 1 / (2 : ℝ) ^ L n) = 65 / 16 * Real.pi := by
    rw [pow_succ]
    field_simp
    ring
  have h4 : |P (L n) c - P (L n) s| < 13 := by
    have h5 : 65 / 16 * Real.pi < 13 := by linarith
    linarith
  rw [abs_lt] at h4
  linarith [h4.1]

set_option maxHeartbeats 800000 in
theorem audit_model_large (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ qf af : ℕ → ℕ,
    (∀ k ∈ auditHitset n, 1 ≤ qf k ∧ qf k ≤ R n ∧ af k ≤ qf k ∧ (af k).Coprime (qf k) ∧
      ∀ t ∈ J (L n) k,
        |t - (af k : ℝ) / (qf k : ℝ)| ≤ 3 / ((qf k : ℝ) * ((R n : ℝ) + 1))) →
    (∑ k ∈ (auditHitset n).filter (fun k => (Q n) ^ 2 < qf k),
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖mdl n (qf k) (af k) t‖ ^ 2) ≤ ε * (n : ℝ) := by
  classical
  obtain ⟨Ch, hCh, hcard⟩ := audit_hit_half
  obtain ⟨N1, hcc⟩ := audit_centre_count (ε / 12) (by positivity)
  have hu : Filter.Tendsto (fun m : ℕ => (8 / 9 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp
    (hu.eventually_lt_const (show (0 : ℝ) < ε / (2 * (1024 * Ch)) by positivity))
  refine ⟨max (max N1 (4 ^ m0)) 1296, fun n hn qf af hqa => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hN1, hNm⟩, hn1296⟩ := hn
  have hn4 : 4 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hR6 : 6 ≤ R n := by
    unfold R
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hLm : m0 ≤ L n := gl_L_ge n m0 hNm
  have h4L : (4 : ℝ) ^ L n ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn4
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  -- names
  obtain ⟨Ik, hIk⟩ : ∃ Ik : ℕ → ℝ, ∀ k, Ik k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖mdl n (qf k) (af k) t‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ q, W q =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hW0 : ∀ q, 0 ≤ W q := by
    intro q
    rw [hW q]
    positivity
  obtain ⟨H, hH⟩ : ∃ H : Finset ℕ, H = (auditHitset n).filter (fun k => (Q n) ^ 2 < qf k) :=
    ⟨_, rfl⟩
  rw [Finset.sum_congr rfl (fun k _ => (hIk k).symm), ← hH]
  have hHsub : ∀ k ∈ H, k ∈ auditHitset n ∧ (Q n) ^ 2 < qf k := by
    intro k hk
    rw [hH] at hk
    exact Finset.mem_filter.mp hk
  obtain ⟨near, hnear⟩ : ∃ near : ℕ → Prop, ∀ k, near k ↔
      ∃ t ∈ J (L n) k, |t - (af k : ℝ) / (qf k : ℝ)| < 1 / (64 * (2 : ℝ) ^ L n) :=
    ⟨_, fun _ => Iff.rfl⟩
  -- far cells
  have hfar : ∀ k ∈ H.filter (fun k => ¬ near k), Ik k ≤ 1024 * (2 : ℝ) ^ L n := by
    intro k hk
    obtain ⟨hkH, hnn⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, _, _, _, h5⟩ := hqa k (hHsub k hkH).1
    rw [hIk k]
    apply audit_far n (qf k) (af k) k hR6 h1 h5
    intro t ht
    by_contra hlt
    exact hnn ((hnear k).mpr ⟨t, ht, not_le.mp hlt⟩)
  have hfarsum : (∑ k ∈ H.filter (fun k => ¬ near k), Ik k) ≤ ε / 2 * (n : ℝ) := by
    have h1 := Finset.sum_le_card_nsmul _ _ _ hfar
    rw [nsmul_eq_mul] at h1
    have h2 : ((H.filter (fun k => ¬ near k)).card : ℝ) ≤ Ch * (16 / 9 : ℝ) ^ (L n) := by
      have h3 : (H.filter (fun k => ¬ near k)).card ≤ (auditHitset n).card := by
        apply Finset.card_le_card
        intro k hk
        exact (hHsub k (Finset.mem_filter.mp hk).1).1
      have h4 : ((auditHitset n).card : ℝ) ≤ Ch * (16 / 9 : ℝ) ^ (L n) := hcard (L n)
      exact le_trans (by exact_mod_cast h3) h4
    have h5 := hm0 (L n) hLm
    have h6 : (16 / 9 : ℝ) ^ (L n) * (2 : ℝ) ^ L n = (8 / 9 : ℝ) ^ (L n) * (4 : ℝ) ^ L n := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    calc (∑ k ∈ H.filter (fun k => ¬ near k), Ik k)
        ≤ ((H.filter (fun k => ¬ near k)).card : ℝ) * (1024 * (2 : ℝ) ^ L n) := h1
      _ ≤ (Ch * (16 / 9 : ℝ) ^ (L n)) * (1024 * (2 : ℝ) ^ L n) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1024 * Ch * ((16 / 9 : ℝ) ^ (L n) * (2 : ℝ) ^ L n) := by ring
      _ = 1024 * Ch * ((8 / 9 : ℝ) ^ (L n) * (4 : ℝ) ^ L n) := by rw [h6]
      _ ≤ 1024 * Ch * (ε / (2 * (1024 * Ch)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h5.le h4L (by positivity) (by positivity)) (by positivity)
      _ = ε / 2 * (n : ℝ) := by
          field_simp
  -- near cells
  have hnearI : ∀ k ∈ H.filter (fun k => near k), Ik k ≤ W (qf k) * ((n : ℝ) + 1) := by
    intro k _
    rw [hIk k, hW (qf k)]
    exact ml_near n (qf k) (af k) k
  obtain ⟨Cset, hCset⟩ : ∃ Cset : ℕ → Finset ℕ, ∀ q, Cset q =
      (Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧
        (L n : ℝ) / 2 - 13 < P (L n) ((a : ℝ) / (q : ℝ))) := ⟨_, fun _ => rfl⟩
  have hcntdef : ∀ q, cnt2 n q = (Cset q).card := by
    intro q
    rw [hCset q]
    rfl
  obtain ⟨T, hT⟩ : ∃ T : Finset (Σ _ : ℕ, ℕ),
      T = (Finset.Ioc ((Q n) ^ 2) (R n)).sigma Cset := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → (Σ _ : ℕ, ℕ), ∀ k, g k = ⟨qf k, af k⟩ := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ k ∈ H.filter (fun k => near k), g k ∈ T := by
    intro k hk
    obtain ⟨hkH, hnk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkhit, hlarge⟩ := hHsub k hkH
    obtain ⟨_, h2, h3, h4, _⟩ := hqa k hkhit
    rw [hT, hg k, Finset.mem_sigma]
    refine ⟨Finset.mem_Ioc.mpr ⟨hlarge, h2⟩, ?_⟩
    show af k ∈ Cset (qf k)
    rw [hCset (qf k), Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h4, audit_centre n k _ hkhit ((hnear k).mp hnk)⟩
  have hfib : ∀ j ∈ T, ((H.filter (fun k => near k)).filter (fun k => g k = j)).card ≤ 3 := by
    intro j _
    rcases Finset.eq_empty_or_nonempty
      ((H.filter (fun k => near k)).filter (fun k => g k = j)) with hemp | ⟨k1, hk1⟩
    · rw [hemp, Finset.card_empty]
      omega
    · have hprop : ∀ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j),
          (k : ℝ) < (2 : ℝ) ^ L n * ((j.2 : ℝ) / (j.1 : ℝ)) + 1 / 16 ∧
            (2 : ℝ) ^ L n * ((j.2 : ℝ) / (j.1 : ℝ)) - 1 / 16 - 1 < (k : ℝ) := by
        intro k hk
        obtain ⟨hk', hgk⟩ := Finset.mem_filter.mp hk
        obtain ⟨_, hnk⟩ := Finset.mem_filter.mp hk'
        have hn' := (hnear k).mp hnk
        have hq : qf k = j.1 := by rw [← hgk, hg k]
        have ha : af k = j.2 := by rw [← hgk, hg k]
        rw [hq, ha] at hn'
        apply ml_range (L n) k
        obtain ⟨t, ht, hd⟩ := hn'
        refine ⟨t, ht, hd.trans_le ?_⟩
        have hp : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have h1 := hprop k1 hk1
      have hsub : (H.filter (fun k => near k)).filter (fun k => g k = j) ⊆
          Finset.Icc (k1 - 1) (k1 + 1) := by
        intro k hk
        have h2 := hprop k hk
        have h3 : (k : ℝ) < (k1 : ℝ) + 2 := by linarith [h2.1, h1.2]
        have h4 : (k1 : ℝ) < (k : ℝ) + 2 := by linarith [h1.1, h2.2]
        have h5 : k < k1 + 2 := by exact_mod_cast h3
        have h6 : k1 < k + 2 := by exact_mod_cast h4
        rw [Finset.mem_Icc]
        omega
      have h7 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h7
      omega
  have hnearsum : (∑ k ∈ H.filter (fun k => near k), W (qf k)) ≤ ε / 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun k => W (qf k))]
    have h1 : ∀ j ∈ T, (∑ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j),
        W (qf k)) ≤ 3 * W j.1 := by
      intro j hj
      have h2 : (∑ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j), W (qf k)) =
          ∑ _k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j), W j.1 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hgk := (Finset.mem_filter.mp hk).2
        have hq : qf k = j.1 := by rw [← hgk, hg k]
        rw [hq]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
      have h3 : (((H.filter (fun k => near k)).filter (fun k => g k = j)).card : ℝ) ≤ 3 := by
        exact_mod_cast hfib j hj
      exact mul_le_mul_of_nonneg_right h3 (hW0 _)
    have h4 : (∑ j ∈ T, 3 * W j.1) =
        3 * ∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2 := by
      rw [hT, Finset.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      show (∑ _s ∈ Cset q, 3 * W q) =
        3 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
          ((q.totient : ℕ) : ℝ) ^ 2)
      rw [Finset.sum_const, nsmul_eq_mul, hcntdef q, hW q]
      ring
    calc (∑ j ∈ T, ∑ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j), W (qf k))
        ≤ ∑ j ∈ T, 3 * W j.1 := Finset.sum_le_sum h1
      _ = 3 * ∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2 := h4
      _ ≤ 3 * (ε / 12) := mul_le_mul_of_nonneg_left (hcc n hN1) (by norm_num)
      _ = ε / 4 := by ring
  have hnearsum2 : (∑ k ∈ H.filter (fun k => near k), Ik k) ≤ ε / 2 * (n : ℝ) := by
    calc (∑ k ∈ H.filter (fun k => near k), Ik k)
        ≤ ∑ k ∈ H.filter (fun k => near k), W (qf k) * ((n : ℝ) + 1) :=
          Finset.sum_le_sum hnearI
      _ = (∑ k ∈ H.filter (fun k => near k), W (qf k)) * ((n : ℝ) + 1) := by
          rw [Finset.sum_mul]
      _ ≤ ε / 4 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hnearsum (by positivity)
      _ ≤ ε / 2 * (n : ℝ) := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not H (fun k => near k) Ik]
  linarith

end
end Conjectures.Goldbach.PacketHalfLevelAudit
