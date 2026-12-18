import Mathlib
import Target

private lemma mem_S_of_dvd_mul (S : AddSubmonoid ℕ) (m : ℕ) (hm : m ∈ S) (q : ℕ) :
    q * m ∈ S := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul]
    exact S.add_mem ih hm

private lemma zero_mod_mem_S (S : AddSubmonoid ℕ) (m : ℕ) (hm : m ∈ S) {n : ℕ}
    (hmod : n % m = 0) : n ∈ S := by
  have hdiv : n = (n / m) * m := by
    have := Nat.div_add_mod' n m
    omega
  rw [hdiv]
  exact mem_S_of_dvd_mul S m hm (n / m)

private lemma sub_subset_normalized_ideal (S : AddSubmonoid ℕ) (I : Set ℕ)
    (hI : casabellaQ63IsNormalizedIdeal S I) : ∀ n ∈ S, n ∈ I := by
  intro n hn
  simpa using hI.2 0 hI.1 n hn

private lemma lower_bound_mem_antichain_sizes (S : AddSubmonoid ℕ) (m : ℕ)
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m) :
    Nat.choose (m - 1) ((m - 1) / 2) ∈ casabellaQ63AntichainSizes S := by
  classical
  let k := (m - 1) / 2
  let f : Finset (Fin (m - 1)) → Set ℕ :=
    fun T => {n : ℕ | n = 0 ∨ m ≤ n ∨ ∃ i ∈ T, n = i.val + 1}
  have hf_ideal : ∀ T, casabellaQ63IsNormalizedIdeal S (f T) := by
    intro T
    refine ⟨Or.inl rfl, ?_⟩
    intro a ha s hs
    by_cases hs0 : s = 0
    · simpa [hs0] using ha
    · have hms : m ≤ s := hm.2 ⟨Nat.pos_of_ne_zero hs0, hs⟩
      exact Or.inr (Or.inl (by omega))
  have hf_mem : ∀ T (i : Fin (m - 1)), i.val + 1 ∈ f T ↔ i ∈ T := by
    intro T i
    constructor
    · rintro (h0 | hm_le | ⟨j, hj, hij⟩)
      · omega
      · omega
      · have : i = j := Fin.ext (by omega)
        rwa [this]
    · intro hi
      exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
  have hf_sub : ∀ T₁ T₂, f T₁ ⊆ f T₂ → T₁ ⊆ T₂ := by
    intro T₁ T₂ hsub i hi
    exact (hf_mem T₂ i).mp (hsub ((hf_mem T₁ i).mpr hi))
  have hf_inj : Function.Injective f := by
    intro T₁ T₂ hEq
    exact Finset.Subset.antisymm (hf_sub T₁ T₂ (hEq ▸ subset_rfl))
      (hf_sub T₂ T₁ (hEq.symm ▸ subset_rfl))
  let P : Finset (Finset (Fin (m - 1))) := Finset.powersetCard k Finset.univ
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective P hf_inj, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
  · intro I hI
    rcases Finset.mem_image.mp hI with ⟨T, _, rfl⟩
    exact hf_ideal T
  · intro I hI J hJ hne hsub
    rcases Finset.mem_image.mp hI with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hJ with ⟨T₂, hT₂, rfl⟩
    have hsubT : T₁ ⊆ T₂ := hf_sub T₁ T₂ hsub
    have hc₁ : T₁.card = k := (Finset.mem_powersetCard.mp hT₁).2
    have hc₂ : T₂.card = k := (Finset.mem_powersetCard.mp hT₂).2
    have hEqT : T₁ = T₂ := Finset.eq_of_subset_of_card_le hsubT (by omega)
    exact hne (congrArg f hEqT)

private lemma residue_gap_iff_lt (S : AddSubmonoid ℕ) (m : ℕ)
    (hfin : Set.Finite {n : ℕ | n ∉ S})
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m)
    (i : Fin (m - 1)) (q : ℕ) :
    (i.val + 1) + q * m ∉ S ↔ q < casabellaQ63ResidueGapCount S m (i.val + 1) := by
  classical
  have hm_pos : 0 < m := hm.1.1
  have hm_mem : m ∈ S := hm.1.2
  let r := i.val + 1
  have hr_lt : r < m := by omega
  let Q : Set ℕ := {q : ℕ | r + q * m ∉ S}
  let G : Set ℕ := {n : ℕ | n ∉ S ∧ n % m = r}
  have hG_fin : G.Finite := hfin.subset (fun n hn => hn.1)
  have hQ_eq : Q = (fun q => r + q * m) ⁻¹' G := by
    ext x
    simp [Q, G, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  have hQ_fin : Q.Finite := by
    rw [hQ_eq]
    refine hG_fin.preimage ?_
    intro q₁ _ q₂ _ hEq
    dsimp only at hEq
    exact Nat.eq_of_mul_eq_mul_right hm_pos (by omega)
  have hcard_eq : hQ_fin.toFinset.card = casabellaQ63ResidueGapCount S m r := by
    unfold casabellaQ63ResidueGapCount
    have hcardG : Nat.card {n : ℕ // n ∉ S ∧ n % m = r} = hG_fin.toFinset.card := by
      rw [← Set.ncard_coe_finset hG_fin.toFinset]
      have hset : (hG_fin.toFinset : Set ℕ) = G := Set.Finite.coe_toFinset hG_fin
      rw [hset]
      exact (Set.ncard_def G).symm
    rw [hcardG]
    refine Finset.card_bij (fun q _ => r + q * m) ?_ ?_ ?_
    · intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      refine ⟨hx, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    · intro q₁ _ q₂ _ hEq
      exact Nat.eq_of_mul_eq_mul_right hm_pos (by omega)
    · intro n hn
      rw [Set.Finite.mem_toFinset] at hn
      have hmod : n % m = r := hn.2
      have hdecomp : r + (n / m) * m = n := by
        have := Nat.div_add_mod' n m
        omega
      refine ⟨n / m, ?_, hdecomp⟩
      rw [Set.Finite.mem_toFinset]
      simpa [Q, hdecomp] using hn.1
  have hdown : ∀ q₁ q₂, q₁ ≤ q₂ → q₂ ∈ hQ_fin.toFinset → q₁ ∈ hQ_fin.toFinset := by
    intro q₁ q₂ hle hq₂
    rw [Set.Finite.mem_toFinset] at hq₂ ⊢
    intro hmem
    apply hq₂
    have hEq : r + q₂ * m = (r + q₁ * m) + (q₂ - q₁) * m := by
      have : q₂ * m = q₁ * m + (q₂ - q₁) * m := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
      omega
    rw [hEq]
    exact S.add_mem hmem (mem_S_of_dvd_mul S m hm_mem (q₂ - q₁))
  rw [← hcard_eq]
  constructor
  · intro hq
    have hq_mem : q ∈ hQ_fin.toFinset := (Set.Finite.mem_toFinset hQ_fin).mpr hq
    have hsub : Finset.range (q + 1) ⊆ hQ_fin.toFinset := by
      intro x hx
      rw [Finset.mem_range] at hx
      exact hdown x q (by omega) hq_mem
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hnot
    have hq_not : q ∉ hQ_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      simpa [Q] using hnot
    have hsub : hQ_fin.toFinset ⊆ Finset.range q := by
      intro x hx
      rw [Finset.mem_range]
      by_contra hge
      exact hq_not (hdown q x (by omega) hx)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega

private lemma genus_eq_sum_residue_gaps (S : AddSubmonoid ℕ) (m : ℕ)
    (hfin : Set.Finite {n : ℕ | n ∉ S})
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m) :
    casabellaQ63Genus S =
      ∑ i : Fin (m - 1), casabellaQ63ResidueGapCount S m (i.val + 1) := by
  classical
  have hm_pos : 0 < m := hm.1.1
  have hm_mem : m ∈ S := hm.1.2
  have hgenus : casabellaQ63Genus S = hfin.toFinset.card := by
    unfold casabellaQ63Genus
    rw [← Set.ncard_coe_finset hfin.toFinset]
    have hset : (hfin.toFinset : Set ℕ) = {n : ℕ | n ∉ S} := Set.Finite.coe_toFinset hfin
    rw [hset]
    exact (Set.ncard_def {n : ℕ | n ∉ S}).symm
  rw [hgenus]
  have hpart : ∀ i : Fin (m - 1),
      casabellaQ63ResidueGapCount S m (i.val + 1) =
        (hfin.toFinset.filter (fun n => n % m = i.val + 1)).card := by
    intro i
    unfold casabellaQ63ResidueGapCount
    let G : Set ℕ := {n : ℕ | n ∉ S ∧ n % m = i.val + 1}
    have hG_eq : ((hfin.toFinset.filter (fun n => n % m = i.val + 1) : Finset ℕ) : Set ℕ) = G := by
      ext n
      simp [G, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, hG_eq]
    exact (Set.ncard_def G).symm
  simp_rw [hpart]
  rw [← Finset.card_biUnion]
  · congr 1
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hn
      have hnS : n ∉ S := (Set.Finite.mem_toFinset hfin).mp hn
      have hmod0 : n % m ≠ 0 := fun h0 => hnS (zero_mod_mem_S S m hm_mem h0)
      have hmodlt : n % m < m := Nat.mod_lt n hm_pos
      refine ⟨⟨n % m - 1, by omega⟩, hn, ?_⟩
      dsimp only
      omega
    · rintro ⟨_, hn, _⟩
      exact hn
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [Finset.mem_filter] at hni hnj
    exact hij (Fin.ext (by omega))

private noncomputable def idealProfile (S : AddSubmonoid ℕ) (m : ℕ) (I : Set ℕ)
    (i : Fin (m - 1)) : ℕ := by
  classical
  exact ((Finset.range (casabellaQ63ResidueGapCount S m (i.val + 1))).filter
    (fun q => (i.val + 1) + q * m ∈ I)).card

private lemma idealProfile_le (S : AddSubmonoid ℕ) (m : ℕ) (I : Set ℕ) (i : Fin (m - 1)) :
    idealProfile S m I i ≤ casabellaQ63ResidueGapCount S m (i.val + 1) := by
  classical
  unfold idealProfile
  calc ((Finset.range (casabellaQ63ResidueGapCount S m (i.val + 1))).filter _).card
      ≤ (Finset.range (casabellaQ63ResidueGapCount S m (i.val + 1))).card := Finset.card_filter_le _ _
    _ = casabellaQ63ResidueGapCount S m (i.val + 1) := Finset.card_range _

private lemma idealProfile_subset_iff (S : AddSubmonoid ℕ) (m : ℕ)
    (hfin : Set.Finite {n : ℕ | n ∉ S})
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m)
    {I J : Set ℕ}
    (hI : casabellaQ63IsNormalizedIdeal S I)
    (hJ : casabellaQ63IsNormalizedIdeal S J) :
    I ⊆ J ↔ ∀ i : Fin (m - 1), idealProfile S m I i ≤ idealProfile S m J i := by
  classical
  have hm_pos : 0 < m := hm.1.1
  have hm_mem : m ∈ S := hm.1.2
  constructor
  · intro hsub i
    unfold idealProfile
    refine Finset.card_le_card ?_
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hsub hq.2⟩
  · intro hle n hnI
    by_cases hnS : n ∈ S
    · exact sub_subset_normalized_ideal S J hJ n hnS
    · have hmod0 : n % m ≠ 0 := fun h0 => hnS (zero_mod_mem_S S m hm_mem h0)
      have hmodlt : n % m < m := Nat.mod_lt n hm_pos
      let i : Fin (m - 1) := ⟨n % m - 1, by omega⟩
      let q := n / m
      have hdecomp : (i.val + 1) + q * m = n := by
        have := Nat.div_add_mod' n m
        change (n % m - 1 + 1) + (n / m) * m = n
        omega
      have hq_lt : q < casabellaQ63ResidueGapCount S m (i.val + 1) := by
        rw [← residue_gap_iff_lt S m hfin hm i q, hdecomp]
        exact hnS
      let k := casabellaQ63ResidueGapCount S m (i.val + 1)
      have hI_ge : k - q ≤ idealProfile S m I i := by
        unfold idealProfile
        have hsub : Finset.Ico q k ⊆
            (Finset.range k).filter (fun q' => (i.val + 1) + q' * m ∈ I) := by
          intro q' hq'
          rw [Finset.mem_Ico] at hq'
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨hq'.2, ?_⟩
          have hEq : (i.val + 1) + q' * m = n + (q' - q) * m := by
            have : q' * m = q * m + (q' - q) * m := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' hq'.1]
            omega
          rw [hEq]
          exact hI.2 n hnI ((q' - q) * m) (mem_S_of_dvd_mul S m hm_mem (q' - q))
        have := Finset.card_le_card hsub
        simpa [Nat.card_Ico] using this
      by_contra hnJ
      have hJ_le : idealProfile S m J i ≤ k - (q + 1) := by
        unfold idealProfile
        have hsub : (Finset.range k).filter (fun q' => (i.val + 1) + q' * m ∈ J) ⊆
            Finset.Ico (q + 1) k := by
          intro q' hq'
          simp only [Finset.mem_filter, Finset.mem_range] at hq'
          rw [Finset.mem_Ico]
          refine ⟨?_, hq'.1⟩
          by_contra hlt
          have hq'le : q' ≤ q := by omega
          apply hnJ
          have hEq : n = ((i.val + 1) + q' * m) + (q - q') * m := by
            have : q * m = q' * m + (q - q') * m := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' hq'le]
            omega
          rw [hEq]
          exact hJ.2 _ hq'.2 _ (mem_S_of_dvd_mul S m hm_mem (q - q'))
        have := Finset.card_le_card hsub
        simpa [Nat.card_Ico] using this
      have := hle i
      omega

private structure SymChain (n : ℕ) (k : Fin n → ℕ) where
  len : ℕ
  hlen : 0 < len
  startRank : ℕ
  hsym : 2 * startRank + len - 1 = ∑ i, k i
  elem : Fin len → (Fin n → ℕ)
  hmem : ∀ j i, elem j i ≤ k i
  hrank : ∀ j, (∑ i, elem j i) = startRank + j.val
  hmono : ∀ j₁ j₂, j₁ ≤ j₂ → ∀ i, elem j₁ i ≤ elem j₂ i

private structure BoxSCD (n : ℕ) (k : Fin n → ℕ) where
  Idx : Type
  chain : Idx → SymChain n k
  cover : ∀ x : Fin n → ℕ, (∀ i, x i ≤ k i) →
    ∃ (c : Idx) (j : Fin (chain c).len), (chain c).elem j = x
  disjoint : ∀ c₁ c₂ j₁ j₂, (chain c₁).elem j₁ = (chain c₂).elem j₂ → c₁ = c₂

private def hookChain {n : ℕ} (k : Fin (n + 1) → ℕ)
    (C : SymChain n (Fin.tail k))
    (s : Fin (min C.len (k 0 + 1))) : SymChain (n + 1) k :=
  have hsL : s.val < C.len := lt_of_lt_of_le s.isLt (Nat.min_le_left _ _)
  have hsd : s.val ≤ k 0 := Nat.lt_succ_iff.mp (lt_of_lt_of_le s.isLt (Nat.min_le_right _ _))
  { len := C.len + k 0 - 2 * s.val
    hlen := by omega
    startRank := C.startRank + s.val
    hsym := by
      have hsum : ∑ i : Fin (n + 1), k i = k 0 + ∑ i : Fin n, Fin.tail k i :=
        Fin.sum_univ_succ k
      have hCsym := C.hsym
      have hCL := C.hlen
      omega
    elem := fun p =>
      if hp : p.val ≤ C.len - 1 - s.val then
        Fin.cons s.val (C.elem ⟨p.val, by omega⟩)
      else
        Fin.cons (s.val + (p.val - (C.len - 1 - s.val))) (C.elem ⟨C.len - 1 - s.val, by omega⟩)
    hmem := by
      intro p i
      split_ifs with hp
      · refine Fin.cases ?_ ?_ i
        · simpa using hsd
        · intro i'
          simp only [Fin.cons_succ]
          exact C.hmem ⟨p.val, by omega⟩ i'
      · refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          have hpLt := p.isLt
          omega
        · intro i'
          simp only [Fin.cons_succ]
          exact C.hmem ⟨C.len - 1 - s.val, by omega⟩ i'
    hrank := by
      intro p
      split_ifs with hp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have := C.hrank ⟨p.val, by omega⟩
        dsimp only at this
        omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have := C.hrank ⟨C.len - 1 - s.val, by omega⟩
        dsimp only at this
        omega
    hmono := by
      intro p₁ p₂ hle i
      split_ifs with hp₁ hp₂ hp₂
      · refine Fin.cases ?_ ?_ i
        · simp
        · intro i'
          simp only [Fin.cons_succ]
          exact C.hmono ⟨p₁.val, by omega⟩ ⟨p₂.val, by omega⟩ hle i'
      · refine Fin.cases ?_ ?_ i
        · simp
        · intro i'
          simp only [Fin.cons_succ]
          exact C.hmono ⟨p₁.val, by omega⟩ ⟨C.len - 1 - s.val, by omega⟩ hp₁ i'
      · omega
      · refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          have : p₁.val ≤ p₂.val := hle
          omega
        · intro i'
          simp }

private lemma hookChain_elem_left {n : ℕ} (k : Fin (n + 1) → ℕ)
    (C : SymChain n (Fin.tail k)) (s : Fin (min C.len (k 0 + 1)))
    (p : Fin (hookChain k C s).len) (hp : p.val ≤ C.len - 1 - s.val)
    (hpL : p.val < C.len) :
    (hookChain k C s).elem p = Fin.cons s.val (C.elem ⟨p.val, hpL⟩) := by
  unfold hookChain
  simp only [hp, ↓reduceDIte]

private lemma hookChain_elem_right {n : ℕ} (k : Fin (n + 1) → ℕ)
    (C : SymChain n (Fin.tail k)) (s : Fin (min C.len (k 0 + 1)))
    (p : Fin (hookChain k C s).len) (hp : ¬ p.val ≤ C.len - 1 - s.val)
    (hsL : C.len - 1 - s.val < C.len) :
    (hookChain k C s).elem p =
      Fin.cons (s.val + (p.val - (C.len - 1 - s.val))) (C.elem ⟨C.len - 1 - s.val, hsL⟩) := by
  unfold hookChain
  simp only [hp, ↓reduceDIte]

private lemma hookChain_elem_cases {n : ℕ} (k : Fin (n + 1) → ℕ)
    (C : SymChain n (Fin.tail k)) (s : Fin (min C.len (k 0 + 1)))
    (p : Fin (hookChain k C s).len) :
    ∃ j : Fin C.len,
      Fin.tail ((hookChain k C s).elem p) = C.elem j ∧
      s.val = min ((hookChain k C s).elem p 0) (C.len - 1 - j.val) := by
  have hsL : s.val < C.len := lt_of_lt_of_le s.isLt (Nat.min_le_left _ _)
  by_cases hp : p.val ≤ C.len - 1 - s.val
  · have hEq := hookChain_elem_left k C s p hp (by omega)
    refine ⟨⟨p.val, by omega⟩, ?_, ?_⟩
    · rw [hEq, Fin.tail_cons]
    · rw [hEq, Fin.cons_zero]
      dsimp only
      omega
  · have hEq := hookChain_elem_right k C s p hp (by omega)
    refine ⟨⟨C.len - 1 - s.val, by omega⟩, ?_, ?_⟩
    · rw [hEq, Fin.tail_cons]
    · rw [hEq, Fin.cons_zero]
      dsimp only
      omega

private def buildBoxSCD : ∀ (n : ℕ) (k : Fin n → ℕ), BoxSCD n k
  | 0, k =>
    { Idx := Unit
      chain := fun _ =>
        { len := 1
          hlen := Nat.zero_lt_one
          startRank := 0
          hsym := by simp
          elem := fun _ => Fin.elim0
          hmem := fun _ i => Fin.elim0 i
          hrank := fun j => by
            have := j.isLt
            simp
          hmono := fun _ _ _ i => Fin.elim0 i }
      cover := fun x _ =>
        ⟨(), ⟨0, Nat.zero_lt_one⟩, funext (fun i => Fin.elim0 i)⟩
      disjoint := fun _ _ _ _ _ => rfl }
  | n + 1, k =>
    let scd := buildBoxSCD n (Fin.tail k)
    { Idx := Σ c : scd.Idx, Fin (min (scd.chain c).len (k 0 + 1))
      chain := fun cs => hookChain k (scd.chain cs.1) cs.2
      cover := by
        intro x hx
        have hxtail : ∀ i : Fin n, Fin.tail x i ≤ Fin.tail k i := fun i => hx i.succ
        rcases scd.cover (Fin.tail x) hxtail with ⟨c, j, hj⟩
        have hjL : j.val < (scd.chain c).len := j.isLt
        have hx0 : x 0 ≤ k 0 := hx 0
        have hsLt : min (x 0) ((scd.chain c).len - 1 - j.val) < min (scd.chain c).len (k 0 + 1) := by
          have h1 : min (x 0) ((scd.chain c).len - 1 - j.val) < (scd.chain c).len :=
            lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
          have h2 : min (x 0) ((scd.chain c).len - 1 - j.val) < k 0 + 1 :=
            lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
          exact lt_min h1 h2
        let s : Fin (min (scd.chain c).len (k 0 + 1)) :=
          ⟨min (x 0) ((scd.chain c).len - 1 - j.val), hsLt⟩
        by_cases hcase : x 0 ≤ (scd.chain c).len - 1 - j.val
        · have hsEq : s.val = x 0 := Nat.min_eq_left hcase
          have hpLt : j.val < (hookChain k (scd.chain c) s).len := by
            change j.val < (scd.chain c).len + k 0 - 2 * s.val
            omega
          refine ⟨⟨c, s⟩, ⟨j.val, hpLt⟩, ?_⟩
          rw [hookChain_elem_left k (scd.chain c) s ⟨j.val, hpLt⟩ (by dsimp only; omega) hjL]
          ext i
          refine Fin.cases ?_ ?_ i
          · simpa using hsEq
          · intro i'
            simp only [Fin.cons_succ]
            exact congrFun hj i'
        · have hsEq : s.val = (scd.chain c).len - 1 - j.val := Nat.min_eq_right (by omega)
          let pVal := ((scd.chain c).len - 1 - s.val) + (x 0 - s.val)
          have hpLt : pVal < (hookChain k (scd.chain c) s).len := by
            change pVal < (scd.chain c).len + k 0 - 2 * s.val
            omega
          refine ⟨⟨c, s⟩, ⟨pVal, hpLt⟩, ?_⟩
          rw [hookChain_elem_right k (scd.chain c) s ⟨pVal, hpLt⟩ (by dsimp only [pVal]; omega) (by omega)]
          ext i
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero]
            dsimp only [pVal]
            omega
          · intro i'
            simp only [Fin.cons_succ]
            have hidx : (⟨(scd.chain c).len - 1 - s.val, by omega⟩ : Fin (scd.chain c).len) = j :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]
            exact congrFun hj i'
      disjoint := by
        rintro ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ p₁ p₂ hEq
        rcases hookChain_elem_cases k (scd.chain c₁) s₁ p₁ with ⟨j₁, hj₁, hs₁⟩
        rcases hookChain_elem_cases k (scd.chain c₂) s₂ p₂ with ⟨j₂, hj₂, hs₂⟩
        have htail : (scd.chain c₁).elem j₁ = (scd.chain c₂).elem j₂ := by
          rw [← hj₁, ← hj₂, hEq]
        have hcEq : c₁ = c₂ := scd.disjoint c₁ c₂ j₁ j₂ htail
        subst hcEq
        have hjEq : j₁.val = j₂.val := by
          have h1 := (scd.chain c₁).hrank j₁
          have h2 := (scd.chain c₁).hrank j₂
          rw [htail] at h1
          omega
        have hsEq : s₁ = s₂ := by
          apply Fin.ext
          rw [hs₁, hs₂, hEq, hjEq]
        subst hsEq
        rfl }

private def boxFinset (n : ℕ) (k : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (k i + 1))

private lemma mem_boxFinset (n : ℕ) (k : Fin n → ℕ) (x : Fin n → ℕ) :
    x ∈ boxFinset n k ↔ ∀ i, x i ≤ k i := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_range]

private lemma card_antichain_le_middle_box (n : ℕ) (k : Fin n → ℕ)
    (B : Finset (Fin n → ℕ))
    (hB_mem : ∀ x ∈ B, ∀ i, x i ≤ k i)
    (hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ (∀ i, x i ≤ y i)) :
    B.card ≤ ((boxFinset n k).filter (fun z => ∑ i, z i = (∑ i, k i) / 2)).card := by
  classical
  let scd := buildBoxSCD n k
  let K := ∑ i, k i
  let midIdx : ∀ c : scd.Idx, Fin (scd.chain c).len := fun c =>
    ⟨K / 2 - (scd.chain c).startRank, by
      have hsym := (scd.chain c).hsym
      have hlen := (scd.chain c).hlen
      change K / 2 - (scd.chain c).startRank < (scd.chain c).len
      omega⟩
  let midOf : (Fin n → ℕ) → (Fin n → ℕ) := fun x =>
    if hx : ∀ i, x i ≤ k i then
      let c := Classical.choose (scd.cover x hx)
      (scd.chain c).elem (midIdx c)
    else
      x
  refine Finset.card_le_card_of_injOn midOf ?_ ?_
  · intro x hx
    have hxk : ∀ i, x i ≤ k i := hB_mem x hx
    simp only [Finset.mem_coe, Finset.mem_filter, mem_boxFinset]
    have hmx : midOf x = (scd.chain (Classical.choose (scd.cover x hxk))).elem (midIdx (Classical.choose (scd.cover x hxk))) := by
      dsimp only [midOf]; split_ifs; rfl
    rw [hmx]
    let c := Classical.choose (scd.cover x hxk)
    refine ⟨(scd.chain c).hmem (midIdx c), ?_⟩
    rw [(scd.chain c).hrank (midIdx c)]
    have hsym := (scd.chain c).hsym
    have hlen := (scd.chain c).hlen
    dsimp [midIdx, K]
    omega
  · intro x hx y hy hmid
    have hxk : ∀ i, x i ≤ k i := hB_mem x hx
    have hyk : ∀ i, y i ≤ k i := hB_mem y hy
    have hmx : midOf x = (scd.chain (Classical.choose (scd.cover x hxk))).elem (midIdx (Classical.choose (scd.cover x hxk))) := by
      dsimp only [midOf]; split_ifs; rfl
    have hmy : midOf y = (scd.chain (Classical.choose (scd.cover y hyk))).elem (midIdx (Classical.choose (scd.cover y hyk))) := by
      dsimp only [midOf]; split_ifs; rfl
    rw [hmx, hmy] at hmid
    have hcx := Classical.choose_spec (scd.cover x hxk)
    have hcy := Classical.choose_spec (scd.cover y hyk)
    have hcEq := scd.disjoint _ _ (midIdx _) (midIdx _) hmid
    generalize Classical.choose (scd.cover x hxk) = cx at hcx hcEq
    generalize Classical.choose (scd.cover y hyk) = cy at hcy hcEq
    subst hcEq
    rcases hcx with ⟨jx, hjx⟩
    rcases hcy with ⟨jy, hjy⟩
    by_contra hne
    rcases le_total jx jy with hle | hle
    · exact hB_anti x hx y hy hne (by
        rw [← hjx, ← hjy]
        exact (scd.chain cx).hmono jx jy hle)
    · exact hB_anti y hy x hx (Ne.symm hne) (by
        rw [← hjx, ← hjy]
        exact (scd.chain cx).hmono jy jx hle)

private lemma card_boxFinset_rank (n : ℕ) (k : Fin n → ℕ) (r : ℕ) :
    ((boxFinset n k).filter (fun z => ∑ i, z i = r)).card =
      (∏ i : Fin n, ∑ j ∈ Finset.range (k i + 1), (Polynomial.X : Polynomial ℕ) ^ j).coeff r := by
  classical
  induction n generalizing r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
    have hbox : boxFinset 0 k = {Fin.elim0} := by
      ext z
      simp only [mem_boxFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext (fun i => Fin.elim0 i), fun _ i => Fin.elim0 i⟩
    rw [hbox]
    by_cases hr : r = 0
    · subst hr
      simp
    · simp [hr, Ne.symm hr]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have hpoly :
        ((∑ j ∈ Finset.range (k 0 + 1), (Polynomial.X : Polynomial ℕ) ^ j) *
          ∏ i : Fin n, ∑ j ∈ Finset.range (k i.succ + 1), (Polynomial.X : Polynomial ℕ) ^ j).coeff r =
        ∑ j ∈ Finset.range (k 0 + 1),
          if j ≤ r then
            (∏ i : Fin n, ∑ l ∈ Finset.range (Fin.tail k i + 1),
              (Polynomial.X : Polynomial ℕ) ^ l).coeff (r - j)
          else 0 := by
      rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Polynomial.coeff_X_pow_mul']
      rfl
    rw [hpoly]
    let S := (Finset.range (k 0 + 1)).sigma fun j =>
      (boxFinset n (Fin.tail k)).filter (fun y => j + ∑ i, y i = r)
    have hcard_bij : ((boxFinset (n + 1) k).filter (fun z => ∑ i, z i = r)).card = S.card := by
      refine Finset.card_bij (fun z _ => ⟨z 0, Fin.tail z⟩) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, mem_boxFinset] at hz
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_boxFinset]
        refine ⟨Nat.lt_succ_of_le (hz.1 0), fun i => hz.1 i.succ, ?_⟩
        rw [← hz.2, Fin.sum_univ_succ]
        rfl
      · intro z₁ _ z₂ _ hEq
        have h0 : z₁ 0 = z₂ 0 := congrArg Sigma.fst hEq
        have ht : Fin.tail z₁ = Fin.tail z₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        ext i
        refine Fin.cases h0 (fun i' => congrFun ht i') i
      · rintro ⟨j, y⟩ hjy
        simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_boxFinset] at hjy
        refine ⟨Fin.cons j y, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_boxFinset]
          refine ⟨?_, ?_⟩
          · intro i
            refine Fin.cases (Nat.lt_succ_iff.mp hjy.1) (fun i' => hjy.2.1 i') i
          · rw [Fin.sum_univ_succ]
            simpa using hjy.2.2
        · simp
    rw [hcard_bij, Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro j _
    split_ifs with hjr
    · rw [← ih (Fin.tail k) (r - j)]
      congr 1
      ext y
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hy, hsum⟩ <;> exact ⟨hy, by omega⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _
      omega

private lemma upper_bound_of_mem_antichain_sizes (S : AddSubmonoid ℕ) (m : ℕ)
    (hfin : Set.Finite {n : ℕ | n ∉ S})
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m)
    {n : ℕ} (hn : n ∈ casabellaQ63AntichainSizes S) :
    n ≤ casabellaQ63ResidueUpperBound S m := by
  classical
  rcases hn with ⟨A, rfl, hA_ideal, hA_anti⟩
  let k : Fin (m - 1) → ℕ := fun i => casabellaQ63ResidueGapCount S m (i.val + 1)
  let prof : Set ℕ → (Fin (m - 1) → ℕ) := idealProfile S m
  have hprof_inj : Set.InjOn prof (A : Set (Set ℕ)) := by
    intro I hI J hJ hEq
    have hIJ : I ⊆ J :=
      (idealProfile_subset_iff S m hfin hm (hA_ideal I hI) (hA_ideal J hJ)).mpr
        (fun i => le_of_eq (congrFun hEq i))
    have hJI : J ⊆ I :=
      (idealProfile_subset_iff S m hfin hm (hA_ideal J hJ) (hA_ideal I hI)).mpr
        (fun i => le_of_eq (congrFun hEq.symm i))
    exact Set.Subset.antisymm hIJ hJI
  let B : Finset (Fin (m - 1) → ℕ) := A.image prof
  have hcard : A.card = B.card := (Finset.card_image_of_injOn hprof_inj).symm
  rw [hcard]
  have hB_mem : ∀ x ∈ B, ∀ i, x i ≤ k i := by
    intro x hx i
    rcases Finset.mem_image.mp hx with ⟨I, _, rfl⟩
    exact idealProfile_le S m I i
  have hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ (∀ i, x i ≤ y i) := by
    intro x hx y hy hne hle
    rcases Finset.mem_image.mp hx with ⟨I, hI, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨J, hJ, rfl⟩
    have hIJne : I ≠ J := fun h => hne (congrArg prof h)
    have hsub : I ⊆ J :=
      (idealProfile_subset_iff S m hfin hm (hA_ideal I hI) (hA_ideal J hJ)).mpr hle
    exact hA_anti I hI J hJ hIJne hsub
  have h1 := card_antichain_le_middle_box (m - 1) k B hB_mem hB_anti
  rw [card_boxFinset_rank] at h1
  have hgen : ∑ i : Fin (m - 1), k i = casabellaQ63Genus S :=
    (genus_eq_sum_residue_gaps S m hfin hm).symm
  simpa [casabellaQ63ResidueUpperBound, k, hgen] using h1

theorem wishpool_solution : wishpool_target_prop := by
  intro S m hfin hm
  have hlb_mem : Nat.choose (m - 1) ((m - 1) / 2) ∈ casabellaQ63AntichainSizes S :=
    lower_bound_mem_antichain_sizes S m hm
  have hub : ∀ n ∈ casabellaQ63AntichainSizes S, n ≤ casabellaQ63ResidueUpperBound S m :=
    fun _ hn => upper_bound_of_mem_antichain_sizes S m hfin hm hn
  have hE_fin : (casabellaQ63AntichainSizes S).Finite :=
    (Set.finite_Iic (casabellaQ63ResidueUpperBound S m)).subset hub
  let F : Finset ℕ := hE_fin.toFinset
  have hF_ne : F.Nonempty := by
    refine ⟨Nat.choose (m - 1) ((m - 1) / 2), ?_⟩
    exact (Set.Finite.mem_toFinset hE_fin).mpr hlb_mem
  let w := F.max' hF_ne
  have hw_mem : w ∈ casabellaQ63AntichainSizes S :=
    (Set.Finite.mem_toFinset hE_fin).mp (Finset.max'_mem F hF_ne)
  have hw_greatest : IsGreatest (casabellaQ63AntichainSizes S) w := by
    refine ⟨hw_mem, ?_⟩
    intro n hn
    exact Finset.le_max' F n ((Set.Finite.mem_toFinset hE_fin).mpr hn)
  exact ⟨w, hw_greatest, hw_greatest.2 hlb_mem, hub w hw_mem⟩
