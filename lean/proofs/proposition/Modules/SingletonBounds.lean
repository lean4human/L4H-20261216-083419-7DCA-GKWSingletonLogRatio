import Target

namespace BinGKW
open scoped Classical
noncomputable section
variable {d : ℕ}
abbrev V (d : ℕ) := GKWPoint 2 d
abbrev Block (d : ℕ) := Set (V d)
abbrev Fam (d : ℕ) := Set (Block d)

def parts (A : Block d) : Finset (Fam d) :=
  (gkwPartitions 2 d {0,1,2} Aᶜ).toFinset

def wt (t : ℝ) (B : Block d) : ℝ := if B.ncard = 1 then t else 1
def mass (t : ℝ) (P : Fam d) : ℝ := ∏ B ∈ P.toFinset, wt t B
def Z (t : ℝ) (A : Block d) : ℝ := ∑ P ∈ parts A, mass t P
def total (d : ℕ) (t : ℝ) := Z t (∅ : Block d)
def rho (t : ℝ) (A : Block d) := Z t A / total d t

def face (v : V d) (S : Finset (Fin d)) : Block d := {x | ∀ i, i ∉ S → x i = v i}
def dirs (d : ℕ) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun S => S.card = 1 ∨ S.card = 2

def reflectSet (A : Block d) (i : Fin d) (b : Fin 2) : Block d :=
  {x | Function.update x i b ∈ A}
end
end BinGKW

open Filter Topology
open scoped Classical
namespace BinGKW
noncomputable section
variable {d : ℕ} {t : ℝ}

lemma mass_nn (ht : 0 ≤ t) (P : Fam d) : 0 ≤ mass t P := by
  apply Finset.prod_nonneg
  intro B _
  unfold wt
  split <;> positivity

lemma Z_nn (ht : 0 ≤ t) (A : Block d) : 0 ≤ Z t A :=
  Finset.sum_nonneg fun _ _ => mass_nn ht _

lemma total_nn (d : ℕ) (ht : 0 ≤ t) : 0 ≤ total d t := Z_nn ht _

lemma mass_pow (t : ℝ) (P : Fam d) :
    mass t P = t ^ (Finset.univ.filter fun v : V d => ({v} : Block d) ∈ P).card := by
  unfold mass wt
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  symm
  refine Finset.card_bij (fun v _ => ({v} : Block d)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv]
  · intro v _ w _ h
    simpa using h
  · intro B hb
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hb
    obtain ⟨v,rfl⟩ := Set.ncard_eq_one.mp hc
    exact ⟨v, by simpa using hb, rfl⟩

lemma total_cont (d : ℕ) : Continuous (total d) := by
  unfold total Z
  apply continuous_finsetSum
  intro P _
  simp_rw [mass_pow]
  fun_prop

lemma lone_part (A : Block d) : ((fun v : V d => ({v} : Block d)) '' Aᶜ : Fam d) ∈ parts A := by
  unfold parts
  apply Set.mem_toFinset.mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    refine ⟨0,by simp,∅,v,rfl,?_⟩
    ext x
    simp [funext_iff]
  · rintro _ ⟨v,_,rfl⟩ _ ⟨w,_,rfl⟩ h
    simpa using h
  · ext x
    simp

lemma all_single (ht : 0 ≤ t) (d : ℕ) : t ^ (2 ^ d) ≤ total d t := by
  · have h := Finset.single_le_sum (f := mass t) (fun P _ => mass_nn ht P)
      (lone_part (∅ : Block d))
    rw [mass_pow] at h
    simpa [V, GKWPoint, Fintype.card_fun, total, Z] using h

lemma total_pos (d : ℕ) (ht : 0 < t) : 0 < total d t :=
  lt_of_lt_of_le (by positivity) (all_single ht.le d)

lemma mass_der (P : Fam d) (ht : 0 < t) : HasDerivAt (fun s => mass s P)
    ((∑ v : V d, if ({v} : Block d) ∈ P then mass t P else 0) / t) t := by
  simp only [mass_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let k := (Finset.univ.filter fun v : V d => ({v} : Block d) ∈ P).card
  change HasDerivAt (fun s : ℝ => s ^ k) ((k : ℝ) * t ^ k / t) t
  convert hasDerivAt_pow k t using 1
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

lemma total_der (ht : 0 < t)
    (hf : ∀ v : V d, (∑ P ∈ parts (∅ : Block d), if ({v} : Block d) ∈ P then mass t P else 0)
      = t * Z t {v}) :
    HasDerivAt (total d) (∑ v : V d, Z t {v}) t := by
  have h := HasDerivAt.fun_sum (u := parts (∅ : Block d)) (fun P _ => mass_der P ht)
  rw [← Finset.sum_div, Finset.sum_comm] at h
  simp_rw [hf] at h
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ ht.ne'] at h
  exact h

end
end BinGKW

open Filter Topology
open scoped Classical
namespace BinGKW
noncomputable section
variable {d : ℕ} {t : ℝ}

lemma refl_count (A : Block d) (i : Fin d) :
    (reflectSet A i 0).ncard + (reflectSet A i 1).ncard = A.ncard + A.ncard := by
  let f : V d → V d := fun x => Function.update x i (1 - x i)
  have inv : Function.Involutive f := by
    intro x
    simp [f]
  let e : V d ≃ V d := inv.toPerm
  let u (B : Block d) (x : V d) := if x ∈ B then (1 : ℕ) else 0
  have cu (B : Block d) : B.ncard = ∑ x, u B x := by
    simp [u, Set.ncard_eq_toFinset_card']
  have h (x : V d) : u (reflectSet A i 0) x + u (reflectSet A i 1) x =
      u A x + u A (e x) := by
    change _ = u A x + u A (f x)
    have he : Function.update x i (x i) = x := Function.update_eq_self i x
    rcases (show x i = 0 ∨ x i = 1 by omega) with hx|hx <;> rw [hx] at he
    · simp [u, reflectSet, f, hx, he]
    · simp [u, reflectSet, f, hx, he, add_comm]
  rw [cu,cu,cu,← Finset.sum_add_distrib]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Equiv.sum_comp e (u A)]

lemma Z_full (t : ℝ) (d : ℕ) : Z t (Set.univ : Block d) = 1 := by
  have he : parts (Set.univ : Block d) = {∅} := by
    ext P
    rw [parts, Set.mem_toFinset, Finset.mem_singleton]
    constructor
    · intro hp
      apply Set.eq_empty_of_forall_notMem
      intro B hb
      obtain ⟨_,_,S,x,_,rfl⟩ := hp.1 B hb
      have h : x ∈ ⋃₀ P := Set.mem_sUnion.mpr ⟨_,hb,fun _ _ => rfl⟩
      rw [hp.2.2] at h
      exact h (Set.mem_univ _)
    · rintro rfl
      simp [gkwPartitions]
  simp [Z,he,mass]

lemma chess (ht : 0 ≤ t) {c : ℝ} (hc : 0 ≤ c)
    (h0 : 1 ≤ total d t * c ^ (2 ^ d))
    (hr : ∀ (A : Block d) (i : Fin d), Z t A ^ 2 ≤ Z t (reflectSet A i 0) * Z t (reflectSet A i 1))
    (A : Block d) : Z t A ≤ total d t * c ^ A.ncard := by
  suffices ∀ (S : Finset (Fin d)) (B : Block d),
      (∀ x y : V d, (∀ j ∈ S, x j = y j) → (x ∈ B ↔ y ∈ B)) →
      Z t B ≤ total d t * c ^ B.ncard by
    apply this Finset.univ
    intro x y h
    rw [show x = y from funext fun i => h i (Finset.mem_univ _)]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro B h
    rcases B.eq_empty_or_nonempty with hB|⟨x,hx⟩
    · subst B
      simp [total]
    · have he : B = Set.univ := Set.eq_univ_of_forall fun y =>
        (h x y (by simp)).mp hx
      rw [he, Z_full]
      simpa [V, GKWPoint, Fintype.card_fun] using h0
  | @insert i S _ ih =>
    intro B hb
    have hh (b : Fin 2) : Z t (reflectSet B i b) ≤ total d t * c ^ (reflectSet B i b).ncard := by
      apply ih
      intro x y h
      apply hb
      intro j hj
      by_cases hj' : j = i
      · simp [hj']
      · simpa [hj'] using h j ((Finset.mem_insert.mp hj).resolve_left hj')
    have hn := total_nn d ht
    have h2 := (hr B i).trans (mul_le_mul (hh 0) (hh 1) (Z_nn ht _) (by positivity))
    rw [mul_mul_mul_comm, ← pow_add, refl_count, pow_add] at h2
    have h3 : Z t B ^ 2 ≤ (total d t * c ^ B.ncard)^2 := by
      convert h2 using 1
      ring
    exact le_of_sq_le_sq h3 (by positivity)

end
end BinGKW

open Filter Topology
open scoped Classical
namespace BinGKW
noncomputable section
variable {d : ℕ} {t : ℝ}

def ReflectOK (d : ℕ) (t : ℝ) : Prop := ∀ (A : Block d) (i : Fin d),
  Z t A ^ 2 ≤ Z t (reflectSet A i 0) * Z t (reflectSet A i 1)

def RecOK (d : ℕ) (t : ℝ) : Prop := ∀ v : V d,
  total d t = t * Z t {v} + ∑ S ∈ dirs d, Z t (face v S)

lemma single_reflect (v : V d) (i : Fin d) (b : Fin 2) :
    reflectSet {v} i b = if v i = b then face v {i} else ∅ := by
  ext x
  have h : Function.update x i b = v ↔ v i = b ∧ (∀ j, j ≠ i → x j = v j) := by
    constructor
    · intro hh
      exact ⟨by simpa using (congrFun hh i).symm,
        fun j hj => by simpa [hj] using congrFun hh j⟩
    · rintro ⟨hi,hj⟩
      funext j
      by_cases he : j = i
      · simp [he,hi]
      · simpa [he] using hj j he
  by_cases hi : v i = b <;> simp [reflectSet,hi,h,face]

lemma upper_Z (hd : 0 < d) (ht : 0 ≤ t) (hr : ReflectOK d t) (hc : RecOK d t)
    (v : V d) : Z t {v} ≤ total d t / Real.sqrt d := by
  have hT := total_nn d ht
  have point (i : Fin d) : Z t {v} ^ 2 ≤ total d t * Z t (face v {i}) := by
    have hh := hr {v} i
    rw [single_reflect,single_reflect] at hh
    rcases (show v i = 0 ∨ v i = 1 by omega) with h|h <;>
      simpa [h,total,mul_comm] using hh
  have hs : ∑ i : Fin d, Z t (face v {i}) ≤ total d t := by
    let f (i : Fin d) : Finset (Fin d) := {i}
    have hi : Function.Injective f := fun i j h => by simpa [f] using h
    calc
      _ = ∑ S ∈ Finset.univ.image f, Z t (face v S) :=
        (Finset.sum_image hi.injOn).symm
      _ ≤ ∑ S ∈ dirs d, Z t (face v S) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro S hS
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
          simp [dirs,f]
        · exact fun _ _ _ => Z_nn ht _
      _ ≤ _ := (le_add_of_nonneg_left (mul_nonneg ht (Z_nn ht {v}))).trans_eq (hc v).symm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hsq := h.trans (mul_le_mul_of_nonneg_left hs hT)
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (d:ℝ))).mpr
  apply le_of_sq_le_sq _ hT
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

end
end BinGKW

open Filter Topology
open scoped Classical
namespace BinGKW
noncomputable section
variable {d : ℕ} {t : ℝ}

def DerOK (d : ℕ) := ∀ t : ℝ, 0 < t → HasDerivAt (total d) (∑ v : V d, Z t {v}) t
def rate (d : ℕ) : ℝ := (2:ℝ)^d / Real.sqrt d

lemma ub_deriv (hd : 0 < d) (hr : ∀ s, 0 ≤ s → ReflectOK d s)
    (hc : ∀ s, RecOK d s) (ht : 0 ≤ t) :
    (∑ v : V d, Z t {v}) ≤ rate d * total d t := by
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => upper_Z hd ht (hr t ht) (hc t) v)
  simp only [Finset.sum_const, Finset.card_univ, V, GKWPoint, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hu
  exact hu.trans_eq (by unfold rate; ring)

lemma mono_total (d : ℕ) : MonotoneOn (total d) (Set.Ici 0) := by
  intro x hx y _ hxy
  unfold total Z
  apply Finset.sum_le_sum
  intro P _
  rw [mass_pow, mass_pow]
  exact pow_le_pow_left₀ hx hxy _

lemma decay (hd : 0 < d) (hr : ∀ s, 0 ≤ s → ReflectOK d s)
    (hc : ∀ s, RecOK d s) (hf : DerOK d)
    (ht : 0 ≤ t) : total d t * Real.exp (-rate d * t) ≤ total d 0 := by
  let f := fun s => total d s * Real.exp (-rate d * s)
  have hm : AntitoneOn f (Set.Ici 0) := by
    have hh (s : ℝ) (hs : s ∈ interior (Set.Ici (0:ℝ))) :
        HasDerivAt f (((∑ v : V d, Z s {v}) * Real.exp (-rate d * s)) +
          total d s * (Real.exp (-rate d * s) * (-rate d * 1))) s := by
      rw [interior_Ici] at hs
      exact (hf s hs).mul (((hasDerivAt_id' s).const_mul (-rate d)).exp)
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ((total_cont d).mul (by fun_prop : Continuous (fun s => Real.exp (-rate d * s)))).continuousOn
    · exact fun s hs => (hh s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hh s hs).deriv]
      have h := ub_deriv hd hr hc (show 0 ≤ s from interior_subset hs)
      nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-rate d * s)).le]
  simpa [f] using hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr ht) ht

lemma floor_mass (hd : 0 < d) (hr : ∀ s, 0 ≤ s → ReflectOK d s)
    (hc : ∀ s, RecOK d s) (hf : DerOK d) (ht : 0 ≤ t) :
    1 ≤ total d t * (3 / Real.sqrt (d:ℝ)) ^ (2 ^ d) := by
  let x := Real.sqrt (d:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have h := decay hd hr hc hf hx.le
  have he : -rate d * x = (2 ^ d : ℕ) * (-1 : ℝ) := by
    unfold rate
    push_cast
    unfold x
    field_simp
  rw [he,Real.exp_nat_mul] at h
  have htop := ((mul_le_mul_of_nonneg_right (all_single hx.le d)
    (by positivity : 0 ≤ Real.exp (-1) ^ (2 ^ d))).trans h).trans
    (mono_total d (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr ht) ht)
  have h3 : 1 ≤ Real.exp (-1) * 3 := by
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), one_mul]
    linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ (x * Real.exp (-1) * (3 / x)) ^ (2 ^ d) := by
      apply one_le_pow₀
      convert h3 using 1
      field_simp
    _ ≤ _ := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right htop (by positivity)

end
end BinGKW

namespace BinGKW
open scoped Classical
noncomputable section
variable {d : ℕ}

private lemma splitParts {A : Block d} {P : Fam d} :
    P ∈ parts A ↔
      (∀ B ∈ P, ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube B r) ∧
      P.Pairwise Disjoint ∧ ∀ x, (∃ B ∈ P, x ∈ B) ↔ x ∉ A := by
  unfold parts
  refine Set.mem_toFinset.trans ?_
  simp only [gkwPartitions, Set.mem_ofPred_eq, Set.ext_iff, Set.mem_sUnion, Set.mem_compl_iff]

private lemma notInRest {A B : Block d} {P : Fam d} (hne : B.Nonempty)
    (hP : P ∈ parts (A ∪ B)) : B ∉ P := by
  obtain ⟨x, hx⟩ := hne
  exact fun hb => (splitParts.mp hP).2.2 x |>.mp ⟨B, hb, hx⟩ <| Or.inr hx

private lemma insertPart {A B : Block d} {P : Fam d}
    (hB : ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube B r) (hd : Disjoint A B)
    (hp : P ∈ parts (A ∪ B)) : insert B P ∈ parts A := by
  obtain ⟨hc, hw, hu⟩ := splitParts.mp hp
  have hdis (C) (hC : C ∈ P) : Disjoint C B :=
    Set.disjoint_left.mpr fun x hx hb => (hu x).mp ⟨C, hC, hx⟩ (Or.inr hb)
  apply splitParts.mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro C (rfl | hC)
    · exact hB
    · exact hc C hC
  · rintro C (rfl | hC) D (rfl | hD) hne
    · exact (hne rfl).elim
    · exact (hdis _ hD).symm
    · exact hdis _ hC
    · exact hw hC hD hne
  · intro x
    constructor
    · rintro ⟨C, rfl | hC, hx⟩
      · exact fun ha => Set.disjoint_left.mp hd ha hx
      · exact fun ha => (hu x).mp ⟨C, hC, hx⟩ (Or.inl ha)
    · intro ha
      by_cases hb : x ∈ B
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hC, hx⟩ := (hu x).mpr (by simp [ha, hb])
      exact ⟨C, Set.mem_insert_of_mem _ hC, hx⟩

private lemma removePart {A B : Block d} {P : Fam d}
    (hp : P ∈ parts A) (hb : B ∈ P) : P \ {B} ∈ parts (A ∪ B) := by
  obtain ⟨hc, hw, hu⟩ := splitParts.mp hp
  apply splitParts.mpr
  refine ⟨fun C hC => hc C hC.1, hw.mono Set.sdiff_subset, ?_⟩
  intro x
  constructor
  · rintro ⟨C, ⟨hC, hne⟩, hx⟩ (ha | hxB)
    · exact (hu x).mp ⟨C, hC, hx⟩ ha
    · exact Set.disjoint_left.mp (hw hC hb hne) hx hxB
  · intro ha
    obtain ⟨C, hC, hx⟩ := (hu x).mpr (fun h => ha (Or.inl h))
    refine ⟨C, ⟨hC, ?_⟩, hx⟩
    rintro (rfl : C = B)
    exact ha (Or.inr hx)

private lemma sumBlock (A B : Block d) (hB : ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube B r)
    (hne : B.Nonempty) (hd : Disjoint A B) (f : Fam d → ℝ) :
    (∑ P ∈ parts A, if B ∈ P then f P else 0) =
      ∑ P ∈ parts (A ∪ B), f (insert B P) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun P _ => insert B P) (fun P _ => P \ {B}) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hp => Finset.mem_filter.mpr ⟨insertPart hB hd hp, Set.mem_insert _ _⟩
  · intro P hp
    exact removePart (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · intro P hp
    ext C
    have h := notInRest hne hp
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · intro P hp
    have h := (Finset.mem_filter.mp hp).2
    ext C
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · exact fun _ _ => rfl

private lemma massBlock (t : ℝ) {A B : Block d} {P : Fam d} (hne : B.Nonempty)
    (hp : P ∈ parts (A ∪ B)) : mass t (insert B P) = wt t B * mass t P := by
  have h : B ∉ P.toFinset := by simpa using notInRest hne hp
  unfold mass
  rw [← Finset.prod_insert h]
  congr 1
  ext C
  have mem (Q : Fam d) : C ∈ Q.toFinset ↔ C ∈ Q := Set.mem_toFinset
  exact (mem (insert B P)).trans (by rw [Finset.mem_insert, mem P, Set.mem_insert_iff])

private lemma countFaceMem (v : V d) (S : Finset (Fin d)) : v ∈ face v S :=
  fun _ _ => rfl

private lemma countFaceEmpty (v : V d) : face v ∅ = {v} := by
  ext x
  simp [face, funext_iff]

private lemma countFaceInj (v : V d) : Function.Injective (face v) := by
  have sub (S T : Finset (Fin d)) (h : face v S = face v T) : S ⊆ T := by
    intro i hi
    by_contra hn
    obtain ⟨z, hz⟩ := exists_ne (v i)
    have hm : Function.update v i z ∈ face v S := by
      intro j hj
      exact Function.update_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi)) _ _
    rw [h] at hm
    exact hz (by simpa using hm i hn)
  intro S T h
  exact Finset.Subset.antisymm (sub S T h) (sub T S h.symm)

private lemma countFaceValid (v : V d) (S : Finset (Fin d))
    (hS : S ∈ insert ∅ (dirs d)) :
    ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube (face v S) r := by
  refine ⟨S.card, ?_, S, v, rfl, rfl⟩
  rcases Finset.mem_insert.mp hS with rfl | h
  · simp
  · exact Or.inr (Finset.mem_filter.mp h).2

private lemma countBlockAt {v : V d} {P : Fam d} (hp : P ∈ parts (∅ : Block d)) :
    ∃ S ∈ insert ∅ (dirs d), face v S ∈ P := by
  obtain ⟨hc, _, hu⟩ := splitParts.mp hp
  obtain ⟨B, hB, hv⟩ := (hu v).mpr (by simp)
  obtain ⟨r, hr, S, a, hs, rfl⟩ := hc B hB
  refine ⟨S, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    simp only [Finset.mem_insert, dirs, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.card_eq_zero, hs]
    exact hr
  · have h : face v S = face a S := by
      ext x
      exact ⟨fun h i hi => (h i hi).trans (hv i hi),
        fun h i hi => (h i hi).trans (hv i hi).symm⟩
    rw [h]
    exact hB

lemma recur (t : ℝ) (v : V d) : total d t = t * Z t {v} + ∑ S ∈ dirs d, Z t (face v S) := by
  let D := insert (∅ : Finset (Fin d)) (dirs d)
  have hh (P : Fam d) (hp : P ∈ parts (∅ : Block d)) :
      mass t P = ∑ S ∈ D, if face v S ∈ P then mass t P else 0 := by
    obtain ⟨S, hS, hm⟩ := countBlockAt (v := v) hp
    rw [Finset.sum_eq_single_of_mem S hS]
    · simp [hm]
    · intro T _ hne
      have ht : face v T ∉ P := by
        intro ht
        have hd := (splitParts.mp hp).2.1 ht hm (fun e => hne (countFaceInj v e))
        exact Set.disjoint_left.mp hd (countFaceMem _ _) (countFaceMem _ _)
      simp [ht]
  have evalBlock (S : Finset (Fin d)) (hs : S ∈ D) :
      (∑ P ∈ parts (∅ : Block d), if face v S ∈ P then mass t P else 0) =
      wt t (face v S) * Z t (face v S) := by
    have hne : (face v S).Nonempty := ⟨_, countFaceMem _ _⟩
    rw [sumBlock ∅ (face v S) (countFaceValid _ _ hs) hne (by simp) (mass t),
      Z, Finset.mul_sum]
    rw [Set.empty_union]
    refine Finset.sum_congr rfl fun P hp => ?_
    exact massBlock (A := ∅) t hne (by simpa using hp)
  calc
    total d t = ∑ P ∈ parts (∅ : Block d), ∑ S ∈ D,
        if face v S ∈ P then mass t P else 0 := Finset.sum_congr rfl hh
    _ = ∑ S ∈ D, wt t (face v S) * Z t (face v S) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl evalBlock
    _ = _ := by
      have hem : (∅ : Finset (Fin d)) ∉ dirs d := by simp [dirs]
      unfold D
      rw [Finset.sum_insert hem, countFaceEmpty, show wt t {v} = t by simp [wt]]
      congr 1
      refine Finset.sum_congr rfl fun S hs => ?_
      have hcard : (face v S).ncard ≠ 1 := by
        intro he
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp he
        have hv := countFaceMem v S
        rw [hx, Set.mem_singleton_iff] at hv
        have hse := countFaceInj v (hx.trans (by rw [countFaceEmpty, hv] : {x} = face v ∅))
        exact hem (hse ▸ hs)
      simp [wt, hcard]

private lemma countForced (t : ℝ) (A U : Block d) (hd : Disjoint A U) :
    (∑ P ∈ parts U, if (∀ v ∈ A, ({v} : Block d) ∈ P) then mass t P else 0) =
      t ^ A.ncard * Z t (U ∪ A) := by
  induction A, Set.toFinite A using Set.Finite.induction_on generalizing U with
  | empty => simp [Z]
  | @insert x A hx _ ih =>
    have ha : x ∉ U := fun hu => Set.disjoint_left.mp hd (Set.mem_insert _ _) hu
    have hi : Disjoint A (U ∪ {x}) := by
      refine Set.disjoint_left.mpr ?_
      rintro v hv (hu | hvx)
      · exact Set.disjoint_left.mp hd (Set.mem_insert_of_mem _ hv) hu
      · exact hx ((show v = x from hvx) ▸ hv)
    let f : Fam d → ℝ := fun P => if ∀ v ∈ A, ({v} : Block d) ∈ P then mass t P else 0
    have hv : ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube ({x} : Block d) r :=
      ⟨0, by simp, ∅, x, rfl, (countFaceEmpty x).symm⟩
    have he : Disjoint U {x} := by simpa using ha
    calc
      _ = ∑ P ∈ parts U, if ({x} : Block d) ∈ P then f P else 0 := by
        apply Finset.sum_congr rfl
        intro P _
        by_cases h : ({x} : Block d) ∈ P <;> simp [f, h]
      _ = ∑ P ∈ parts (U ∪ {x}), f (insert {x} P) :=
        sumBlock U {x} hv (Set.singleton_nonempty x) he f
      _ = t * ∑ P ∈ parts (U ∪ {x}), f P := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro P hp
        have hiff : (∀ v ∈ A, ({v} : Block d) ∈ insert {x} P) ↔
            (∀ v ∈ A, ({v} : Block d) ∈ P) := by
          refine ⟨fun h v hV => ?_, fun h v hV => Set.mem_insert_of_mem _ (h v hV)⟩
          rcases Set.mem_insert_iff.mp (h v hV) with h' | h'
          · exact (hx ((Set.singleton_injective h') ▸ hV)).elim
          · exact h'
        unfold f
        rw [massBlock t (Set.singleton_nonempty x) hp]
        by_cases h : ∀ v ∈ A, ({v} : Block d) ∈ P
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          simp [wt]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
      _ = _ := by
        unfold f
        rw [ih _ hi, Set.ncard_insert_of_notMem hx, pow_succ',
          show U ∪ insert x A = U ∪ {x} ∪ A by ext; simp; tauto, mul_assoc]

lemma forced (t : ℝ) (A : Block d) :
    (∑ P ∈ parts (∅ : Block d), if (∀ v ∈ A, ({v} : Block d) ∈ P) then mass t P else 0) =
      t ^ A.ncard * Z t A := by
  simpa using countForced t A ∅ (by simp)

end
end BinGKW

namespace BinGKW
open Finset
open scoped Classical
noncomputable section

variable {d : ℕ}

lemma face_card (v : V d) (S : Finset (Fin d)) :
    (face v S).ncard = 2 ^ S.card := by
  let e : (face v S) ≃ (↥S → Fin 2) :=
    { toFun := fun x i => x.val i.val
      invFun := fun y =>
        ⟨fun i => if h : i ∈ S then y ⟨i,h⟩ else v i,
          fun i hi => by simp [hi]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, x.property i hi]
      right_inv := by
        intro y
        funext i
        simp [i.property] }
  rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e]
  simp

private lemma pair_face_size (v : V d) {S T : Finset (Fin d)}
    (hS : S ∈ dirs d) (hT : T ∈ dirs d) :
    (face v S ∪ face v T).ncard ≤ 7 ∧
    2 * (S ∪ T).card ≤ (face v S ∪ face v T).ncard + 1 := by
  have hi : face v S ∩ face v T = face v (S ∩ T) := by
    ext x
    simp only [face, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_inter]
    grind
  have he := Set.ncard_union_add_ncard_inter (face v S) (face v T)
  rw [hi, face_card, face_card, face_card] at he
  have hu := card_union_add_card_inter S T
  have hs := (mem_filter.mp hS).2
  have ht := (mem_filter.mp hT).2
  have hb := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  have hh : (S ∩ T).card ≤ 2 := by omega
  interval_cases h : (S ∩ T).card <;> rcases hs with hs | hs <;>
    rcases ht with ht | ht <;> rw [hs, ht] at he <;> norm_num at he <;> omega

private lemma pair_term (hd : 4 ≤ d) (v : V d) {S T : Finset (Fin d)}
    (hS : S ∈ dirs d) (hT : T ∈ dirs d) :
    (3 / Real.sqrt (d:ℝ)) ^ (face v S ∪ face v T).ncard ≤
      2187 * Real.sqrt d / (d:ℝ) ^ (S ∪ T).card := by
  obtain ⟨h7, hk⟩ := pair_face_size v hS hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hs : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd1
  have hp : 0 < Real.sqrt d := by linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (3 : ℝ) ^ (face v S ∪ face v T).ncard ≤ 2187 := by
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h7).trans (by norm_num)
  have h2 := pow_le_pow_right₀ hs hk
  rw [pow_mul, Real.sq_sqrt hd0.le, pow_succ] at h2
  calc
    _ ≤ 2187 * (Real.sqrt d ^ (face v S ∪ face v T).ncard * Real.sqrt d) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

private lemma pair_count (d k : ℕ) :
    Finset.card (((dirs d) ×ˢ (dirs d)).filter (fun p => (p.1 ∪ p.2).card = k)) ≤ d^k * 4^k := by
  let P := ((dirs d) ×ˢ (dirs d)).filter (fun p => (p.1 ∪ p.2).card = k)
  let U := (univ : Finset (Fin d)).powersetCard k
  have hm : ∀ p ∈ P, p.1 ∪ p.2 ∈ U := by
    intro p hp
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hp).2⟩
  change Finset.card P ≤ _
  calc
    Finset.card P ≤ Finset.card (U.biUnion fun u => u.powerset ×ˢ u.powerset) := by
      apply card_le_card
      intro p hp
      refine mem_biUnion.mpr ⟨_, hm p hp, mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_powerset.mpr subset_union_left
      · exact mem_powerset.mpr subset_union_right
    _ ≤ ∑ u ∈ U, Finset.card (u.powerset ×ˢ u.powerset) := card_biUnion_le
    _ ≤ ∑ _u ∈ U, 4^k := by
      apply sum_le_sum
      intro u hu
      have hk := (mem_powersetCard.mp hu).2
      rw [card_product, card_powerset, hk, ← mul_pow]
      exact le_rfl
    _ ≤ _ := by
      simp only [U, sum_const, smul_eq_mul, card_powersetCard, card_univ,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

lemma pair_bound (hd : 4 ≤ d) (v : V d) (r : Block d → ℝ)
    (hr : ∀ A, r A ≤ (3 / Real.sqrt (d:ℝ)) ^ A.ncard) :
    (∑ S ∈ dirs d, ∑ T ∈ dirs d, r (face v S ∪ face v T)) ≤ 1000000 * Real.sqrt d := by
  let P := (dirs d) ×ˢ (dirs d)
  let k := fun p : Finset (Fin d) × Finset (Fin d) => (p.1 ∪ p.2).card
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm : ∀ p ∈ P, k p ∈ range 5 := by
    intro p hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have h₁ := (mem_filter.mp hs).2
    have h₂ := (mem_filter.mp ht).2
    have := card_union_le p.1 p.2
    rw [mem_range]
    unfold k
    omega
  rw [← sum_product']
  change (∑ p ∈ P, r (face v p.1 ∪ face v p.2)) ≤ _
  rw [← sum_fiberwise_of_maps_to (g := k) hm]
  calc
    _ ≤ ∑ i ∈ range 5, (4:ℝ)^i * (2187 * Real.sqrt d) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ P.filter (fun p => k p = i), 2187 * Real.sqrt d / (d:ℝ)^i := by
          apply sum_le_sum
          intro p hp
          obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
          obtain ⟨hs,ht⟩ := mem_product.mp h₁
          rw [← h₂]
          exact (hr _).trans (pair_term hd v hs ht)
        _ = (Finset.card (P.filter (fun p => k p = i)) : ℝ) * (2187 * Real.sqrt d / (d:ℝ)^i) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ ((d:ℝ)^i * 4^i) * (2187 * Real.sqrt d / (d:ℝ)^i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast pair_count d i
        _ = _ := by field_simp
    _ ≤ _ := by
      norm_num [sum_range_succ]
      linarith [Real.sqrt_nonneg (d:ℝ)]

end
end BinGKW

namespace BinGKW
open Finset
open scoped Classical
noncomputable section

variable {d : ℕ}

private def monoEvent (A : Block d) (P : Fam d) : ℝ :=
  if (∀ x ∈ A, ({x} : Block d) ∈ P) then 1 else 0

private def incident (v : V d) (P : Fam d) : ℝ :=
  ∑ S ∈ dirs d, monoEvent (face v S) P

private def avg (t : ℝ) (f : Fam d → ℝ) : ℝ :=
  ∑ P ∈ parts (∅ : Block d), f P * (mass t P / total d t)

private lemma avg_sum {ι : Type} (t : ℝ) (s : Finset ι) (f : ι → Fam d → ℝ) :
    avg t (fun P => ∑ i ∈ s, f i P) = ∑ i ∈ s, avg t (f i) := by
  simp only [avg, sum_mul]
  exact sum_comm

private lemma avg_square (t : ℝ) (v : V d) :
    avg t (fun P => incident v P ^ 2) =
      ∑ S ∈ dirs d, ∑ T ∈ dirs d, avg t (monoEvent (face v S ∪ face v T)) := by
  have he (A B : Block d) (P : Fam d) :
      monoEvent A P * monoEvent B P = monoEvent (A ∪ B) P := by
    simp only [monoEvent, Set.forall_mem_union]
    split_ifs <;> simp_all
  have hs : (fun P => incident v P ^ 2) =
      (fun P => ∑ S ∈ dirs d, ∑ T ∈ dirs d, monoEvent (face v S ∪ face v T) P) := by
    funext P
    simp only [incident, sq, sum_mul, mul_sum, he]
    exact sum_comm
  rw [hs]
  rw [avg_sum t (dirs d) (fun S P => ∑ T ∈ dirs d, monoEvent (face v S ∪ face v T) P)]
  apply sum_congr rfl
  intro S _
  exact avg_sum t (dirs d) (fun T => monoEvent (face v S ∪ face v T))

private lemma scaled_square {t : ℝ} (ht : 0 < t) (v : V d) (a : ℝ) :
    2 * a * avg t (incident v) ≤
      a^2 * avg t (monoEvent {v}) + avg t (fun P => incident v P ^ 2) := by
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro P _
  have h : 2 * a * incident v P ≤ a^2 * monoEvent {v} P + incident v P ^ 2 := by
    by_cases hv : ({v} : Block d) ∈ P
    · have he : monoEvent {v} P = 1 := by simp [monoEvent, hv]
      rw [he]
      nlinarith [sq_nonneg (a - incident v P)]
    · have he : incident v P = 0 := by
        apply sum_eq_zero
        intro S _
        exact ite_eq_right (fun h => hv (h v (fun _ _ => rfl)))
      simp [he, monoEvent, hv]
  simpa only [add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right h (div_nonneg (mass_nn ht.le P) (total_nn d ht.le))

lemma moment {t : ℝ} (hd : 4 ≤ d) (hl : 1/2 ≤ t) (hu : t ≤ 1) (v : V d)
    (hrec : RecOK d t)
    (hf : ∀ A : Block d, (∑ P ∈ parts (∅ : Block d),
      if (∀ x ∈ A, ({x} : Block d) ∈ P) then mass t P else 0) = t ^ A.ncard * Z t A)
    (hc : ∀ A : Block d, rho t A ≤ (3 / Real.sqrt (d:ℝ)) ^ A.ncard) :
    1 / (2000000000 * Real.sqrt d) ≤ rho t {v} := by
  have ht : 0 < t := by linarith
  have htot := total_pos d ht
  have hnn (A : Block d) : 0 ≤ rho t A := div_nonneg (Z_nn ht.le A) htot.le
  have hE (A : Block d) : avg t (monoEvent A) = t ^ A.ncard * rho t A := by
    unfold avg monoEvent rho
    simp only [← mul_div_assoc, ← sum_div, ite_mul, one_mul, zero_mul, hf]
  have hE' (A : Block d) : avg t (monoEvent A) ≤ rho t A := by
    rw [hE]
    exact mul_le_of_le_one_left (hnn A) (pow_le_one₀ ht.le hu)
  have h2 : avg t (fun P => incident v P ^ 2) ≤ 1000000 * Real.sqrt d := by
    rw [avg_square]
    refine le_trans ?_ (pair_bound hd v (rho t) hc)
    exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => hE' _))
  have hsq : 1 ≤ Real.sqrt d := by
    have h : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    simpa using Real.sqrt_le_sqrt h
  have hp : 0 < Real.sqrt d := by linarith
  by_cases hbig : 1/2 ≤ rho t {v}
  · refine le_trans ?_ hbig
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h1 : 1/32 ≤ avg t (incident v) := by
    have hsum : 1/2 ≤ ∑ S ∈ dirs d, rho t (face v S) := by
      have he : 1 = t * rho t {v} + ∑ S ∈ dirs d, rho t (face v S) := by
        simp only [rho, ← sum_div, ← mul_div_assoc, ← add_div, ← hrec v]
        exact (div_self htot.ne').symm
      linarith [mul_le_of_le_one_left (hnn {v}) hu]
    rw [show incident v = (fun P => ∑ S ∈ dirs d, monoEvent (face v S) P) from rfl,
      avg_sum t (dirs d) (fun S => monoEvent (face v S))]
    calc
      (1:ℝ)/32 ≤ 1/16 * (∑ S ∈ dirs d, rho t (face v S)) := by linarith
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum ?_
        intro S hS
        rw [hE]
        apply mul_le_mul_of_nonneg_right _ (hnn _)
        have hcard : (face v S).ncard ≤ 4 := by
          rw [face_card]
          rcases (mem_filter.mp hS).2 with he | he <;> rw [he] <;> norm_num
        calc
          (1:ℝ)/16 = (1/2:ℝ)^4 := by norm_num
          _ ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hl _
          _ ≤ _ := pow_le_pow_of_le_one ht.le hu hcard
  let a : ℝ := 32000000 * Real.sqrt d
  have ha : 0 < a := by unfold a; positivity
  have h3 := (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*a by positivity)).trans
    (scaled_square ht v a)
  have h4 := h3.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hE' {v}) (sq_nonneg a)) h2)
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ hp
  unfold a at h4
  linarith only [h4, hp]

end
end BinGKW

open Filter Topology
open scoped Classical
namespace BinGKW
noncomputable section
variable {d : ℕ} {t : ℝ}

lemma der_ok (d : ℕ) : DerOK d := by
  intro s hs
  apply total_der hs
  intro v
  simpa using forced s ({v} : Block d)

lemma wt_one (d : ℕ) : total d 1 = gkwF 2 d {0,1,2} := by
  simp [total, Z, parts, mass_pow, gkwF, Set.ncard_eq_toFinset_card']

lemma zero_criterion {P : Fam d} (hp : P ∈ parts (∅ : Block d)) :
    P ∈ gkwPartitions 2 d {1,2} Set.univ ↔ ∀ v : V d, ({v} : Block d) ∉ P := by
  constructor
  · intro h v hv
    obtain ⟨r,hr,S,x,hc,he⟩ := h.1 _ hv
    have hn : ({v} : Block d).ncard = 2 ^ S.card := by
      rw [he]
      exact face_card x S
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl <;> norm_num [hc] at hn
  · intro h
    rw [parts, Set.mem_toFinset, Set.compl_empty] at hp
    refine ⟨?_,hp.2⟩
    intro B hb
    obtain ⟨r,hr,S,x,hc,he⟩ := hp.1 _ hb
    rcases Set.mem_insert_iff.mp hr with rfl|hr
    · have hB : B = {x} := by
        rw [he,Finset.card_eq_zero.mp hc]
        ext
        simp [funext_iff]
      exact False.elim (h x (hB ▸ hb))
    exact ⟨r,hr,S,x,hc,he⟩

lemma wt_zero (d : ℕ) : total d 0 = gkwF 2 d {1,2} := by
  have he : (parts (∅ : Block d)).filter (fun P => ∀ v : V d, ({v} : Block d) ∉ P) =
      (gkwPartitions 2 d {1,2} Set.univ).toFinset := by
    ext P
    rw [Finset.mem_filter, Set.mem_toFinset]
    constructor
    · rintro ⟨hp,h⟩
      exact (zero_criterion hp).mpr h
    · intro h
      have hp : P ∈ parts (∅ : Block d) := by
        rw [parts, Set.mem_toFinset, Set.compl_empty]
        refine ⟨?_,h.2⟩
        intro B hb
        obtain ⟨r,hr,hc⟩ := h.1 B hb
        exact ⟨r,Set.mem_insert_of_mem _ hr,hc⟩
      exact ⟨hp,(zero_criterion hp).mp h⟩
  unfold total Z
  have hwt (P : Fam d) : mass 0 P = if ∀ v : V d, ({v} : Block d) ∉ P then 1 else 0 := by
    rw [mass_pow]
    split
    next h => simp [h]
    next h =>
      push Not at h
      obtain ⟨v,hv⟩ := h
      exact zero_pow (Finset.card_ne_zero.mpr ⟨v,by simp [hv]⟩)
  simp_rw [hwt]
  rw [← Finset.sum_filter, he]
  simp [gkwF, Set.ncard_eq_toFinset_card']

end
end BinGKW

namespace BinGKW
open scoped Classical
noncomputable section
namespace Reflection
variable {d : ℕ} {A B : Block d} {P Q : Fam d} {x : V d} {i : Fin d} {b : Fin 2}

def opp (b : Fin 2) : Fin 2 := 1 - b
@[simp] theorem opp_opp (b : Fin 2) : opp (opp b) = b := by decide +revert
@[simp] theorem opp_ne (b : Fin 2) : opp b ≠ b := by decide +revert
theorem opp_eq {a b : Fin 2} (h : a ≠ b) : opp a = b := by decide +revert

def swap (i : Fin d) (x : V d) : V d := Function.update x i (opp (x i))
@[simp] theorem swap_i (i : Fin d) (x : V d) : swap i x i = opp (x i) := by simp [swap]
@[simp] theorem swap_swap (i : Fin d) (x : V d) : swap i (swap i x) = x := by
  simp [swap]

def turn (i : Fin d) (B : Block d) : Block d := swap i ⁻¹' B
@[simp] theorem turn_turn (i : Fin d) (B : Block d) : turn i (turn i B) = B := by
  ext
  simp [turn]
theorem turn_inj (i : Fin d) : Function.Injective (turn i) :=
  Function.LeftInverse.injective (turn_turn i)

def hit (i : Fin d) (b : Fin 2) (B : Block d) := ∃ x ∈ B, x i = b
def cross (i : Fin d) (P : Fam d) : Fam d :=
  {B | B ∈ P ∧ hit i 0 B ∧ hit i 1 B}

theorem hit_turn : hit i b (turn i B) ↔ hit i (opp b) B := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨swap i x, hx, by simp [h]⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨swap i x, by simpa [turn], by simp [h]⟩

theorem in_cross (hp : B ∈ P) (h : hit i b B) (k : hit i (opp b) B) :
    B ∈ cross i P := by
  fin_cases b
  · exact ⟨hp, h, k⟩
  · exact ⟨hp, k, h⟩

theorem valid_block (hp : P ∈ parts A) (h : B ∈ P) :
    ∃ r ∈ ({0,1,2} : Set ℕ), gkwCube B r :=
  ((Set.mem_toFinset.mp hp : P ∈ gkwPartitions 2 d {0,1,2} Aᶜ).1 B h)

theorem bnonempty (hp : P ∈ parts A) (h : B ∈ P) : B.Nonempty := by
  obtain ⟨_, _, S, a, _, rfl⟩ := valid_block hp h
  exact ⟨a, fun _ _ => rfl⟩

theorem fixed_cross (hp : P ∈ parts A) (h : B ∈ cross i P) : turn i B = B := by
  obtain ⟨_, _, S, a, _, rfl⟩ := valid_block hp h.1
  obtain ⟨x, hx, h0⟩ := h.2.1
  obtain ⟨y, hy, h1⟩ := h.2.2
  have hi : i ∈ S := by
    by_contra hn
    exact zero_ne_one (h0.symm.trans ((hx i hn).trans ((hy i hn).symm.trans h1)))
  ext z
  change (∀ j, j ∉ S → swap i z j = a j) ↔ _
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [swap, Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem valid_turn {r : ℕ} (h : gkwCube B r) (i : Fin d) : gkwCube (turn i B) r := by
  obtain ⟨S,a,hs,rfl⟩ := h
  refine ⟨S,swap i a,hs,?_⟩
  ext z
  change (∀ j, j ∉ S → swap i z j = a j) ↔ (∀ j, j ∉ S → z j = swap i a j)
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  by_cases hj : j = i
  · subst j
    simp only [swap_i]
    constructor
    · intro he
      rw [← he, opp_opp]
    · intro he
      rw [he, opp_opp]
  · simp [swap, hj]

-- The first input supplies all crossing blocks. The second supplies only
-- blocks lying entirely in the chosen half, reflected into the other half.
def near (i : Fin d) (b : Fin 2) (P : Fam d) : Fam d :=
  {B | B ∈ P ∧ hit i b B}
def far (i : Fin d) (b : Fin 2) (P : Fam d) : Fam d :=
  {B | B ∈ P ∧ ¬hit i b B}
def join (i : Fin d) (b : Fin 2) (P Q : Fam d) : Fam d :=
  near i b P ∪ turn i '' far i (opp b) Q

theorem joined : B ∈ join i b P Q ↔
    (B ∈ P ∧ hit i b B) ∨ (turn i B ∈ Q ∧ ¬hit i b B) := by
  have he : B ∈ turn i '' far i (opp b) Q ↔ turn i B ∈ far i (opp b) Q := by
    constructor
    · rintro ⟨C,h,rfl⟩
      simpa
    · exact fun h => ⟨turn i B,h,turn_turn i B⟩
  rw [join, Set.mem_union, he]
  simp only [near, far, Set.mem_ofPred_eq, hit_turn, opp_opp]

theorem joined_near (h : hit i b B) : B ∈ join i b P Q ↔ B ∈ P := by
  simp [joined,h]

theorem joined_flip (h : hit i (opp b) B) (hp : P ∈ parts A) (hq : Q ∈ parts A)
    (hc : cross i P = cross i Q) :
    B ∈ join i b P Q ↔ turn i B ∈ Q := by
  by_cases k : hit i b B
  · rw [joined_near k]
    constructor
    · intro hb
      have hh := in_cross hb k h
      rw [fixed_cross hp hh]
      rw [hc] at hh
      exact hh.1
    · intro hb
      have hh := in_cross hb (hit_turn.mpr h) (hit_turn.mpr (by simpa))
      have ht := fixed_cross hq hh
      rw [turn_turn] at ht
      rw [← hc, ← ht] at hh
      exact hh.1
  · simp [joined,k]

theorem cross_join (i : Fin d) (b : Fin 2) (P Q : Fam d) :
    cross i (join i b P Q) = cross i P := by
  ext B
  have hh (h : hit i 0 B ∧ hit i 1 B) : hit i b B := by
    fin_cases b
    · exact h.1
    · exact h.2
  exact ⟨fun h => ⟨(joined_near (hh h.2)).mp h.1, h.2⟩,
         fun h => ⟨(joined_near (hh h.2)).mpr h.1, h.2⟩⟩

theorem join_valid (b : Fin 2) (hp : P ∈ parts A) (hq : Q ∈ parts A)
    (hc : cross i P = cross i Q) : join i b P Q ∈ parts (reflectSet A i b) := by
  have hpp : P ∈ gkwPartitions 2 d {0,1,2} Aᶜ := Set.mem_toFinset.mp hp
  have hqq : Q ∈ gkwPartitions 2 d {0,1,2} Aᶜ := Set.mem_toFinset.mp hq
  apply Set.mem_toFinset.mpr
  refine ⟨?_,?_,?_⟩
  · intro B hB
    rcases joined.mp hB with h|h
    · exact hpp.1 B h.1
    · obtain ⟨r,hr,hh⟩ := hqq.1 _ h.1
      exact ⟨r,hr,by simpa only [turn_turn] using valid_turn hh i⟩
  · intro B hB C hC hne
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    by_cases h : x i = b
    · have hpB := (joined_near (show hit i b B from ⟨x,hx,h⟩)).mp hB
      have hpC := (joined_near (show hit i b C from ⟨x,hy,h⟩)).mp hC
      exact Set.disjoint_left.mp (hpp.2.1 hpB hpC hne) hx hy
    · have he : x i = opp b := (opp_eq (Ne.symm h)).symm
      have hqB := (joined_flip ⟨x,hx,he⟩ hp hq hc).mp hB
      have hqC := (joined_flip ⟨x,hy,he⟩ hp hq hc).mp hC
      have hd := hqq.2.1 hqB hqC (fun hbc => hne (turn_inj i hbc))
      have hbx : swap i x ∈ turn i B := by simpa [turn]
      have hcx : swap i x ∈ turn i C := by simpa [turn]
      exact Set.disjoint_left.mp hd hbx hcx
  · ext x
    change x ∈ ⋃₀ join i b P Q ↔ Function.update x i b ∈ Aᶜ
    by_cases h : x i = b
    · have he : Function.update x i b = x := by rw [← h, Function.update_eq_self]
      rw [he, ← hpp.2.2, Set.mem_sUnion, Set.mem_sUnion]
      exact ⟨fun ⟨B,hB,hx⟩ => ⟨B,(joined_near ⟨x,hx,h⟩).mp hB,hx⟩,
             fun ⟨B,hB,hx⟩ => ⟨B,(joined_near ⟨x,hx,h⟩).mpr hB,hx⟩⟩
    · have he : Function.update x i b = swap i x := by rw [swap, opp_eq h]
      have hk : x i = opp b := (opp_eq (Ne.symm h)).symm
      rw [he, ← hqq.2.2, Set.mem_sUnion, Set.mem_sUnion]
      constructor
      · rintro ⟨B,hB,hx⟩
        exact ⟨turn i B,(joined_flip ⟨x,hx,hk⟩ hp hq hc).mp hB,by simpa [turn]⟩
      · rintro ⟨B,hB,hx⟩
        have ht : x ∈ turn i B := hx
        exact ⟨turn i B,(joined_flip ⟨x,ht,hk⟩ hp hq hc).mpr (by simpa),ht⟩

theorem recover {P' Q' : Fam d}
    (h₀ : join i b P Q = join i b P' Q')
    (h₁ : join i (opp b) Q P = join i (opp b) Q' P') : P = P' := by
  ext B
  by_cases h : hit i b B
  · rw [← joined_near (Q := Q) h, h₀, joined_near h]
  have hm {R S : Fam d} :
      turn i B ∈ join i (opp b) S R ↔ B ∈ R := by
    rw [joined,hit_turn,opp_opp,turn_turn]
    simp [h]
  rw [← hm (S := Q), h₁, hm]

theorem mass_union (t : ℝ) (h : Disjoint P Q) :
    mass t (P ∪ Q) = mass t P * mass t Q := by
  have hg : Disjoint P.toFinset Q.toFinset := by
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      Set.disjoint_left.mp h (Set.mem_toFinset.mp h₁) (Set.mem_toFinset.mp h₂)
  rw [mass, Set.toFinset_union, Finset.prod_union hg]
  rfl

theorem mass_turn (i : Fin d) (t : ℝ) (P : Fam d) :
    mass t (turn i '' P) = mass t P := by
  have hm (R : Fam d) (B : Block d) : B ∈ R.toFinset ↔ B ∈ R := Set.mem_toFinset
  symm
  unfold mass
  refine Finset.prod_bij (fun B _ => turn i B) ?_ ?_ ?_ ?_
  · exact fun B h => (hm (turn i '' P) (turn i B)).mpr ⟨B, (hm P B).mp h, rfl⟩
  · exact fun _ _ _ _ he => turn_inj i he
  · intro B hB
    obtain ⟨C,hC,he⟩ := (hm (turn i '' P) B).mp hB
    exact ⟨C,Set.mem_toFinset.mpr hC,he⟩
  intro B _
  have ht : turn i B = swap i '' B := by
    ext x
    exact ⟨fun hx => ⟨swap i x,hx,swap_swap i x⟩,by
      rintro ⟨y,hy,rfl⟩
      simpa [turn]⟩
  have hs : Function.Injective (swap i) := Function.LeftInverse.injective (swap_swap i)
  rw [wt,wt,ht,Set.ncard_image_of_injective _ hs]

theorem mass_split (i : Fin d) (b : Fin 2) (t : ℝ) (P : Fam d) :
    mass t P = mass t (near i b P) * mass t (far i b P) := by
  have hd : Disjoint (near i b P) (far i b P) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have he : near i b P ∪ far i b P = P := by
    ext B
    simp only [Set.mem_union,near,far,Set.mem_ofPred_eq]
    tauto
  rw [← mass_union t hd,he]

theorem mass_join (i : Fin d) (b : Fin 2) (t : ℝ) (P Q : Fam d) :
    mass t (join i b P Q) = mass t (near i b P) * mass t (far i (opp b) Q) := by
  have hd : Disjoint (near i b P) (turn i '' far i (opp b) Q) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨B,hB,rfl⟩
    exact hB.2 (hit_turn.mp h.2)
  rw [join,mass_union t hd,mass_turn]

def fibre (i : Fin d) (C : Fam d) (A : Block d) : Finset (Fam d) :=
  (parts A).filter fun P => cross i P = C

def F (i : Fin d) (C : Fam d) (A : Block d) (t : ℝ) :=
  ∑ P ∈ fibre i C A, mass t P

theorem mass_nn {t : ℝ} (ht : 0 ≤ t) (P : Fam d) : 0 ≤ mass t P := by
  exact Finset.prod_nonneg fun B _ => by unfold wt; split <;> positivity

theorem F_nn (i : Fin d) (C : Fam d) (A : Block d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ F i C A t := Finset.sum_nonneg fun _ _ => mass_nn ht _

theorem F_sum (i : Fin d) (A : Block d) (t : ℝ) :
    (∑ C : Fam d, F i C A t) = Z t A := by
  unfold F fibre Z
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem fibre_ineq (A : Block d) (i : Fin d) (C : Fam d) {t : ℝ} (ht : 0 ≤ t) :
    F i C A t ^ 2 ≤ F i C (reflectSet A i 0) t * F i C (reflectSet A i 1) t := by
  let s := fibre i C A
  let r := fibre i C (reflectSet A i 0)
  let u := fibre i C (reflectSet A i 1)
  let f : Fam d × Fam d → Fam d × Fam d := fun p =>
    (join i 0 p.1 p.2, join i 1 p.2 p.1)
  let w : Fam d × Fam d → ℝ := fun p => mass t p.1 * mass t p.2
  have hf : Function.Injective f := by
    rintro ⟨P,Q⟩ ⟨P',Q'⟩ he
    change (join i 0 P Q, join i 1 Q P) = (join i 0 P' Q', join i 1 Q' P') at he
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
    exact Prod.ext (recover h₀ h₁) (recover h₁ h₀)
  have hw (p : Fam d × Fam d) : w (f p) = w p := by
    rcases p with ⟨P,Q⟩
    change mass t (join i 0 P Q) * mass t (join i 1 Q P) = mass t P * mass t Q
    rw [mass_join,mass_join,mass_split i 0 t P,mass_split i 1 t Q]
    change mass t (near i 0 P) * mass t (far i 1 Q) *
      (mass t (near i 1 Q) * mass t (far i 0 P)) = _
    ring
  have hsub : (s ×ˢ s).image f ⊆ r ×ˢ u := by
    intro p hp
    obtain ⟨⟨P,Q⟩,hm,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
    obtain ⟨hp,hcp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hcq⟩ := Finset.mem_filter.mp hq
    have hc : cross i P = cross i Q := hcp.trans hcq.symm
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨join_valid 0 hp hq hc,(cross_join _ _ P Q).trans hcp⟩,
       Finset.mem_filter.mpr ⟨join_valid 1 hq hp hc.symm,(cross_join _ _ Q P).trans hcq⟩⟩
  have hsum (a b : Finset (Fam d)) :
      (∑ p ∈ a ×ˢ b, w p) = (∑ P ∈ a, mass t P) * ∑ Q ∈ b, mass t Q := by
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum,w]
  have hl : (∑ p ∈ (s ×ˢ s).image f, w p) ≤ ∑ p ∈ r ×ˢ u, w p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      mul_nonneg (mass_nn ht p.1) (mass_nn ht p.2)
  rw [Finset.sum_image hf.injOn] at hl
  simp only [hw] at hl
  rw [hsum, hsum] at hl
  rw [sq]
  exact hl

end Reflection
open Reflection
theorem reflect_Z {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (A : Block d) (i : Fin d) :
    Z t A ^ 2 ≤ Z t (reflectSet A i 0) * Z t (reflectSet A i 1) := by
  let f (C : Fam d) := Real.sqrt (F i C (reflectSet A i 0) t)
  let g (C : Fam d) := Real.sqrt (F i C (reflectSet A i 1) t)
  have hm (C : Fam d) : F i C A t ≤ f C * g C := by
    have he : (f C * g C)^2 = F i C (reflectSet A i 0) t * F i C (reflectSet A i 1) t := by
      rw [mul_pow,Real.sq_sqrt (F_nn _ _ _ ht),Real.sq_sqrt (F_nn _ _ _ ht)]
    exact le_of_sq_le_sq ((fibre_ineq A i C ht).trans_eq he.symm)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← F_sum i A, ← F_sum i (reflectSet A i 0), ← F_sum i (reflectSet A i 1)]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => F_nn _ _ _ ht)
    (Finset.sum_le_sum fun C _ => hm C) 2).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simpa only [f,g,Real.sq_sqrt (F_nn _ _ _ ht)] using hcs

end
end BinGKW

open Filter Topology
open scoped Classical
namespace BinGKW
noncomputable section
variable {d : ℕ} {t : ℝ}

lemma reflect_ok (d : ℕ) (s : ℝ) (hs : 0 ≤ s) : ReflectOK d s := reflect_Z hs

lemma rec_ok (d : ℕ) (s : ℝ) : RecOK d s := recur s

lemma total_strict (hd : 0 < d) (ht : 0 ≤ t) : 0 < total d t := by
  have h := floor_mass hd (reflect_ok d) (rec_ok d) (der_ok d) ht
  exact lt_of_le_of_ne (total_nn d ht) (by intro he; rw [← he, zero_mul] at h; norm_num at h)

lemma lower_deriv (hd : 4 ≤ d) (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    rate d / 2000000000 ≤ (∑ v : V d, Z t {v}) / total d t := by
  have ht : 0 < t := by linarith
  have hh := floor_mass (by omega : 0 < d) (reflect_ok d) (rec_ok d) (der_ok d) ht.le
  have hc (A : Block d) : rho t A ≤ (3 / Real.sqrt (d:ℝ)) ^ A.ncard := by
    rw [rho,div_le_iff₀ (total_pos d ht),mul_comm]
    exact chess ht.le (by positivity) hh (reflect_ok d _ ht.le) _
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => moment hd hl hu v (rec_ok d _) (forced t) hc)
  simp only [rho, Finset.sum_const, Finset.card_univ, V, GKWPoint, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_div] at hs
  exact le_trans (le_of_eq (by unfold rate; ring)) hs

lemma log_step (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ s ∈ Set.Ioo a (1:ℝ), (∑ v : V d, Z s {v}) / total d s =
      (Real.log (total d 1) - Real.log (total d a)) / (1-a) := by
  refine exists_hasDerivAt_eq_slope (fun s => Real.log (total d s))
    (fun s => (∑ v : V d, Z s {v}) / total d s) ha' ?_ ?_
  · exact (total_cont d).continuousOn.log (fun _ hs => (total_strict hd (ha.trans hs.1)).ne')
  · intro s hs
    exact (der_ok d s (ha.trans_lt hs.1)).log (total_strict hd (ha.trans hs.1.le)).ne'

theorem solved :
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    let a := Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2})
    c * (gkwN d / Real.sqrt d) ≤ a ∧ a ≤ C * (gkwN d / Real.sqrt d) := by
  refine ⟨1/2000000000, 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with d hd
  have hp : 0 < d := by omega
  have h0 := total_strict hp (le_refl (0:ℝ))
  have h1 := total_pos d (show (0:ℝ) < 1 by norm_num)
  have he : rate d = 2 * (gkwN d / Real.sqrt d) := by
    unfold rate gkwN
    rw [show (2:ℝ)^d = 2^(d-1) * 2 from by rw [← pow_succ, Nat.sub_add_cancel hp]]
    ring
  dsimp only
  rw [← wt_one, ← wt_zero, Real.log_div h1.ne' h0.ne']
  constructor
  · obtain ⟨s,hs,heq⟩ := log_step hp (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have h := lower_deriv hd hs.1.le hs.2.le
    rw [heq, he] at h
    have hm := Real.log_le_log h0 (mono_total d (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (show (0:ℝ) ≤ 1/2 by norm_num)) (by norm_num))
    have h' := (le_div_iff₀ (show (0:ℝ) < 1 - 1/2 by norm_num)).mp h
    linarith only [h',hm]
  · obtain ⟨s,hs,heq⟩ := log_step hp (le_refl (0:ℝ)) (by norm_num)
    have h := (div_le_iff₀ (total_pos d hs.1)).mpr
      (ub_deriv hp (reflect_ok d) (rec_ok d) hs.1.le)
    rw [heq,he,sub_zero,div_one] at h
    exact h

end
end BinGKW
