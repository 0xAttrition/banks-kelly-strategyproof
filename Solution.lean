module

@[expose] public section

/-!
# The Banks set is Kelly-strategyproof: proof

Same definitions and theorems as `Challenge.lean`.
-/

namespace BanksKelly

/-- A strict tournament on `n` vertices (`Fin n`): irreflexive, complete, asymmetric. -/
structure Tournament (n : Nat) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ v : Fin n, beats v v = false
  complete_asym : ∀ u v : Fin n, u ≠ v → beats u v = !beats v u

/-- A subset `S : Fin n → Bool` is transitive in `T` if `beats` is transitive on `S`. -/
def IsTransitiveSubset {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, S a = true → S b = true → S c = true →
    T.beats a b = true → T.beats b c = true → T.beats a c = true

/-- `v` is the top (maximum) vertex of subset `S`: `v ∈ S` and `v` beats every other vertex in `S`. -/
def IsTopOf {n : Nat} (T : Tournament n) (S : Fin n → Bool) (v : Fin n) : Prop :=
  S v = true ∧ ∀ u : Fin n, S u = true → u ≠ v → T.beats v u = true

/-- `S` is an inclusion-maximal transitive subtournament of `T`. -/
def IsMaximalTransitive {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  IsTransitiveSubset T S ∧
  ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
    (∀ x : Fin n, S x = true → S' x = true) →
    (∀ x : Fin n, S' x = true → S x = true)

/-- The Banks set `BA(T)`: vertices that are the top element of some inclusion-maximal
    transitive subtournament of `T`. -/
def InBanks {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ S : Fin n → Bool, IsMaximalTransitive T S ∧ IsTopOf T S v

/-- A strict linear order on `Fin n`, represented by an injective rank function `pos : Fin n → Fin n`
    where `0` is most preferred and `n - 1` is least preferred (`a ≻_P b ↔ P.pos a < P.pos b`). -/
structure LinearOrder (n : Nat) where
  pos : Fin n → Fin n
  inj : ∀ u v : Fin n, pos u = pos v → u = v

/-- Strict Kelly dominance `Y ≻^K_P X`. -/
def KellyDominates {n : Nat} (P : LinearOrder n) (Y X : Fin n → Prop) : Prop :=
  (∀ y x : Fin n, Y y → X x → y = x ∨ P.pos y < P.pos x) ∧
  (∃ y x : Fin n, Y y ∧ X x ∧ P.pos y < P.pos x)

/-- Number of voters in profile `R` who strictly prefer `a` over `b`. -/
def voteCount {n : Nat} (R : List (LinearOrder n)) (a b : Fin n) : Nat :=
  (R.filter fun P => decide (P.pos a < P.pos b)).length

/-- Majority relation of a profile `R`. -/
def MajorityTournamentOf {n : Nat} (R : List (LinearOrder n)) (T : Tournament n) : Prop :=
  ∀ a b : Fin n, T.beats a b = decide (voteCount R b a < voteCount R a b)

/-! ### Private Helpers -/

private theorem beats_ne {n : Nat} (T : Tournament n) {u v : Fin n}
    (h : T.beats u v = true) : u ≠ v := by
  intro heq
  subst heq
  rw [T.irrefl] at h
  exact Bool.false_ne_true h

private theorem beats_asym {n : Nat} (T : Tournament n) {u v : Fin n}
    (h : T.beats u v = true) : T.beats v u = false := by
  have hne := beats_ne T h
  have hca := T.complete_asym u v hne
  rw [h] at hca
  cases hv : T.beats v u
  · rfl
  · rw [hv] at hca; cases hca

private theorem beats_or_beats {n : Nat} (T : Tournament n) {u v : Fin n}
    (hne : u ≠ v) : T.beats u v = true ∨ T.beats v u = true := by
  have hca := T.complete_asym u v hne
  cases hv : T.beats v u
  · left; rw [hv] at hca; exact hca
  · right; rfl

/-! ### Part 1: Banks Extension Lemma -/

private theorem exists_top_of_list {n : Nat} (T : Tournament n) (S : Fin n → Bool)
    (htrans : IsTransitiveSubset T S) :
    ∀ L : List (Fin n), L ≠ [] → (∀ x, x ∈ L → S x = true) →
      ∃ v, v ∈ L ∧ ∀ u, u ∈ L → u ≠ v → T.beats v u = true
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, by simp, fun u hu hne => by simp at hu; exact absurd hu hne⟩
  | a :: b :: rest, _, hmem => by
    have hrest_ne : (b :: rest) ≠ [] := List.cons_ne_nil _ _
    have hrest_mem : ∀ x, x ∈ (b :: rest) → S x = true :=
      fun x hx => hmem x (List.mem_cons_of_mem a hx)
    obtain ⟨v, hv_mem, hv_top⟩ := exists_top_of_list T S htrans (b :: rest) hrest_ne hrest_mem
    by_cases hav : a = v
    · refine ⟨v, List.mem_cons_of_mem a hv_mem, fun u hu hne => ?_⟩
      cases hu with
      | head => exact absurd hav hne
      | tail _ hu' => exact hv_top u hu' hne
    · cases beats_or_beats T hav with
      | inl hab =>
        refine ⟨a, List.mem_cons_self .., fun u hu hne => ?_⟩
        cases hu with
        | head => exact absurd rfl hne
        | tail _ hu' =>
          by_cases huv : u = v
          · subst huv; exact hab
          · exact htrans a v u (hmem a (List.mem_cons_self ..)) (hrest_mem v hv_mem)
              (hrest_mem u hu') hab (hv_top u hu' huv)
      | inr hba =>
        refine ⟨v, List.mem_cons_of_mem a hv_mem, fun u hu hne => ?_⟩
        cases hu with
        | head => exact hba
        | tail _ hu' => exact hv_top u hu' hne

private theorem exists_top_of_nonempty_transitive {n : Nat} (T : Tournament n) (S : Fin n → Bool)
    (htrans : IsTransitiveSubset T S) (hne : ∃ x : Fin n, S x = true) :
    ∃ v : Fin n, IsTopOf T S v := by
  let L := (List.finRange n).filter (fun x => S x)
  have hL_ne : L ≠ [] := by
    obtain ⟨x, hx⟩ := hne
    intro hnil
    have hmem : x ∈ L := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
    rw [hnil] at hmem
    cases hmem
  have hL_mem : ∀ x, x ∈ L → S x = true := fun x hx => (List.mem_filter.mp hx).2
  obtain ⟨v, hv_mem, hv_top⟩ := exists_top_of_list T S htrans L hL_ne hL_mem
  refine ⟨v, hL_mem v hv_mem, fun u hu hne_uv => ?_⟩
  exact hv_top u (List.mem_filter.mpr ⟨List.mem_finRange u, hu⟩) hne_uv

private def subCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun x => S x)).length

private theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ L : List α, (∀ x, p x = true → q x = true) →
      (L.filter p).length ≤ (L.filter q).length
  | [], _ => Nat.le_refl 0
  | a :: rest, himp => by
    simp only [List.filter_cons]
    have ih := filter_length_le_of_imp p q rest himp
    cases hp : p a
    · cases hq : q a
      · exact ih
      · simp; omega
    · have hq := himp a hp
      rw [hq]; simp; omega

private theorem filter_length_lt_of_imp_strict {α : Type} (p q : α → Bool) :
    ∀ L : List α, (∀ x, p x = true → q x = true) →
      (∃ w, w ∈ L ∧ p w = false ∧ q w = true) →
      (L.filter p).length < (L.filter q).length
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | a :: rest, himp, ⟨w, hmem, hpw, hqw⟩ => by
    simp only [List.filter_cons]
    cases hmem with
    | head =>
      rw [hpw, hqw]; simp
      have hle := filter_length_le_of_imp p q rest himp
      omega
    | tail _ hw_rest =>
      have ih := filter_length_lt_of_imp_strict p q rest himp ⟨w, hw_rest, hpw, hqw⟩
      cases hp : p a
      · cases hq : q a
        · exact ih
        · simp; omega
      · have hq := himp a hp
        rw [hq]; simp; omega

private theorem subCard_le_n {n : Nat} (S : Fin n → Bool) : subCard S ≤ n := by
  unfold subCard
  have h1 := List.length_filter_le (fun x => S x) (List.finRange n)
  rw [List.length_finRange] at h1
  exact h1

private theorem subCard_lt_of_ssubset {n : Nat} (S S' : Fin n → Bool)
    (hsub : ∀ x, S x = true → S' x = true)
    (w : Fin n) (hSw : S w = false) (hS'w : S' w = true) :
    subCard S < subCard S' :=
  filter_length_lt_of_imp_strict S S' (List.finRange n) hsub ⟨w, List.mem_finRange w, hSw, hS'w⟩

private theorem exists_maximal_extension {n : Nat} (T : Tournament n) :
    ∀ k : Nat, ∀ S : Fin n → Bool,
      n - subCard S ≤ k →
      IsTransitiveSubset T S →
      ∃ M : Fin n → Bool, IsMaximalTransitive T M ∧ ∀ x, S x = true → M x = true
  | 0, S, hk, htrans => by
    refine ⟨S, ⟨htrans, fun S' _ hsub x hS'x => ?_⟩, fun _ hx => hx⟩
    cases hSx : S x
    · have hlt := subCard_lt_of_ssubset S S' hsub x hSx hS'x
      have hle := subCard_le_n S'
      omega
    · rfl
  | k + 1, S, hk, htrans => by
    by_cases hmax : IsMaximalTransitive T S
    · exact ⟨S, hmax, fun _ hx => hx⟩
    · have hnot : ¬ ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
          (∀ x, S x = true → S' x = true) → (∀ x, S' x = true → S x = true) := by
        intro hall; exact hmax ⟨htrans, hall⟩
      have hex : ∃ S' : Fin n → Bool, IsTransitiveSubset T S' ∧
          (∀ x, S x = true → S' x = true) ∧ ∃ w, S' w = true ∧ S w = false := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro S' htr' hsub x hS'x
        cases hSx : S x
        · exact absurd ⟨S', htr', hsub, x, hS'x, hSx⟩ hno
        · rfl
      obtain ⟨S', htr', hsub, w, hS'w, hSw⟩ := hex
      have hlt := subCard_lt_of_ssubset S S' hsub w hSw hS'w
      have hle := subCard_le_n S'
      have hk' : n - subCard S' ≤ k := by omega
      obtain ⟨M, hMmax, hMsub⟩ := exists_maximal_extension T k S' hk' htr'
      exact ⟨M, hMmax, fun x hx => hMsub x (hsub x hx)⟩

private theorem exists_banks_dominating_transitive {n : Nat} (T : Tournament n)
    (S : Fin n → Bool) (htrans : IsTransitiveSubset T S) (hne : ∃ x : Fin n, S x = true) :
    ∃ v : Fin n, InBanks T v ∧ (IsTopOf T S v ∨ ∀ m : Fin n, S m = true → T.beats v m = true) := by
  obtain ⟨M, hMmax, hMsub⟩ := exists_maximal_extension T n S (Nat.sub_le n _) htrans
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨v, hv_top⟩ := exists_top_of_nonempty_transitive T M hMmax.1 ⟨x0, hMsub x0 hx0⟩
  refine ⟨v, ⟨M, hMmax, hv_top⟩, ?_⟩
  cases hSv : S v
  · right
    intro m hSm
    have hne_mv : m ≠ v := by intro heq; subst heq; rw [hSv] at hSm; cases hSm
    exact hv_top.2 m (hMsub m hSm) hne_mv
  · left
    exact ⟨hSv, fun u hSu hne_uv => hv_top.2 u (hMsub u hSu) hne_uv⟩

/-! ### Part 2: Preservation Laws -/

private theorem pres_law1 {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (hflip : ∀ a b : Fin n, T.beats a b = true → T'.beats b a = true → P.pos a < P.pos b)
    {a b : Fin n} (hpos : P.pos a < P.pos b) (hba : T.beats b a = true) :
    T'.beats b a = true := by
  have hne : a ≠ b := by intro h; subst h; exact Nat.lt_irrefl _ hpos
  cases h : T'.beats b a
  · exfalso
    have hab' : T'.beats a b = true := by
      have hca := T'.complete_asym a b hne
      rw [h] at hca; exact hca
    have hlt := hflip b a hba hab'
    exact Nat.lt_asymm hpos hlt
  · rfl

private theorem pres_law2 {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (hflip : ∀ a b : Fin n, T.beats a b = true → T'.beats b a = true → P.pos a < P.pos b)
    {a b : Fin n} (hpos : P.pos a < P.pos b) (hab' : T'.beats a b = true) :
    T.beats a b = true := by
  have hne : a ≠ b := by intro h; subst h; exact Nat.lt_irrefl _ hpos
  cases h : T.beats a b
  · exfalso
    have hba : T.beats b a = true := by
      have hca := T.complete_asym b a (Ne.symm hne)
      rw [h] at hca; exact hca
    have hba' := pres_law1 T T' P hflip hpos hba
    have hfalse := beats_asym T' hab'
    rw [hba'] at hfalse; cases hfalse
  · rfl

/-! ### Part 3: Geometric Sum & Potential Function -/

private def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

private theorem listSum_append (L1 L2 : List Nat) :
    listSum (L1 ++ L2) = listSum L1 + listSum L2 := by
  induction L1 with
  | nil => simp [listSum]
  | cons a rest ih => simp [listSum, ih, Nat.add_assoc]

private theorem listSum_filter_split {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ L : List α,
      listSum (L.map f) =
        listSum ((L.filter p).map f) + listSum ((L.filter (fun x => !p x)).map f)
  | [] => rfl
  | a :: rest => by
    have ih := listSum_filter_split f p rest
    simp only [List.map_cons, List.filter_cons]
    cases hp : p a <;> simp [listSum] <;> omega

private theorem listSum_le_of_pointwise {α : Type} (f g : α → Nat) :
    ∀ L : List α, (∀ x, x ∈ L → f x ≤ g x) → listSum (L.map f) ≤ listSum (L.map g)
  | [], _ => Nat.le_refl 0
  | a :: rest, hle => by
    simp only [List.map_cons, listSum]
    have h1 := hle a (List.mem_cons_self ..)
    have h2 := listSum_le_of_pointwise f g rest (fun x hx => hle x (List.mem_cons_of_mem a hx))
    omega

private theorem listSum_lt_of_pointwise_strict {α : Type} (f g : α → Nat) :
    ∀ L : List α, (∀ x, x ∈ L → f x ≤ g x) →
      (∃ w, w ∈ L ∧ f w < g w) → listSum (L.map f) < listSum (L.map g)
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | a :: rest, hle, ⟨w, hmem, hlt⟩ => by
    simp only [List.map_cons, listSum]
    cases hmem with
    | head =>
      have h2 := listSum_le_of_pointwise f g rest (fun x hx => hle x (List.mem_cons_of_mem a hx))
      omega
    | tail _ hw =>
      have h1 := hle a (List.mem_cons_self ..)
      have h2 := listSum_lt_of_pointwise_strict f g rest
        (fun x hx => hle x (List.mem_cons_of_mem a hx)) ⟨w, hw, hlt⟩
      omega

private theorem nodup_filter_eq_length_le_one {α : Type} [BEq α] [LawfulBEq α] (c : α) :
    ∀ L : List α, L.Nodup → (L.filter (fun x => x == c)).length ≤ 1
  | [], _ => Nat.zero_le 1
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases h : (a == c)
    · exact nodup_filter_eq_length_le_one c rest hnd.2
    · have ha : a = c := beq_iff_eq.mp h
      subst ha
      have hnil : rest.filter (fun x => x == a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxa
        have heq : x = a := beq_iff_eq.mp hxa
        subst heq
        exact hnd.1 hx
      rw [hnil]; simp

private theorem sum_pow2_lt :
    ∀ m : Nat, ∀ L : List Nat, L.Nodup → (∀ x, x ∈ L → x < m) →
      listSum (L.map (fun x => 2 ^ x)) < 2 ^ m
  | 0, L, _, hlt => by
    cases L with
    | nil => simp [listSum]
    | cons a _ => exact absurd (hlt a (List.mem_cons_self ..)) (Nat.not_lt_zero a)
  | m + 1, L, hnd, hlt => by
    have hsplit := listSum_filter_split (fun x => 2 ^ x) (fun x => decide (x < m)) L
    rw [hsplit]
    have hL1_nd : (L.filter (fun x => decide (x < m))).Nodup := hnd.filter _
    have hL1_lt : ∀ x, x ∈ L.filter (fun x => decide (x < m)) → x < m :=
      fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have h1 := sum_pow2_lt m (L.filter (fun x => decide (x < m))) hL1_nd hL1_lt
    -- Every element of L2 = L.filter (fun x => !decide (x < m)) equals m.
    have hL2_eq : L.filter (fun x => !decide (x < m)) = L.filter (fun x => x == m) := by
      apply List.filter_congr
      intro x hx
      have hxm := hlt x hx
      by_cases hltm : x < m
      · have hne : x ≠ m := Nat.ne_of_lt hltm
        simp [hltm, hne]
      · have heq : x = m := by omega
        subst heq; simp
    rw [hL2_eq]
    have hlen := nodup_filter_eq_length_le_one m L hnd
    have h2 : listSum ((L.filter (fun x => x == m)).map (fun x => 2 ^ x)) ≤ 2 ^ m := by
      generalize hF : L.filter (fun x => x == m) = F at hlen ⊢
      cases F with
      | nil => simp [listSum]
      | cons a rest =>
        cases rest with
        | nil =>
          have ha_mem : a ∈ L.filter (fun x => x == m) := by rw [hF]; exact List.mem_cons_self ..
          have ham : a = m := beq_iff_eq.mp (List.mem_filter.mp ha_mem).2
          subst ham; simp [listSum]
        | cons _ _ => simp at hlen
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ L : List α, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f hinj rest hnd.2⟩
    intro hmem
    obtain ⟨b, hb_mem, hfb⟩ := List.mem_map.mp hmem
    have heq := hinj b a hfb
    subst heq
    exact hnd.1 hb_mem

private theorem listSum_pow2_increase_asc {n : Nat} (P : LinearOrder n)
    (A B : Fin n → Bool) (vstar : Fin n)
    (hA0 : A vstar = false) (hB1 : B vstar = true)
    (hkeep : ∀ u : Fin n, A u = true → P.pos vstar < P.pos u → B u = true) :
    listSum ((List.finRange n).map (fun u => if A u then 2 ^ (P.pos u).val else 0)) <
    listSum ((List.finRange n).map (fun u => if B u then 2 ^ (P.pos u).val else 0)) := by
  let fA : Fin n → Nat := fun u => if A u then 2 ^ (P.pos u).val else 0
  let fB : Fin n → Nat := fun u => if B u then 2 ^ (P.pos u).val else 0
  let p : Fin n → Bool := fun u => decide ((P.pos u).val < (P.pos vstar).val)
  rw [listSum_filter_split fA p (List.finRange n), listSum_filter_split fB p (List.finRange n)]
  -- Part 1: sum of fA over {u : pos u < pos vstar} < 2 ^ (pos vstar)
  have h1 : listSum (((List.finRange n).filter p).map fA) < 2 ^ (P.pos vstar).val := by
    let Lsub := ((List.finRange n).filter p).filter (fun u => A u)
    have hEq : listSum (((List.finRange n).filter p).map fA) =
        listSum (Lsub.map (fun u => 2 ^ (P.pos u).val)) := by
      have hs := listSum_filter_split fA (fun u => A u) ((List.finRange n).filter p)
      rw [hs]
      have hzero : listSum ((((List.finRange n).filter p).filter (fun u => !A u)).map fA) = 0 := by
        have hle : listSum ((((List.finRange n).filter p).filter (fun u => !A u)).map fA) ≤
            listSum ((((List.finRange n).filter p).filter (fun u => !A u)).map (fun _ => 0)) := by
          apply listSum_le_of_pointwise
          intro u hu
          have hAu : A u = false := by
            have := (List.mem_filter.mp hu).2
            cases h : A u <;> simp_all
          simp [fA, hAu]
        have hz : ∀ K : List (Fin n), listSum (K.map (fun _ => 0)) = 0 := by
          intro K; induction K with | nil => rfl | cons _ _ ih => simp [listSum, ih]
        rw [hz] at hle; omega
      rw [hzero, Nat.add_zero]
      have hmap : Lsub.map fA = Lsub.map (fun u => 2 ^ (P.pos u).val) := by
        apply List.map_congr_left
        intro u hu
        have hAu := (List.mem_filter.mp hu).2
        simp [fA, hAu]
      exact congrArg listSum hmap
    rw [hEq]
    have hmap_comp : Lsub.map (fun u => 2 ^ (P.pos u).val) =
        (Lsub.map (fun u => (P.pos u).val)).map (fun x => 2 ^ x) := by
      rw [List.map_map]; rfl
    rw [hmap_comp]
    apply sum_pow2_lt (P.pos vstar).val
    · apply nodup_map_of_inj (fun u => (P.pos u).val)
      · intro a b hab
        exact P.inj a b (Fin.ext hab)
      · exact ((List.nodup_finRange n).filter _).filter _
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hpu := (List.mem_filter.mp (List.mem_filter.mp hu).1).2
      exact of_decide_eq_true hpu
  -- Part 2: on {u : pos u >= pos vstar}, fA u <= fB u everywhere, and at vstar: fA=0, fB=2^(pos vstar)
  have h2 : listSum (((List.finRange n).filter (fun u => !p u)).map fA) + 2 ^ (P.pos vstar).val ≤
      listSum (((List.finRange n).filter (fun u => !p u)).map fB) := by
    let Lge := (List.finRange n).filter (fun u => !p u)
    let fA' : Fin n → Nat := fun u => if u == vstar then 2 ^ (P.pos vstar).val else fA u
    have hsplit_v := listSum_filter_split fA (fun u => u == vstar) Lge
    have hsplit_v' := listSum_filter_split fA' (fun u => u == vstar) Lge
    have hv_mem : vstar ∈ Lge := by
      rw [List.mem_filter]
      exact ⟨List.mem_finRange vstar, by simp [p]⟩
    have hLge_nd : Lge.Nodup := (List.nodup_finRange n).filter _
    have hfilt_v : Lge.filter (fun u => u == vstar) = [vstar] := by
      have hlen := nodup_filter_eq_length_le_one vstar Lge hLge_nd
      have hmem1 : vstar ∈ Lge.filter (fun u => u == vstar) :=
        List.mem_filter.mpr ⟨hv_mem, by simp⟩
      generalize hF : Lge.filter (fun u => u == vstar) = F at hlen hmem1 ⊢
      cases F with
      | nil => cases hmem1
      | cons a rest =>
        cases rest with
        | nil =>
          simp at hmem1; subst hmem1; rfl
        | cons _ _ => simp at hlen
    have hrest_eq : (Lge.filter (fun u => !(u == vstar))).map fA' =
        (Lge.filter (fun u => !(u == vstar))).map fA := by
      apply List.map_congr_left
      intro u hu
      have hne : u ≠ vstar := by
        have := (List.mem_filter.mp hu).2
        intro heq; subst heq; simp at this
      simp [fA', hne]
    have hsum_eq : listSum (Lge.map fA') = listSum (Lge.map fA) + 2 ^ (P.pos vstar).val := by
      rw [hsplit_v, hsplit_v', hfilt_v, hrest_eq]
      simp [fA, fA', hA0, listSum]; omega
    rw [← hsum_eq]
    apply listSum_le_of_pointwise
    intro u hu
    by_cases huv : u = vstar
    · subst huv; simp [fA', fB, hB1]
    · have hne_b : (u == vstar) = false := beq_false_of_ne huv
      simp only [fA', hne_b, Bool.false_eq_true, ↓reduceIte, fA, fB]
      cases hAu : A u
      · simp
      · have hle : (P.pos vstar).val ≤ (P.pos u).val := by
          have := (List.mem_filter.mp hu).2
          simp [p] at this; exact this
        have hpos_ne : (P.pos u).val ≠ (P.pos vstar).val :=
          fun heq => huv (P.inj u vstar (Fin.ext heq))
        have hgt : P.pos vstar < P.pos u := by
          show (P.pos vstar).val < (P.pos u).val; omega
        rw [hkeep u hAu hgt]; exact Nat.le_refl _
  omega

private theorem listSum_pow2_increase_desc {n : Nat} (P : LinearOrder n)
    (A B : Fin n → Bool) (vstar : Fin n)
    (hA0 : A vstar = false) (hB1 : B vstar = true)
    (hkeep : ∀ u : Fin n, A u = true → P.pos u < P.pos vstar → B u = true) :
    listSum ((List.finRange n).map (fun u => if A u then 2 ^ (n - 1 - (P.pos u).val) else 0)) <
    listSum ((List.finRange n).map (fun u => if B u then 2 ^ (n - 1 - (P.pos u).val) else 0)) := by
  -- Reduce to listSum_pow2_increase_asc via the reversed LinearOrder P_rev.
  let Prev : LinearOrder n := {
    pos := fun u => ⟨n - 1 - (P.pos u).val, by have := (P.pos u).isLt; omega⟩
    inj := fun u v h => by
      have hval : n - 1 - (P.pos u).val = n - 1 - (P.pos v).val := congrArg Fin.val h
      have hu := (P.pos u).isLt
      have hv := (P.pos v).isLt
      exact P.inj u v (Fin.ext (by omega))
  }
  apply listSum_pow2_increase_asc Prev A B vstar hA0 hB1
  intro u hAu hgt
  apply hkeep u hAu
  have hu := (P.pos u).isLt
  have hv := (P.pos vstar).isLt
  have hgt' : n - 1 - (P.pos vstar).val < n - 1 - (P.pos u).val := hgt
  show (P.pos u).val < (P.pos vstar).val
  omega

/-! ### Part 4: Main Proof (Good Chain Potential Argument) -/

private structure GoodChain {n : Nat} (T T' : Tournament n) where
  M : Fin n → Bool
  sub : ∀ u : Fin n, M u = true → InBanks T u ∨ InBanks T' u
  transT : IsTransitiveSubset T M
  agree : ∀ u v : Fin n, M u = true → M v = true → T.beats u v = T'.beats u v
  top : Fin n
  isTop : IsTopOf T M top

private theorem GoodChain.transT' {n : Nat} {T T' : Tournament n} (gc : GoodChain T T') :
    IsTransitiveSubset T' gc.M := by
  intro a b c ha hb hc hab hbc
  rw [← gc.agree a c ha hc]
  rw [← gc.agree a b ha hb] at hab
  rw [← gc.agree b c hb hc] at hbc
  exact gc.transT a b c ha hb hc hab hbc

private theorem GoodChain.isTop' {n : Nat} {T T' : Tournament n} (gc : GoodChain T T') :
    IsTopOf T' gc.M gc.top :=
  ⟨gc.isTop.1, fun u hu hne => by rw [← gc.agree gc.top u gc.isTop.1 hu]; exact gc.isTop.2 u hu hne⟩

private noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

private theorem propBool_eq_false (P : Prop) : propBool P = false ↔ ¬ P :=
  @decide_eq_false_iff_not P (Classical.propDecidable P)

private noncomputable def phi {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (M : Fin n → Bool) : Nat :=
  listSum ((List.finRange n).map (fun u =>
    if M u && propBool (InBanks T u ∧ ¬ InBanks T' u) then 2 ^ (n - 1 - (P.pos u).val) else 0)) +
  listSum ((List.finRange n).map (fun u =>
    if M u && propBool (InBanks T' u ∧ ¬ InBanks T u) then 2 ^ (P.pos u).val else 0))

private theorem phi_le_bound {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (M : Fin n → Bool) : phi T T' P M ≤ 2 * (n * 2 ^ n) := by
  unfold phi
  have hbound : ∀ (f : Fin n → Nat), (∀ u, f u ≤ 2 ^ n) →
      listSum ((List.finRange n).map f) ≤ n * 2 ^ n := by
    intro f hf
    have h1 := listSum_le_of_pointwise f (fun _ => 2 ^ n) (List.finRange n) (fun u _ => hf u)
    have hconst : ∀ (c : Nat) (L : List (Fin n)), listSum (L.map (fun _ => c)) = L.length * c := by
      intro c L
      induction L with
      | nil => simp [listSum]
      | cons _ rest ih => simp [listSum, ih, Nat.succ_mul, Nat.add_comm]
    rw [hconst, List.length_finRange] at h1
    exact h1
  have h1 := hbound (fun u =>
    if M u && propBool (InBanks T u ∧ ¬ InBanks T' u) then 2 ^ (n - 1 - (P.pos u).val) else 0) (by
      intro u
      split
      · exact Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
      · exact Nat.zero_le _)
  have h2 := hbound (fun u =>
    if M u && propBool (InBanks T' u ∧ ¬ InBanks T u) then 2 ^ (P.pos u).val else 0) (by
      intro u
      split
      · exact Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_of_lt (P.pos u).isLt)
      · exact Nat.zero_le _)
  omega

private theorem good_chain_step {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (hflip : ∀ a b : Fin n, T.beats a b = true → T'.beats b a = true → P.pos a < P.pos b)
    (hkelly : KellyDominates P (InBanks T') (InBanks T))
    (gc : GoodChain T T')
    (hinv : ∀ k : Fin n, InBanks T k → InBanks T' k → gc.M k = true ∧ gc.top ≠ k) :
    ∃ gc' : GoodChain T T',
      (∀ k : Fin n, InBanks T k → InBanks T' k → gc'.M k = true ∧ gc'.top ≠ k) ∧
      phi T T' P gc.M < phi T T' P gc'.M := by
  -- Top of gc cannot be in both BA(T) and BA(T').
  have htop_not_both : ¬ (InBanks T gc.top ∧ InBanks T' gc.top) := by
    intro ⟨h1, h2⟩; exact (hinv gc.top h1 h2).2 rfl
  have htop_mem := gc.sub gc.top gc.isTop.1
  cases htop_mem with
  | inr htopY =>
    -- Case 1: top ∈ BA(T') \ BA(T)
    have htopNotX : ¬ InBanks T gc.top := fun hX => htop_not_both ⟨hX, htopY⟩
    obtain ⟨xstar, hxstarX, hxstar_dom⟩ :=
      exists_banks_dominating_transitive T gc.M gc.transT ⟨gc.top, gc.isTop.1⟩
    have hxstar_beats_all : ∀ m : Fin n, gc.M m = true → T.beats xstar m = true := by
      cases hxstar_dom with
      | inl htop =>
        exfalso
        by_cases heq : xstar = gc.top
        · subst heq; exact htopNotX hxstarX
        · have h1 := gc.isTop.2 xstar htop.1 heq
          have h2 := htop.2 gc.top gc.isTop.1 (Ne.symm heq)
          have hf := beats_asym T h1
          rw [h2] at hf; cases hf
      | inr hall => exact hall
    have hxstarNotM : gc.M xstar = false := by
      cases h : gc.M xstar
      · rfl
      · exfalso
        have hself := hxstar_beats_all xstar h
        rw [T.irrefl] at hself; cases hself
    have hxstarNotY : ¬ InBanks T' xstar := by
      intro hxstarY
      have hk_in := (hinv xstar hxstarX hxstarY).1
      rw [hxstarNotM] at hk_in; cases hk_in
    -- Build M' = {xstar} ∪ {m ∈ M : T'.beats xstar m = true}
    let M' : Fin n → Bool := fun u => decide (u = xstar) || (gc.M u && T'.beats xstar u)
    have hM'_sub : ∀ u, M' u = true → InBanks T u ∨ InBanks T' u := by
      intro u hu
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hu
      cases hu with
      | inl heq => subst heq; exact Or.inl hxstarX
      | inr h => exact gc.sub u h.1
    have hM'_top : IsTopOf T M' xstar := by
      refine ⟨by simp [M'], fun u hu hne => ?_⟩
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hu
      cases hu with
      | inl heq => exact absurd heq hne
      | inr h => exact hxstar_beats_all u h.1
    have hM'_agree : ∀ u v, M' u = true → M' v = true → T.beats u v = T'.beats u v := by
      intro u v hu hv
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hu hv
      cases hu with
      | inl heq_u =>
        subst heq_u
        cases hv with
        | inl heq_v => subst heq_v; rw [T.irrefl, T'.irrefl]
        | inr hv' => rw [hxstar_beats_all v hv'.1, hv'.2]
      | inr hu' =>
        cases hv with
        | inl heq_v =>
          subst heq_v
          rw [beats_asym T (hxstar_beats_all u hu'.1), beats_asym T' hu'.2]
        | inr hv' => exact gc.agree u v hu'.1 hv'.1
    have hM'_trans : IsTransitiveSubset T M' := by
      intro a b c ha hb hc hab hbc
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at ha hb hc
      cases ha with
      | inl heq_a =>
        subst heq_a
        cases hc with
        | inl heq_c =>
          subst heq_c
          cases hb with
          | inl heq_b => subst heq_b; rw [T.irrefl] at hab; cases hab
          | inr hb' =>
            have h1 := hxstar_beats_all b hb'.1
            have h2 := beats_asym T h1
            rw [hbc] at h2; cases h2
        | inr hc' => exact hxstar_beats_all c hc'.1
      | inr ha' =>
        cases hb with
        | inl heq_b =>
          subst heq_b
          have hf := beats_asym T (hxstar_beats_all a ha'.1)
          rw [hab] at hf; cases hf
        | inr hb' =>
          cases hc with
          | inl heq_c =>
            subst heq_c
            have hf := beats_asym T (hxstar_beats_all b hb'.1)
            rw [hbc] at hf; cases hf
          | inr hc' => exact gc.transT a b c ha'.1 hb'.1 hc'.1 hab hbc
    let gc' : GoodChain T T' := {
      M := M', sub := hM'_sub, transT := hM'_trans,
      agree := hM'_agree, top := xstar, isTop := hM'_top
    }
    -- Check invariant for overlap vertex k
    have hinv' : ∀ k : Fin n, InBanks T k → InBanks T' k → gc'.M k = true ∧ gc'.top ≠ k := by
      intro k hkX hkY
      have hne_kx : k ≠ xstar := fun heq => hxstarNotY (heq ▸ hkY)
      have hpos : P.pos k < P.pos xstar := by
        cases hkelly.1 k xstar hkY hxstarX with
        | inl heq => exact absurd heq hne_kx
        | inr hlt => exact hlt
      have hkM := (hinv k hkX hkY).1
      have hxk' := pres_law1 T T' P hflip hpos (hxstar_beats_all k hkM)
      exact ⟨by simp [gc', M', hkM, hxk'], Ne.symm hne_kx⟩
    -- Check phi(gc'.M) > phi(gc.M):
    -- 1. Y\X part is unchanged.
    have hY_eq : ∀ u : Fin n,
        (gc.M u && propBool (InBanks T' u ∧ ¬ InBanks T u)) =
        (M' u && propBool (InBanks T' u ∧ ¬ InBanks T u)) := by
      intro u
      by_cases hY : InBanks T' u ∧ ¬ InBanks T u
      · rw [(propBool_eq_true _).mpr hY, Bool.and_true, Bool.and_true]
        cases hMu : gc.M u
        · have hne : u ≠ xstar := fun heq => hY.2 (heq ▸ hxstarX)
          simp [M', hne, hMu]
        · have hne : u ≠ xstar := fun heq => hY.2 (heq ▸ hxstarX)
          have hpos : P.pos u < P.pos xstar := by
            cases hkelly.1 u xstar hY.1 hxstarX with
            | inl heq => exact absurd heq hne
            | inr hlt => exact hlt
          have hxu' := pres_law1 T T' P hflip hpos (hxstar_beats_all u hMu)
          simp [M', hMu, hxu']
      · rw [(propBool_eq_false _).mpr hY, Bool.and_false, Bool.and_false]
    -- 2. X\Y part strictly increases.
    have hX_lt := listSum_pow2_increase_desc P
      (fun u => gc.M u && propBool (InBanks T u ∧ ¬ InBanks T' u))
      (fun u => M' u && propBool (InBanks T u ∧ ¬ InBanks T' u))
      xstar
      (by simp [hxstarNotM])
      (by simp [M', (propBool_eq_true _).mpr (And.intro hxstarX hxstarNotY)])
      (by
        intro u hAu hlt
        simp only [Bool.and_eq_true, propBool_eq_true] at hAu ⊢
        have hxu' := pres_law1 T T' P hflip hlt (hxstar_beats_all u hAu.1)
        exact ⟨by simp [M', hAu.1, hxu'], hAu.2⟩)
    refine ⟨gc', hinv', ?_⟩
    unfold phi
    have hY_sum_eq :
        listSum ((List.finRange n).map (fun u =>
          if gc.M u && propBool (InBanks T' u ∧ ¬ InBanks T u) then 2 ^ (P.pos u).val else 0)) =
        listSum ((List.finRange n).map (fun u =>
          if M' u && propBool (InBanks T' u ∧ ¬ InBanks T u) then 2 ^ (P.pos u).val else 0)) := by
      congr 1; apply List.map_congr_left; intro u _; rw [hY_eq u]
    show _ + _ < _ + _
    rw [hY_sum_eq]
    exact Nat.add_lt_add_right hX_lt _
  | inl htopX =>
    -- Case 2: top ∈ BA(T) \ BA(T') (exact dual.)
    have htopNotY : ¬ InBanks T' gc.top := fun hY => htop_not_both ⟨htopX, hY⟩
    obtain ⟨ystar, hystarY, hystar_dom⟩ :=
      exists_banks_dominating_transitive T' gc.M gc.transT' ⟨gc.top, gc.isTop.1⟩
    have hystar_beats_all' : ∀ m : Fin n, gc.M m = true → T'.beats ystar m = true := by
      cases hystar_dom with
      | inl htop =>
        exfalso
        by_cases heq : ystar = gc.top
        · subst heq; exact htopNotY hystarY
        · have h1 := gc.isTop'.2 ystar htop.1 heq
          have h2 := htop.2 gc.top gc.isTop.1 (Ne.symm heq)
          have hf := beats_asym T' h1
          rw [h2] at hf; cases hf
      | inr hall => exact hall
    have hystarNotM : gc.M ystar = false := by
      cases h : gc.M ystar
      · rfl
      · exfalso
        have hself := hystar_beats_all' ystar h
        rw [T'.irrefl] at hself; cases hself
    have hystarNotX : ¬ InBanks T ystar := by
      intro hystarX
      have hk_in := (hinv ystar hystarX hystarY).1
      rw [hystarNotM] at hk_in; cases hk_in
    let M' : Fin n → Bool := fun u => decide (u = ystar) || (gc.M u && T.beats ystar u)
    have hM'_sub : ∀ u, M' u = true → InBanks T u ∨ InBanks T' u := by
      intro u hu
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hu
      cases hu with
      | inl heq => subst heq; exact Or.inr hystarY
      | inr h => exact gc.sub u h.1
    have hM'_top : IsTopOf T M' ystar := by
      refine ⟨by simp [M'], fun u hu hne => ?_⟩
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hu
      cases hu with
      | inl heq => exact absurd heq hne
      | inr h => exact h.2
    have hM'_agree : ∀ u v, M' u = true → M' v = true → T.beats u v = T'.beats u v := by
      intro u v hu hv
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hu hv
      cases hu with
      | inl heq_u =>
        subst heq_u
        cases hv with
        | inl heq_v => subst heq_v; rw [T.irrefl, T'.irrefl]
        | inr hv' => rw [hv'.2, hystar_beats_all' v hv'.1]
      | inr hu' =>
        cases hv with
        | inl heq_v =>
          subst heq_v
          rw [beats_asym T hu'.2, beats_asym T' (hystar_beats_all' u hu'.1)]
        | inr hv' => exact gc.agree u v hu'.1 hv'.1
    have hM'_trans : IsTransitiveSubset T M' := by
      intro a b c ha hb hc hab hbc
      simp only [M', Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at ha hb hc
      cases ha with
      | inl heq_a =>
        subst heq_a
        cases hc with
        | inl heq_c =>
          subst heq_c
          cases hb with
          | inl heq_b => subst heq_b; rw [T.irrefl] at hab; cases hab
          | inr hb' =>
            have hf := beats_asym T hb'.2
            rw [hbc] at hf; cases hf
        | inr hc' => exact hc'.2
      | inr ha' =>
        cases hb with
        | inl heq_b =>
          subst heq_b
          have hf := beats_asym T ha'.2
          rw [hab] at hf; cases hf
        | inr hb' =>
          cases hc with
          | inl heq_c =>
            subst heq_c
            have hf := beats_asym T hb'.2
            rw [hbc] at hf; cases hf
          | inr hc' => exact gc.transT a b c ha'.1 hb'.1 hc'.1 hab hbc
    let gc' : GoodChain T T' := {
      M := M', sub := hM'_sub, transT := hM'_trans,
      agree := hM'_agree, top := ystar, isTop := hM'_top
    }
    have hinv' : ∀ k : Fin n, InBanks T k → InBanks T' k → gc'.M k = true ∧ gc'.top ≠ k := by
      intro k hkX hkY
      have hne_yk : ystar ≠ k := fun heq => hystarNotX (heq ▸ hkX)
      have hpos : P.pos ystar < P.pos k := by
        cases hkelly.1 ystar k hystarY hkX with
        | inl heq => exact absurd heq hne_yk
        | inr hlt => exact hlt
      have hkM := (hinv k hkX hkY).1
      have hyk := pres_law2 T T' P hflip hpos (hystar_beats_all' k hkM)
      exact ⟨by simp [gc', M', hkM, hyk], hne_yk⟩
    have hX_eq : ∀ u : Fin n,
        (gc.M u && propBool (InBanks T u ∧ ¬ InBanks T' u)) =
        (M' u && propBool (InBanks T u ∧ ¬ InBanks T' u)) := by
      intro u
      by_cases hX : InBanks T u ∧ ¬ InBanks T' u
      · rw [(propBool_eq_true _).mpr hX, Bool.and_true, Bool.and_true]
        cases hMu : gc.M u
        · have hne : u ≠ ystar := fun heq => hX.2 (heq ▸ hystarY)
          simp [M', hne, hMu]
        · have hne : ystar ≠ u := fun heq => hX.2 (heq ▸ hystarY)
          have hpos : P.pos ystar < P.pos u := by
            cases hkelly.1 ystar u hystarY hX.1 with
            | inl heq => exact absurd heq hne
            | inr hlt => exact hlt
          have hyu := pres_law2 T T' P hflip hpos (hystar_beats_all' u hMu)
          simp [M', hMu, hyu]
      · rw [(propBool_eq_false _).mpr hX, Bool.and_false, Bool.and_false]
    have hY_lt := listSum_pow2_increase_asc P
      (fun u => gc.M u && propBool (InBanks T' u ∧ ¬ InBanks T u))
      (fun u => M' u && propBool (InBanks T' u ∧ ¬ InBanks T u))
      ystar
      (by simp [hystarNotM])
      (by simp [M', (propBool_eq_true _).mpr (And.intro hystarY hystarNotX)])
      (by
        intro u hAu hlt
        simp only [Bool.and_eq_true, propBool_eq_true] at hAu ⊢
        have hyu := pres_law2 T T' P hflip hlt (hystar_beats_all' u hAu.1)
        exact ⟨by simp [M', hAu.1, hyu], hAu.2⟩)
    refine ⟨gc', hinv', ?_⟩
    unfold phi
    have hX_sum_eq :
        listSum ((List.finRange n).map (fun u =>
          if gc.M u && propBool (InBanks T u ∧ ¬ InBanks T' u) then 2 ^ (n - 1 - (P.pos u).val) else 0)) =
        listSum ((List.finRange n).map (fun u =>
          if M' u && propBool (InBanks T u ∧ ¬ InBanks T' u) then 2 ^ (n - 1 - (P.pos u).val) else 0)) := by
      congr 1; apply List.map_congr_left; intro u _; rw [hX_eq u]
    show _ + _ < _ + _
    rw [hX_sum_eq]
    exact Nat.add_lt_add_left hY_lt _

private theorem iterate_good_chain {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (hflip : ∀ a b : Fin n, T.beats a b = true → T'.beats b a = true → P.pos a < P.pos b)
    (hkelly : KellyDominates P (InBanks T') (InBanks T))
    (gc0 : GoodChain T T')
    (hinv0 : ∀ k : Fin n, InBanks T k → InBanks T' k → gc0.M k = true ∧ gc0.top ≠ k) :
    ∀ steps : Nat, ∃ gc : GoodChain T T',
      (∀ k : Fin n, InBanks T k → InBanks T' k → gc.M k = true ∧ gc.top ≠ k) ∧
      phi T T' P gc0.M + steps ≤ phi T T' P gc.M
  | 0 => ⟨gc0, hinv0, Nat.le_refl _⟩
  | s + 1 => by
    obtain ⟨gc, hinv, hle⟩ := iterate_good_chain T T' P hflip hkelly gc0 hinv0 s
    obtain ⟨gc', hinv', hlt⟩ := good_chain_step T T' P hflip hkelly gc hinv
    exact ⟨gc', hinv', by omega⟩

private theorem isTransitive_pair {n : Nat} (T : Tournament n) {x y : Fin n}
    (hxy : T.beats x y = true) :
    IsTransitiveSubset T (fun u => decide (u = x) || decide (u = y)) := by
  intro a b c ha hb hc hab hbc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · rw [T.irrefl] at hab; cases hab
  · exact hxy
  · have hf := beats_asym T hxy; rw [hbc] at hf; cases hf
  · rw [T.irrefl] at hbc; cases hbc
  · have hf := beats_asym T hxy; rw [hab] at hf; cases hf
  · have hf := beats_asym T hxy; rw [hab] at hf; cases hf
  · rw [T.irrefl] at hab; cases hab
  · rw [T.irrefl] at hab; cases hab

private theorem overlap_unique {n : Nat} (T T' : Tournament n) (P : LinearOrder n)
    (hkelly : KellyDominates P (InBanks T') (InBanks T))
    {k1 k2 : Fin n} (h1X : InBanks T k1) (h1Y : InBanks T' k1)
    (h2X : InBanks T k2) (h2Y : InBanks T' k2) : k1 = k2 := by
  cases hkelly.1 k1 k2 h1Y h2X with
  | inl heq => exact heq
  | inr hlt1 =>
    cases hkelly.1 k2 k1 h2Y h1X with
    | inl heq => exact heq.symm
    | inr hlt2 => exact absurd hlt2 (Nat.lt_asymm hlt1)

/-- Theorem 1 (Tournament form): Single-voter Kelly-strategyproofness of the Banks set. -/
theorem banks_kelly_strategyproof_tournament :
    ∀ (n : Nat) (T T' : Tournament n) (P : LinearOrder n),
      (∀ a b : Fin n, T.beats a b = true → T'.beats b a = true → P.pos a < P.pos b) →
      ¬ KellyDominates P (InBanks T') (InBanks T) := by
  intro n T T' P hflip hkelly
  -- Build initial GoodChain gc0 satisfying the overlap invariant
  have hinit : ∃ gc0 : GoodChain T T',
      ∀ k : Fin n, InBanks T k → InBanks T' k → gc0.M k = true ∧ gc0.top ≠ k := by
    by_cases hov : ∃ k : Fin n, InBanks T k ∧ InBanks T' k
    · obtain ⟨k, hkX, hkY⟩ := hov
      -- From strict Kelly dominance, ∃ y ∈ Y, x ∈ X with P.pos y < P.pos x
      obtain ⟨y0, x0, hy0Y, hx0X, hlt_yx⟩ := hkelly.2
      -- Either y0 ≠ k (so Y \ {k} ≠ ∅) or x0 ≠ k (so X \ {k} ≠ ∅)
      by_cases hyk : y0 ≠ k
      · -- k is not a Condorcet winner of T' (otherwise BA(T') = {k}, contradicting y0 ∈ BA(T'))
        have hnotCW : ∃ w : Fin n, T'.beats w k = true := by
          apply Classical.byContradiction
          intro hno
          -- If k beats all v ≠ k in T', then k beats every maximal transitive set not containing k
          obtain ⟨S, hSmax, hStop⟩ := hy0Y
          have hSk : S k = false := by
            cases h : S k
            · rfl
            · exfalso
              have h1 := hStop.2 k h (Ne.symm hyk)
              exact hno ⟨y0, h1⟩
          -- S ∪ {k} is transitive in T', contradicting maximality of S.
          let S' : Fin n → Bool := fun u => decide (u = k) || S u
          have hk_beats : ∀ u, u ≠ k → T'.beats k u = true := by
            intro u hne
            cases beats_or_beats T' hne with
            | inl h => exact absurd ⟨u, h⟩ hno
            | inr h => exact h
          have htr' : IsTransitiveSubset T' S' := by
            intro a b c ha hb hc hab hbc
            simp only [S', Bool.or_eq_true, decide_eq_true_eq] at ha hb hc
            rcases ha with rfl | hSa
            · rcases hc with rfl | hSc
              · rcases hb with rfl | hSb
                · rw [T'.irrefl] at hab; cases hab
                · have hne_bk : b ≠ c := fun h => by subst h; rw [hSk] at hSb; cases hSb
                  have hf := beats_asym T' (hk_beats b hne_bk)
                  rw [hbc] at hf; cases hf
              · have hne_ck : c ≠ a := fun h => by subst h; rw [hSk] at hSc; cases hSc
                exact hk_beats c hne_ck
            · rcases hb with rfl | hSb
              · have hne_ak : a ≠ b := fun h => by subst h; rw [hSk] at hSa; cases hSa
                have hf := beats_asym T' (hk_beats a hne_ak)
                rw [hab] at hf; cases hf
              · rcases hc with rfl | hSc
                · have hne_bk : b ≠ c := fun h => by subst h; rw [hSk] at hSb; cases hSb
                  have hf := beats_asym T' (hk_beats b hne_bk)
                  rw [hbc] at hf; cases hf
                · exact hSmax.1 a b c hSa hSb hSc hab hbc
          have hS'k : S' k = true := by simp [S']
          have hSk_true := hSmax.2 S' htr' (fun x hx => by simp [S', hx]) k hS'k
          rw [hSk] at hSk_true; cases hSk_true
        obtain ⟨w, hwk'⟩ := hnotCW
        -- Extend transitive 2-element set {w, k} in T' to get y1 ∈ BA(T') with y1 ->_{T'} k
        let pair : Fin n → Bool := fun u => decide (u = w) || decide (u = k)
        have hpair_tr : IsTransitiveSubset T' pair := isTransitive_pair T' hwk'
        obtain ⟨y1, hy1Y, hy1_dom⟩ :=
          exists_banks_dominating_transitive T' pair hpair_tr ⟨w, by simp [pair]⟩
        have hy1_k' : T'.beats y1 k = true := by
          cases hy1_dom with
          | inl htop =>
            have hne_y1k : y1 ≠ k := by
              intro heq; subst heq
              have h1 := htop.2 w (by simp [pair]) (beats_ne T' hwk')
              have hf := beats_asym T' hwk'
              rw [h1] at hf; cases hf
            exact htop.2 k (by simp [pair]) (Ne.symm hne_y1k)
          | inr hall => exact hall k (by simp [pair])
        have hne_y1k := beats_ne T' hy1_k'
        have hpos_y1k : P.pos y1 < P.pos k := by
          cases hkelly.1 y1 k hy1Y hkX with
          | inl heq => exact absurd heq hne_y1k
          | inr hlt => exact hlt
        have hy1_k := pres_law2 T T' P hflip hpos_y1k hy1_k'
        let M0 : Fin n → Bool := fun u => decide (u = y1) || decide (u = k)
        refine ⟨{
          M := M0
          sub := fun u hu => by
            simp only [M0, Bool.or_eq_true, decide_eq_true_eq] at hu
            cases hu with | inl h => subst h; exact Or.inr hy1Y | inr h => subst h; exact Or.inl hkX
          transT := isTransitive_pair T hy1_k
          agree := fun u v hu hv => by
            simp only [M0, Bool.or_eq_true, decide_eq_true_eq] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · rw [T.irrefl, T'.irrefl]
            · rw [hy1_k, hy1_k']
            · rw [beats_asym T hy1_k, beats_asym T' hy1_k']
            · rw [T.irrefl, T'.irrefl]
          top := y1
          isTop := ⟨by simp [M0], fun u hu hne => by
            simp only [M0, Bool.or_eq_true, decide_eq_true_eq] at hu
            cases hu with | inl h => exact absurd h hne | inr h => subst h; exact hy1_k⟩
        }, fun k' hk'X hk'Y => by
          have heq := overlap_unique T T' P hkelly hkX hkY hk'X hk'Y
          subst heq
          exact ⟨by simp [M0], hne_y1k⟩⟩
      · -- y0 = k, so x0 ≠ k (since P.pos y0 < P.pos x0)
        have hxk : x0 ≠ k := by
          intro heq; subst heq
          have hy0_eq : y0 = x0 := Classical.not_not.mp hyk
          subst hy0_eq; exact Nat.lt_irrefl _ hlt_yx
        have hnotCW : ∃ w : Fin n, T.beats w k = true := by
          apply Classical.byContradiction
          intro hno
          obtain ⟨S, hSmax, hStop⟩ := hx0X
          have hSk : S k = false := by
            cases h : S k
            · rfl
            · exfalso; exact hno ⟨x0, hStop.2 k h (Ne.symm hxk)⟩
          let S' : Fin n → Bool := fun u => decide (u = k) || S u
          have hk_beats : ∀ u, u ≠ k → T.beats k u = true := by
            intro u hne
            cases beats_or_beats T hne with
            | inl h => exact absurd ⟨u, h⟩ hno
            | inr h => exact h
          have htr' : IsTransitiveSubset T S' := by
            intro a b c ha hb hc hab hbc
            simp only [S', Bool.or_eq_true, decide_eq_true_eq] at ha hb hc
            rcases ha with rfl | hSa
            · rcases hc with rfl | hSc
              · rcases hb with rfl | hSb
                · rw [T.irrefl] at hab; cases hab
                · have hne_bk : b ≠ c := fun h => by subst h; rw [hSk] at hSb; cases hSb
                  have hf := beats_asym T (hk_beats b hne_bk)
                  rw [hbc] at hf; cases hf
              · have hne_ck : c ≠ a := fun h => by subst h; rw [hSk] at hSc; cases hSc
                exact hk_beats c hne_ck
            · rcases hb with rfl | hSb
              · have hne_ak : a ≠ b := fun h => by subst h; rw [hSk] at hSa; cases hSa
                have hf := beats_asym T (hk_beats a hne_ak)
                rw [hab] at hf; cases hf
              · rcases hc with rfl | hSc
                · have hne_bk : b ≠ c := fun h => by subst h; rw [hSk] at hSb; cases hSb
                  have hf := beats_asym T (hk_beats b hne_bk)
                  rw [hbc] at hf; cases hf
                · exact hSmax.1 a b c hSa hSb hSc hab hbc
          have hSk_true := hSmax.2 S' htr' (fun x hx => by simp [S', hx]) k (by simp [S'])
          rw [hSk] at hSk_true; cases hSk_true
        obtain ⟨w, hwk⟩ := hnotCW
        let pair : Fin n → Bool := fun u => decide (u = w) || decide (u = k)
        have hpair_tr : IsTransitiveSubset T pair := isTransitive_pair T hwk
        obtain ⟨x1, hx1X, hx1_dom⟩ :=
          exists_banks_dominating_transitive T pair hpair_tr ⟨w, by simp [pair]⟩
        have hx1_k : T.beats x1 k = true := by
          cases hx1_dom with
          | inl htop =>
            have hne_x1k : x1 ≠ k := by
              intro heq; subst heq
              have h1 := htop.2 w (by simp [pair]) (beats_ne T hwk)
              have hf := beats_asym T hwk
              rw [h1] at hf; cases hf
            exact htop.2 k (by simp [pair]) (Ne.symm hne_x1k)
          | inr hall => exact hall k (by simp [pair])
        have hne_x1k := beats_ne T hx1_k
        have hpos_kx1 : P.pos k < P.pos x1 := by
          cases hkelly.1 k x1 hkY hx1X with
          | inl heq => exact absurd heq (Ne.symm hne_x1k)
          | inr hlt => exact hlt
        have hx1_k' := pres_law1 T T' P hflip hpos_kx1 hx1_k
        let M0 : Fin n → Bool := fun u => decide (u = x1) || decide (u = k)
        refine ⟨{
          M := M0
          sub := fun u hu => by
            simp only [M0, Bool.or_eq_true, decide_eq_true_eq] at hu
            cases hu with | inl h => subst h; exact Or.inl hx1X | inr h => subst h; exact Or.inl hkX
          transT := isTransitive_pair T hx1_k
          agree := fun u v hu hv => by
            simp only [M0, Bool.or_eq_true, decide_eq_true_eq] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · rw [T.irrefl, T'.irrefl]
            · rw [hx1_k, hx1_k']
            · rw [beats_asym T hx1_k, beats_asym T' hx1_k']
            · rw [T.irrefl, T'.irrefl]
          top := x1
          isTop := ⟨by simp [M0], fun u hu hne => by
            simp only [M0, Bool.or_eq_true, decide_eq_true_eq] at hu
            cases hu with | inl h => exact absurd h hne | inr h => subst h; exact hx1_k⟩
        }, fun k' hk'X hk'Y => by
          have heq := overlap_unique T T' P hkelly hkX hkY hk'X hk'Y
          subst heq
          exact ⟨by simp [M0], hne_x1k⟩⟩
    · -- Disjoint case: X ∩ Y = ∅
      obtain ⟨y0, _, hy0Y, _, _⟩ := hkelly.2
      let M0 : Fin n → Bool := fun u => decide (u = y0)
      refine ⟨{
        M := M0
        sub := fun u hu => by simp [M0] at hu; subst hu; exact Or.inr hy0Y
        transT := fun a b c ha hb hc hab _ => by
          simp [M0] at ha hb; subst ha; subst hb; rw [T.irrefl] at hab; cases hab
        agree := fun u v hu hv => by
          simp [M0] at hu hv; subst hu; subst hv; rw [T.irrefl, T'.irrefl]
        top := y0
        isTop := ⟨by simp [M0], fun u hu hne => by simp [M0] at hu; exact absurd hu hne⟩
      }, fun k hkX hkY => absurd ⟨k, hkX, hkY⟩ hov⟩
  obtain ⟨gc0, hinv0⟩ := hinit
  let bound := 2 * (n * 2 ^ n) + 1
  obtain ⟨gc, _, hge⟩ := iterate_good_chain T T' P hflip hkelly gc0 hinv0 bound
  have hle := phi_le_bound T T' P gc.M
  omega

/-! ### Part 5: Direct Preference-Profile Corollary -/

private theorem filter_set_eq_of_eq {α : Type} (p : α → Bool) :
    ∀ (R : List α) (i : Nat) (hi : i < R.length) (x : α),
      p (R[i]'hi) = false →
      ((R.set i x).filter p).length ≥ (R.filter p).length
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, 0, _, x, hpa => by
    simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hpa ⊢
    rw [hpa]
    cases p x <;> simp
  | a :: rest, i + 1, hi, x, hpa => by
    simp only [List.set_cons_succ, List.filter_cons]
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hpa' : p (rest[i]'hi') = false := hpa
    have ih := filter_set_eq_of_eq p rest i hi' x hpa'
    cases p a <;> simp <;> omega

private theorem filter_set_le_of_true {α : Type} (p : α → Bool) :
    ∀ (R : List α) (i : Nat) (hi : i < R.length) (x : α),
      p (R[i]'hi) = true →
      ((R.set i x).filter p).length ≤ (R.filter p).length
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: rest, 0, _, x, hpa => by
    simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at hpa ⊢
    rw [hpa]
    cases p x <;> simp
  | a :: rest, i + 1, hi, x, hpa => by
    simp only [List.set_cons_succ, List.filter_cons]
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hpa' : p (rest[i]'hi') = true := hpa
    have ih := filter_set_le_of_true p rest i hi' x hpa'
    cases p a <;> simp <;> omega

/-- Theorem 2 (Direct preference-profile form): Changing one voter's ballot in any odd-size
    profile of strict linear orders cannot yield a Kelly-dominating Banks set. -/
theorem banks_kelly_strategyproof_profiles :
    ∀ (n : Nat) (R : List (LinearOrder n)) (i : Nat) (hi : i < R.length)
      (P' : LinearOrder n) (T T' : Tournament n),
      R.length % 2 = 1 →
      MajorityTournamentOf R T →
      MajorityTournamentOf (R.set i P') T' →
      ¬ KellyDominates (R[i]'hi) (InBanks T') (InBanks T) := by
  intro n R i hi P' T T' _ hmaj hmaj'
  apply banks_kelly_strategyproof_tournament n T T' (R[i]'hi)
  intro a b hab hba'
  have h1 : voteCount R b a < voteCount R a b := by
    have hm := hmaj a b
    rw [hab] at hm
    exact of_decide_eq_true hm.symm
  have h2 : voteCount (R.set i P') a b < voteCount (R.set i P') b a := by
    have hm := hmaj' b a
    rw [hba'] at hm
    exact of_decide_eq_true hm.symm
  have hne : a ≠ b := beats_ne T hab
  -- Suppose ¬ (P.pos a < P.pos b); then P.pos b < P.pos a.
  apply Classical.byContradiction
  intro hnotlt
  have hpos_ne : (R[i]'hi).pos a ≠ (R[i]'hi).pos b :=
    fun heq => hne ((R[i]'hi).inj a b heq)
  have hblta : (R[i]'hi).pos b < (R[i]'hi).pos a := by
    have : (R[i]'hi).pos a ≠ (R[i]'hi).pos b := hpos_ne
    show ((R[i]'hi).pos b).val < ((R[i]'hi).pos a).val
    have hne_v : ((R[i]'hi).pos a).val ≠ ((R[i]'hi).pos b).val :=
      fun hv => this (Fin.ext hv)
    have hnot_v : ¬ ((R[i]'hi).pos a).val < ((R[i]'hi).pos b).val := hnotlt
    omega
  have hge_ab : voteCount (R.set i P') a b ≥ voteCount R a b :=
    filter_set_eq_of_eq (fun Q : LinearOrder n => decide (Q.pos a < Q.pos b)) R i hi P'
      (decide_eq_false hnotlt)
  have hle_ba : voteCount (R.set i P') b a ≤ voteCount R b a :=
    filter_set_le_of_true (fun Q : LinearOrder n => decide (Q.pos b < Q.pos a)) R i hi P'
      (decide_eq_true hblta)
  omega

end BanksKelly
