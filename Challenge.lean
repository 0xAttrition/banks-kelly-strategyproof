module

@[expose] public section

/-!
# The Banks set is Kelly-strategyproof: statement

Uses Lean core only. Whether the Banks set is Kelly-strategyproof was left open by Brandt, Brill
and Harrenstein (Handbook of Computational Social Choice, 2016, Table 3.2) and again by Brandt and
Grundbacher (Social Choice and Welfare, 2026).

1. `banks_kelly_strategyproof_tournament`: reversing arcs that agree with a voter's preferences
   never gives a Banks set the voter prefers.
2. `banks_kelly_strategyproof_profiles`: with an odd number of voters, changing one ballot never
   gives a Banks set that voter prefers.
-/

namespace BanksKelly

/-- A strict tournament on `n` vertices (`Fin n`): irreflexive, complete, asymmetric.
    `beats u v = true` means `u` beats (dominates) `v`. -/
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

/-- Strict Kelly dominance `Y ≻^K_P X`: every element of `Y` is weakly preferred to every
    element of `X` under `P`, and at least one pair is strictly preferred. -/
def KellyDominates {n : Nat} (P : LinearOrder n) (Y X : Fin n → Prop) : Prop :=
  (∀ y x : Fin n, Y y → X x → y = x ∨ P.pos y < P.pos x) ∧
  (∃ y x : Fin n, Y y ∧ X x ∧ P.pos y < P.pos x)

/-- Number of voters in profile `R` who strictly prefer `a` over `b`. -/
def voteCount {n : Nat} (R : List (LinearOrder n)) (a b : Fin n) : Nat :=
  (R.filter fun P => decide (P.pos a < P.pos b)).length

/-- Majority relation of a profile `R`: `a` beats `b` iff strictly more voters prefer `a` to `b`
    than `b` to `a`. For odd-length profiles, this defines a strict tournament. -/
def MajorityTournamentOf {n : Nat} (R : List (LinearOrder n)) (T : Tournament n) : Prop :=
  ∀ a b : Fin n, T.beats a b = decide (voteCount R b a < voteCount R a b)

/-- Theorem 1 (Tournament form): For every `n`, every pair of strict tournaments `T, T'` on `Fin n`,
    and every strict linear order `P`, if every arc flipped from `T` to `T'` agrees with `P`
    (`T.beats a b = true ∧ T'.beats b a = true → P.pos a < P.pos b`), then `BA(T')` does not
    strictly Kelly-dominate `BA(T)` under `P`. -/
theorem banks_kelly_strategyproof_tournament :
    ∀ (n : Nat) (T T' : Tournament n) (P : LinearOrder n),
      (∀ a b : Fin n, T.beats a b = true → T'.beats b a = true → P.pos a < P.pos b) →
      ¬ KellyDominates P (InBanks T') (InBanks T) := by
  sorry

/-- Theorem 2 (Direct preference-profile form): For every `n`, every odd-size profile `R` of strict
    linear orders, every voter `i < R.length` with true preference `P = R[i]`, and every misreport
    `P'`, if `T` and `T'` are the majority tournaments of `R` and `R.set i P'`, then `BA(T')` does
    not strictly Kelly-dominate `BA(T)` under `P`. -/
theorem banks_kelly_strategyproof_profiles :
    ∀ (n : Nat) (R : List (LinearOrder n)) (i : Nat) (hi : i < R.length)
      (P' : LinearOrder n) (T T' : Tournament n),
      R.length % 2 = 1 →
      MajorityTournamentOf R T →
      MajorityTournamentOf (R.set i P') T' →
      ¬ KellyDominates (R[i]'hi) (InBanks T') (InBanks T) := by
  sorry

end BanksKelly
