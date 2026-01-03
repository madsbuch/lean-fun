import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

-- Bevis at addition er kommutativ (på den hårde måde)
theorem add_comm_manual (n m : Nat) : n + m = m + n := by
  induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add]
      rw [ih]
      rw [← Nat.add_succ]

-- Fibonacci tal
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

-- Bevis noget om fibonacci
-- Kan du bevise at alle fibonacci tal > 0 er positive?
theorem fib_pos (n : Nat) (h : n > 0) : fib n > 0 := by
  cases n with
      -- Dette er en contradiction, da to hypoteser modsiger, contrdicter, hinanden
    | zero => contradiction
    | succ n =>
      induction n with
      | zero =>
        unfold fib
        simp
      | succ n ih =>

        -- Have: Vi laver et lille hjaelpe lemma
        have h1: fib (n + 1) > 0 := by
          apply ih
          -- Omega applicere Presburger arithmetic og laver en maase automatisk stuff
          omega

        have h2 : fib n ≥ 0 := Nat.zero_le (fib n)

        unfold fib
        omega

-- Lidt sjovere: Collatz conjecture (3n+1 problemet)
def collatz : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then (n + 1) / 2 else 3 * (n + 1) + 1

-- Prøv at beregne nogle værdier
#eval fib 10        -- Burde give 55
#eval collatz 7     -- Burde give 22
#eval collatz 22    -- Burde give 11

-- En sjov opgave: definer funktionen "summer af delere"
def sum_divisors (n : Nat) : Nat :=
  List.range (n + 1)
  |>.filter (fun d => d > 0 && n % d = 0)
  |>.sum


#eval sum_divisors 12

-- Perfekt tal er et tal hvor sum af delere = 2 * tallet
def is_perfect (n : Nat) : Bool :=
  sum_divisors n = 2 * n

-- Test: 6 og 28 er perfekte tal
#eval is_perfect 6   -- Skal være true
#eval is_perfect 28  -- Skal være true
