-- Fun Lean Exercises
-- Fill in the 'sorry' placeholders with actual proofs!

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

namespace Exercises

-- ============================================
-- PART 1: Basic Functions and Recursion
-- ============================================

-- Exercise 1: Define the fibonacci function
def fib (n : ℕ) : ℕ :=
  match n with
    | 0 => 0
    | 1 => 1
    -- This is interesting
    | n + 2 => (fib (n + 1)) + (fib (n))


    -- Interesting, this formulization makes it much more difficult to prove termination?
    -- It is because subtraction not always is smaller in the type! 0 - 1 is 0 for nat
    -- in lean.
    -- ved at pattern matche paa (s (s (n))) ved vi at baade (s n) og n er mindre
    -- | n  => (fib (n - 1)) + (fib (n - 2))
      -- termination_by n
      -- decreasing_by sorry


-- Test it: #eval fib 10 should give 55
#eval fib 10

-- Exercise 2: Define a function that sums all numbers from 0 to n
def sumUpTo (n : ℕ) : ℕ :=
  -- Not sure if this also includes n?
  (List.range (n + 1)).sum

#eval sumUpTo 1

-- Exercise 3: Define a function that computes n factorial
def factorial (n : ℕ) : ℕ :=
  -- This is an awkward way of filtering out 0 and making sure we include n
  -- We will see if we need to change formulization
  (List.range n).map (fun d => d + 1) |>.prod

#eval factorial 3

-- ============================================
-- PART 2: List Functions
-- ============================================

-- Exercise 4: Define a function that returns the length of a list
def myLength {α : Type} (xs : List α) : ℕ :=
  match xs with
  | [] => 0
  | _x :: xs' => 1 + (myLength xs')

-- Exercise 5: Define a function that reverses a list
def myReverse {α : Type} (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: xs' => (myReverse (xs')) ++ [x]

-- Exercise 6: Define a function that takes every second element
-- Example: [1,2,3,4,5,6] → [2,4,6]
def everySecond {α : Type} (xs : List α) : List α :=
  match xs with
  | [] => []
  -- for uneven lists we scrap the excess element
  | [_x] => []
  | _x1 :: x2 :: xs' => x2 :: (everySecond xs')


-- ============================================
-- PART 3: Simple Proofs
-- ============================================

-- Exercise 7: Prove that 0 + n = n
theorem zero_add (n : ℕ) : 0 + n = n := by
  simp

-- Exercise 8: Prove that addition is commutative
theorem add_comm (m n : ℕ) : m + n = n + m := by
  induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add]
      rw [← ih]
      rw [← Nat.add_succ]

-- Exercise 9: Prove that reversing a list twice gives the original
theorem reverse_reverse {α : Type} (xs : List α) :
  xs.reverse.reverse = xs := by
  simp

-- Exercise 10: Prove that the length of a reversed list is the same
theorem length_reverse {α : Type} (xs : List α) :
  xs.reverse.length = xs.length := by
  simp


-- ============================================
-- PART 4: The Famous Collatz Conjecture
-- ============================================

-- The Collatz function - we can't prove it terminates!
partial def collatz (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n % 2 = 0 then collatz (n / 2)
  else collatz (3 * n + 1)

-- Exercise 11: Define a function that returns the Collatz sequence
-- Example: collatzSequence 10 = [10, 5, 16, 8, 4, 2, 1]
def collatzSequence (n : ℕ) : List ℕ :=
    collatzSequenceWithAcc n []
    |>.reverse
  where
    collatzSequenceWithAcc: Nat -> List Nat -> List Nat
      -- Base: Return accumulator
      | 0, acc => acc
      | n + 1, [] => collatzSequenceWithAcc n [(n + 1)]
      | n + 1, x :: xs => collatzSequenceWithAcc n (
        if x % 2 = 0
        then ((x / 2) :: x :: xs)
        else ((3 * x + 1) :: x :: xs))


-- Doesn't terminate as in the example
#eval collatzSequence 10

-- Exercise 12: Define a function that counts Collatz steps
-- Example: collatzSteps 10 = 6
partial def collatzSteps (n : ℕ) : ℕ :=
  collatzSequenceWithAcc n 0
  where
    collatzSequenceWithAcc (n steps: ℕ): ℕ :=
      if n ≤ 1 then steps
      else if n % 2 = 0 then collatzSequenceWithAcc (n / 2) (steps + 1)
      else collatzSequenceWithAcc (3 * n + 1) (steps + 1)

#eval collatzSteps 10

-- ============================================
-- PART 5: Challenge Exercises
-- ============================================

-- Exercise 13: Define a function that checks if a list is a palindrome
def isPalindrome {α : Type} [BEq α] (xs : List α) : Bool :=
    doIsPallindrome xs xs.reverse
  where
    doIsPallindrome: List α -> List α -> Bool
    | [], [] => true
    | x :: xs, y :: ys => if x == y
        then doIsPallindrome xs ys
        else false

    -- Eg lists are not equally long, etc
    | _, _ => false

#eval isPalindrome [1, 2, 3, 4, 5]
#eval isPalindrome [1, 2, 3, 2, 1]

-- Exercise 14: Define merge sort (you can use partial if needed)
partial def mergeSort: List ℕ -> List ℕ
| [] => []
| [x] => [x]
| xs => let (left, right) := xs.splitAt (xs.length / 2);
        merge (mergeSort left) (mergeSort right)
  where
    -- Invariant at listerne er sorteret
    merge: List ℕ -> List ℕ -> List ℕ
    | x :: xs, y :: ys => if x <= y
                        then x :: merge xs (y :: ys)
                        else y :: merge (x :: xs) ys
    | [], ys => ys
    | xs, [] => xs


#eval mergeSort [4, 6, 7, 8, 2, 5, 1]


-- Exercise 15: Prove that appending empty list does nothing
theorem append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  simp

-- Exercise 16: Define a function that zips two lists together
-- Example: zip [1,2,3] [4,5,6] = [(1,4), (2,5), (3,6)]
def myZip {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  match xs, ys with
  | x :: xss, y :: ys => (x, y) :: myZip xss ys
  | _, _ => []


-- Exercise 17: Define a function that finds the maximum in a list
-- (Hint: you may want to use Option ℕ to handle empty lists)
def listMax (xs : List ℕ) : Option ℕ :=
  findBest xs none
  where
    findBest: List ℕ -> Option ℕ -> Option ℕ
    | [], acc => acc
    | x :: xs, some acc => if x > acc then findBest xs x else findBest xs acc
    | x :: xs, none => findBest xs x

#eval listMax [2, 5, 66, 2, 3, 77]

-- ============================================
-- BONUS: Pattern Matching Practice
-- ============================================



-- Exercise 18: Define a simple binary tree type and a function to count nodes
inductive BinTree (α : Type) where
  | leaf : BinTree α
  | node : α → BinTree α → BinTree α → BinTree α


-- Test instances of BinTree

-- Empty tree (just a leaf)
def emptyTree : BinTree ℕ := .leaf

-- Single node tree: just root with two leaf children
--       1
--      / \
--     ⬚   ⬚
def singletonTree : BinTree ℕ := .node 1 .leaf .leaf

-- Small tree with 3 nodes:
--       1
--      / \
--     2   3
--    /\   /\
--   ⬚ ⬚ ⬚  ⬚
def smallTree : BinTree ℕ :=
  .node 1
    (.node 2 .leaf .leaf)
    (.node 3 .leaf .leaf)

-- Balanced tree with 7 nodes (depth 3):
--           1
--         /   \
--        2     3
--       / \   / \
--      4   5 6   7
def balancedTree : BinTree ℕ :=
  .node 1
    (.node 2
      (.node 4 .leaf .leaf)
      (.node 5 .leaf .leaf))
    (.node 3
      (.node 6 .leaf .leaf)
      (.node 7 .leaf .leaf))

-- Unbalanced tree (left-heavy):
--       1
--      /
--     2
--    /
--   3
--  /
-- 4
def unbalancedTree : BinTree ℕ :=
  .node 1
    (.node 2
      (.node 3
        (.node 4 .leaf .leaf)
        .leaf)
      .leaf)
    .leaf

-- A tree with string values
def stringTree : BinTree String :=
  .node "root"
    (.node "left" .leaf .leaf)
    (.node "right" .leaf .leaf)


def countNodes {α : Type} (t : BinTree α) : ℕ :=
  match t with
  | .leaf => 0
  | .node _v a b => 1 + countNodes a + countNodes b

def treeDepth {α : Type} (t : BinTree α) : ℕ :=
  match t with
  | .leaf => 0
  | .node _v a b => 1 + max (treeDepth a) (treeDepth b)


#eval treeDepth unbalancedTree

end Exercises

-- Happy proving! Remember: when stuck, try:
-- - Pattern matching with 'match'
-- - Induction with 'induction' tactic
-- - Simplification with 'simp' or 'rfl'
-- - Case analysis with 'cases'
