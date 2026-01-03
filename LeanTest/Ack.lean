

-- Denne funktion kraever well-founded recursion
--
def ackermann : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ackermann m 1
  | m+1, n+1 => ackermann m (ackermann (m+1) n)

  -- Recursion proof, i og med at det ikke foelger naturligt at type strukturen
  termination_by m n => (m, n)  -- specify the measure

#eval ackermann 2 3


-- Collatz conjecture (3n+1 problem)
  -- This FAILS! We don't know if 3n+1 eventually decreases
  -- (It's an open mathematical problem!)
 partial def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then
    1 + collatz (n / 2)
  else
    1 + collatz (3 * n + 1)
  -- termination_by n
  -- -- decreasing_by syntaxen tillader mig manuelt at bevise at funktionen terminere
  -- decreasing_by sorry


#eval! collatz 4

def collatzSeq : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then (n + 1) / 2 else 3 * (n + 1) + 1

-- Dette giver ikke mening. Pointen med Collat er netop at vi ikke ved om den
-- er bounded i laengden.
def collatzN (n: Nat) : Nat :=
  List.range (n + 1) |>.map (fun d => collatzSeq (d)) |>.sum

#eval collatzN 4
