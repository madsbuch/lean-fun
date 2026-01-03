def Board := Fin 9 → Fin 9 → Option (Fin 9)

def is_valid_row (b : Board) (row : Fin 9) : Bool :=
  -- Check no duplicates in row
  sorry

def is_valid (b : Board) : Bool :=
  -- Check all rows, cols, boxes
  sorry

def solve (b : Board) : Option Board :=
  -- Backtracking algorithm
  sorry

-- Main function
def main : IO Unit := do
  -- Read board from stdin, solve, print
  sorry
