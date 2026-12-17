import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Helix: abstract rooted reciprocal stacking recognizer

This file checks the finite abstract recognizer extracted from the rooted 358
and transport 267 bodies. It does not construct the concrete width-three
readers required by the public OpenGoat existential.
-/

namespace PEqualNP.InterfaceAudit.Experiments.HelixAbstract

abbrev I := Fin 3
abbrev V := I → ℤ
abbrev M := Matrix I I ℤ

def seed : V := ![-4, -4, -4]
def observer : V := ![-4, -4, -3]

def zeroAction : M :=
  !![0, 0, 0;
     0, 0, 0;
     0, 0, 0]

def matchingAction : M :=
  !![-4, -4, -4;
      6,  8,  2;
     -2, -4, -6]

def blankTrue : M :=
  !![0,  0,  0;
    -1, -5, -3;
     4,  8, -6]

def colourZeroTrue : M :=
  !![-9, -9,  9;
      2, -2, -6;
     -2,  2,  0]

def colourOneTrue : M :=
  !![-12,  12,  24;
       6, -18, -30;
      12,  12, -12]

def colourTwoTrue : M :=
  !![  9,   9,  27;
     -19, -23, -57;
       4,   8,  -6]

/-- Symbols use the public task's order:
`0 = blank false`, `1 = blank true`, then false/true for colours 0,1,2. -/
def action (target : I) (symbol : Nat) : M :=
  if symbol = 1 then blankTrue
  else if symbol = 3 then colourZeroTrue
  else if symbol = 5 then colourOneTrue
  else if symbol = 7 then colourTwoTrue
  else if 2 ≤ symbol ∧ symbol < 8 ∧ symbol % 2 = 0 ∧ (symbol - 2) / 2 = target.val
    then matchingAction
  else zeroAction

def run (target : I) (word : List Nat) : V :=
  word.foldl (fun state symbol => (action target symbol).mulVec state) seed

def read (target : I) (word : List Nat) : ℤ :=
  ∑ i, observer i * run target word i

def alphabet : List Nat := List.range 8

def wordsOfLength : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap fun word => alphabet.map fun symbol => word ++ [symbol]

def wordsThroughThree : List (List Nat) :=
  (List.range 4).flatMap wordsOfLength

def valid (word : List Nat) : Bool :=
  word.length ≤ 3 && (word.filter fun symbol => symbol < 2).length ≤ 1

def validWords : List (List Nat) :=
  wordsThroughThree.filter valid

def clean (target : I) (word : List Nat) : Bool :=
  word.all fun symbol =>
    symbol % 2 = 1 || (2 ≤ symbol && symbol < 8 && (symbol - 2) / 2 = target.val)

def verifies : Bool :=
  (List.finRange 3).all fun target =>
    validWords.all fun word => decide (read target word ≠ 0) == clean target word

def cleanCount (target : I) : Nat :=
  (validWords.filter fun word => clean target word).length

def wrongCount (target : I) : Nat :=
  (validWords.filter fun word => !clean target word).length

theorem valid_word_count : validWords.length = 501 := by
  native_decide

theorem clean_counts :
    cleanCount 0 = 142 ∧ cleanCount 1 = 142 ∧ cleanCount 2 = 142 := by
  native_decide

theorem wrong_counts :
    wrongCount 0 = 359 ∧ wrongCount 1 = 359 ∧ wrongCount 2 = 359 := by
  native_decide

theorem helix_verifies : verifies = true := by
  native_decide

end PEqualNP.InterfaceAudit.Experiments.HelixAbstract
