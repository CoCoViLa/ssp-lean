import SSP

/-!
# Formulas decided by the plan search

Kripke's formula is the example of [Grigorenko2010, §4.5, p. 42] and
[MatskinTyugu2001, §3.3, p. 9]. It needs the same subtask nested in itself.

## References

* [Grigorenko2010]: `papers/pdf/grigorenko-2010-thesis.pdf`
* [MatskinTyugu2001]: `papers/pdf/matskin-tyugu-2001-strategies.pdf`
-/

namespace SSPTest.Logic

open SSP Formula

def a : Formula String := .var "a"
def b : Formula String := .var "b"
def neg (A : Formula String) : Formula String := .imp A .bot

def peirce : Formula String := .imp (.imp (.imp a b) a) a

#guard decide (Entails [] (.imp (.imp peirce b) b))
#guard !decide (Entails [] peirce)

#guard decide (Entails [] (neg (neg (.or a (neg a)))))
#guard !decide (Entails [] (.or a (neg a)))

#guard decide (Entails [.or a b] (.or b a))
#guard !decide (Entails [.or a b] a)
#guard decide (Entails [.or a b, neg a] b)
#guard !decide (Entails [neg (neg a)] a)

/-! The encoding of Kripke's formula in the thesis, with the goal `b`. -/

def kripke : Spec String := [
  { subs := [⟨["y"], ["a"]⟩], ins := [], outs := ["b"], method := "f" },
  { subs := [⟨["a"], ["b"]⟩], ins := [], outs := ["x"], method := "g" },
  { ins := ["x", "y"], outs := ["a"], method := "h" }]

#guard (solve kripke [] ["b"]).map (accepts kripke [] ["b"]) = some true

end SSPTest.Logic
