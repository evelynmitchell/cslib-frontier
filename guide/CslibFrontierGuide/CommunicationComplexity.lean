/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import CslibFrontier.Computability.Communication.Functions
import CslibFrontier.Computability.Communication.Rectangle

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Communication Complexity" =>
%%%
tag := "communication-complexity"
%%%

Alice and Bob each have a large file, on two computers far away from each other. They want to know
if the files are equal. Can they find out without sending a whole file? _Communication complexity_
studies questions like this one. Alice has an input `x`, Bob has an input `y`, and they want to know
the value `f x y`. We count only the bits that they send. All other work is free.

Since we ignore everything else, we can often find out exactly how many bits are necessary. This
chapter shows how to write a protocol in Lean and prove that it is correct, and then proves that
some questions have no cheap protocol. The basics of Lean are enough to follow it.

```
import CslibFrontier.Computability.Communication.Functions
import CslibFrontier.Computability.Communication.Rectangle

open Cslib Cslib.Communication
```

```lean -show
open Cslib Cslib.Communication
```

# Protocols
%%%
tag := "communication-protocols"
%%%

Alice and Bob agree on a _protocol_ before they see their inputs. It says who sends the first bit,
and how that bit is computed from the sender's own input. What happens next can depend on the bits
sent so far, which both of them know. At the end, both know the answer.

So a protocol is a tree. The type `Protocol X Y Z` is for inputs `x : X` and `y : Y` and answers in
`Z`, and it has three constructors:

* `.output z` ends the protocol with the answer `z`.
* `.alice send p₀ p₁` lets Alice send the bit `send x`. The protocol goes on with `p₀` if the bit is
  `false`, and with `p₁` if it is `true`.
* `.bob send p₀ p₁` does the same for Bob, who sends `send y`.

As a first example, Alice and Bob have one bit each and want to know if both bits are `true`. Alice
sends her bit. If it is `false`, the answer is already clear. Otherwise Bob sends his bit, and this
is the answer:

```lean
def bothTrue : Protocol Bool Bool Bool :=
  .alice id
    (.output false)
    (.bob id (.output false) (.output true))
```

The function `Protocol.run` computes the answer of a protocol for given inputs. There are only four
pairs of inputs, so Lean can check all of them:

```lean
theorem bothTrue_run :
    bothTrue.run = fun x y => x && y := by
  funext x y
  cases x <;> cases y <;> rfl
```

`Protocol.depth` is the length of the longest path in the tree. The protocol never sends more bits
than that, whatever the inputs are:

```lean
example : bothTrue.depth = 2 := rfl
```

# The Cost of a Function
%%%
tag := "communication-cost"
%%%

The _communication complexity_ of a function is the smallest depth of a protocol that computes it.
In the library it is called {name}`Protocol.ecomplexityFun`. Its values are natural numbers or `⊤`,
which means that there is no protocol at all. To show that a function costs at most `k` bits, we
need one good protocol:

```lean
example {X Y Z : Type} (f : X → Y → Z) (k : ℕ) :
    Protocol.ecomplexityFun f ≤ k ↔
      ∃ p : Protocol X Y Z, p.run = f ∧ p.depth ≤ k :=
  Protocol.ecomplexityFun_le_iff
```

Our example shows that the AND of two bits costs at most two bits:

```lean
example :
    Protocol.ecomplexityFun (fun x y : Bool => x && y) ≤ 2 :=
  Protocol.ecomplexityFun_le_iff.mpr
    ⟨bothTrue, bothTrue_run, le_rfl⟩
```

Now let both inputs be strings of `n` bits, and let the answer be `true` or `false`. There is a
simple protocol that works for every such function. Alice sends her whole input. Then Bob knows both
inputs, computes the answer and sends it. {name}`Protocol.aliceSend` is a protocol in which Alice
sends several bits. After that, it goes on with a protocol that can use the string `m` that she
sent:

```lean
def sendAll {n : ℕ} (f : BitString n → BitString n → Bool) :
    Protocol (BitString n) (BitString n) Bool :=
  Protocol.aliceSend n id fun m =>
    .bob (f m) (.output false) (.output true)

theorem sendAll_run {n : ℕ}
    (f : BitString n → BitString n → Bool) :
    (sendAll f).run = f := by
  funext x y
  cases h : f x y <;> simp [sendAll, h]
```

This protocol sends `n + 1` bits. So no question with a yes-or-no answer about two strings of `n`
bits costs more than that:

```lean
example {n : ℕ} (f : BitString n → BitString n → Bool) :
    Protocol.ecomplexityFun f ≤ n + 1 :=
  Protocol.ecomplexityFun_le_succ f
```

Some functions are much cheaper. If the answer depends only on the first bit of each string, two
bits are enough, however long the strings are. But what about the question from the beginning of the
chapter?

# Why Equality Is Expensive
%%%
tag := "communication-equality"
%%%

The function {name}`equality` answers whether two inputs are equal. To prove that it is expensive,
we have to show that _every_ protocol for it sends many bits:

```lean
example {X Y Z : Type} (f : X → Y → Z) (k : ℕ) :
    k ≤ Protocol.ecomplexityFun f ↔
      ∀ p : Protocol X Y Z, p.run = f → k ≤ p.depth := by
  simpa using Protocol.le_ecomplexityFun_iff (f := f) (k := k)
```

The key is to look at the inputs that end at the same leaf of the tree. Suppose that this happens
for the inputs `x` and `y`, and also for `x'` and `y'`. Then Alice sends the same bits for `x` and
for `x'` on the way to this leaf, and Bob sends the same bits for `y` and for `y'`. So the inputs
`x` and `y'` end there too, and get the same answer.

In other words, each leaf belongs to a _rectangle_: a set `A` of inputs for Alice, combined with a
set `B` of inputs for Bob. A protocol that sends at most `d` bits has at most `2 ^ d` leaves, so it
divides all pairs of inputs into at most `2 ^ d` rectangles, and the answer is the same everywhere
in a rectangle:

```lean
example {X Y Z : Type} (p : Protocol X Y Z) :
    ∃ (n : ℕ) (A : Fin n → Set X) (B : Fin n → Set Y)
      (z : Fin n → Z),
      n ≤ 2 ^ p.depth ∧
      (∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, p.run x y = z i :=
  p.exists_rectangle_partition
```

For equality, consider the pairs `(x, x)`, for which the answer is `true`. Two different pairs
`(x, x)` and `(x', x')` cannot be in the same rectangle, because then `(x, x')` would be in it too,
and there the answer is `false`. So each of these pairs needs its own rectangle.

A set of pairs with this property is called a _fooling set_. All its pairs have the same answer `z`,
and for any two different pairs, exchanging Bob's inputs gives a different answer for at least one
of the two new pairs. We can prove that the pairs `(x, x)` form a fooling set for equality:

```lean
theorem equal_pairs_fool (n : ℕ) :
    IsFoolingSet
      (equality : BitString n → BitString n → Bool) true
      (Finset.univ.image fun x => (x, x)) := by
  constructor
  · intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq
    simp [equality]
  · intro q hq q' hq' h _
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hq'
    have hx : x = x' := by simpa [equality] using h
    rw [hx]
```

There are `2 ^ n` strings of `n` bits, so we need at least `2 ^ n` rectangles with the answer
`true`. If `n` is not zero, there are also different strings, so we need at least one more rectangle
with the answer `false`. That is too many for `n` bits. The library does this step for every fooling
set:

```lean
example {X Y Z : Type} {f : X → Y → Z} {z : Z}
    {S : Finset (X × Y)} (hS : IsFoolingSet f z S)
    (hz : ∃ x y, f x y ≠ z) {n : ℕ} (hn : 2 ^ n ≤ S.card) :
    n + 1 ≤ Protocol.ecomplexityFun f :=
  hS.succ_le_ecomplexity hz hn
```

Together with the simple protocol, this gives the exact cost of equality. Nothing is better than
sending the whole string:

```lean
example {n : ℕ} (hn : 0 < n) :
    Protocol.ecomplexityFun
      (equality : BitString n → BitString n → Bool) = n + 1 := by
  apply le_antisymm (Protocol.ecomplexityFun_le_succ _)
  apply (equal_pairs_fool n).succ_le_ecomplexity
  · refine ⟨fun _ => false, fun _ => true, ?_⟩
    simpa [equality] using
      fun h => Bool.false_ne_true (congrFun h ⟨0, hn⟩)
  · rw [Finset.card_image_of_injective _
      fun x y h => congrArg Prod.fst h]
    simp
```

The same method works for other functions. We can read a string of `n` bits as a set of positions,
the ones where the bit is `true`. The function {name}`disjointness` answers whether two such sets
have no position in common. Here the fooling set contains the pairs of a set and its complement, and
the cost is the same:

```lean
example {n : ℕ} (hn : 0 < n) :
    Protocol.ecomplexityFun
      (disjointness : BitString n → BitString n → Bool) =
        n + 1 :=
  ecomplexity_disjointness hn
```

So Alice and Bob cannot be sure that their files are equal without sending as many bits as a whole
file. But in this chapter, their answer always had to be right. If they may use random bits and
accept a small probability of a wrong answer, they can do much better for equality.
