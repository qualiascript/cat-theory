# I.10. Algebras and Coalgebras

Informally speaking, an algebra is a set and some operations over that set that follow some laws. This concept makes
for a good candidate for categorification.

We may start by considering a category `C :: Cat` and some functors representing possible operations. For
instance, a binary operation could be given by `F :: [C * C, C]`. However, this would only work if all objects we
want to operate on are `c :: C`. Instead, we could consider each `c :: C` as a data type, and then an operation would
simply be a morphism `f :: C ^ I`, `f : c * c -> c`. In fact, a binary operation is always a morphism `c * c -> c` for
all `c :: C`, so we could build an endofunctor `F :: [C, C]`, `F x = x * x`.

Then, we could consider an algebraic operation to be a morphism `a : F x -> x`. It would seem, then, that in order
to encode an algebra, we require a family of such morphisms. However, that is not the case: a unary and a binary
operation can be encoded as a single morphism using the functor `F x = x + x * x`. Then, due to the behavior of
coproducts, a morphism `a : F x -> x` is equivalent to two morphisms, `f : x -> x` and `g : x * x -> x`. An algebra
can also include specific given values, which can be added to the functor as `F x = 1 + x + x * x`.

This construction is called an algebra over an endofunctor, or an F-algebra. More specifically, the algebra is given
by the object `c :: C`, called a carrier, and the morphism `a : F c -> c`.

## Homomorphisms between Algebras

Let us then consider the category of F-algebras. All the information about the F-algebra is encoded in the morphism
`a : F c -> c`, so `a :: C ^ I`. However, this is too broad, as not all morphisms in `C` are algebras. We are operating
in a subcategory of `C ^ I`, which we can label `Alg`. We can use the fact that `Alg` is a subcategory of `C ^ I` by
observing that `C ^ I` is a functor category, and as such morphisms in `Alg` ought to be natural transformations. A
natural transformation between algebras is also known as a homomorphism.

A natural transformation from `F` to `G` involves mapping all objects and morphisms from `F f` to `G f`. However, in
this case, we have only one morphism in each functor's image. As such, for a natural transformation from `a : F c -> c`
to `b : F d -> d`, the components of the natural transformation are `f : c -> d` for the destination of the morphisms
and `F f : F c -> F d` for the origins. Practically speaking, a morphism in the category of F-algebras is completely
given by a morphism between the carriers of the F-algebra satisfying `a . f = (F f) . b`.

## Initial algebra

The initial object over `Alg`, if it exists, is referred to as an initial algebra. Let's assume that `a : F c -> c`
is an initial algebra over `F`. Then, `b = F a : F F c -> F c` is also an algebra, so there is exactly one algebra homomorphism
`f : c -> F c`. By tracking naturality, we get that `a . f = (F f) . (F a) : F c -> Fc`.

However, `a : F c -> c` is also a valid algebra homomorphism from `b` to `a`. Then, `f . a : c -> c` constitutes a
homomorphism from `a` to `a`. However, as `a` is initial, its unique homomorphism is `id c`. Hence, `f . a = id c`. By
applying `F` on both sides, we get `(F f) . (F a) = id(F c)`, so `a . f = id(F c)`, meaning `f : c -> F c` is an
isomorphism. Thus, `c ~= F c`, which we denote as `c` being a fixed point over `F`. This is known as Lambek's theorem.

In other words, if an initial algebra over `F` exists, it is `a : F c -> c` where `a` is an isomorphism. For
instance, given `C, X :: Set`, `F C = 1 + X * C`, the initial algebra with carrier `C` is `a : 1 + X * C -> C`, so we
have that `C ~= 1 + X * C ~= 1 + X * (1 + X * C) ~= 1 + X * (1 + X * (1 + X * C))` etc. Consider what it would mean for
`l :: c`: at each coproduct, it must decide whether to pick `1` and terminate, or pick an `x :: X` to fill and
continue the recursion. This is the same as selecting a number of elements of `X`, so it can be denoted `List X`.

## Coalgebras

F-coalgebras are the dual concept to F-Algebras. Given a `F :: [C, C]`, an F-coalgebra comprises an object `c :: C`
and a morphism `c -> F c`. A terminal coalgebra, if it exists, is the terminal object in the category of coalgebras.
Similarly to F-Algebras, if it exists, the terminal coalgebra's value is given by `c ~= F c`. Types given by initial
algebras are known as inductive types, and types given by terminal coalgebras are known as coinductive types.

Coalgebras can be thought of as an encoding of potentially infinite sequential operations. For instance, for functor
`F C = X + C * C`, the initial algebra `a : F C -> C` in `Set` consists of finite binary trees. In order to construct a `c :: C`, one can pick a leaf in `X` or construct
two smaller trees first, so there are only finitely many steps to be followed. However, in the terminal coalgebra, there is no such requirement,
so one can have `C ~= X + C * C ~= X + (X + C * C) * (X + C * C)` etc. An element is a possibly infinite binary tree with each leaf
labeled some value `x :: X`. Thus, coalgebras can encode infinite data structures.

## Catamorphisms, Anamorphisms and Hylomorphisms 

Given some F-algebra `a : F c -> c`, there is a unique homomorphism from the initial algebra `i : F d -> d` to it,
which is given by a morphism `f : d -> c`. This morphism is denoted as a catamorphism. As an initial algebra is a
fixed point, it denotes some sort of recursive data structure, and the catamorphism maps each inhabitant of `d` to an
inhabitant of `c`. In other words, a catamorphism is a folding operation. 

Dually, an anamorphism is the unique morphism from some F-coalgebra to the terminal coalgebra. It is an unfolding
operation, as it maps into a recursive data structure. After mapping a coalgebra to a terminal coalgebra using an
anamorphism, the result can often be seen from a different perspective as an element of the initial algebra, for which there is
a suitable catamorphism. The composition of an anamorphism and a catamorphism is called a hylomorphism, and is
equivalent to first unfolding then folding. It can be used to implement recursive functions.