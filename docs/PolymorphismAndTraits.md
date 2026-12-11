# Basic polymorphism

Verus maps every type to a Core sort. In order to support a polymorphic encoding that supports
traits (which can theoretically encode arbitrary computation on types) and Verus broadcast
axioms (which quantify over types), our lowering also includes a _universal sort_, `Poly`,
which every "native" sort can be coerced to and from (`box` and `unbox`).

# Example: a struct

Consider a Rust struct:

```rust
struct Foo<A> {
    i: i64,
    a: A,
}
```

In Strata Core, in a crate `example`, this becomes (emitted; see *Names* in
`VerusFrontend.md` for how names are written):

```
datatype example.t$Foo (A : Type) {
  ctor!example.t$Foo!Foo(Foo.i : int, Foo.a : verus!Poly)
};
```

Thus spec functions can be written generically over `A`:

```
spec fn get_a<A>(foo: Foo<A>) -> A {
    foo.a
}
```

becomes (emitted):

```
function example.get_a (tp!A : verus!VerusType, foo?x : example.t$Foo verus!Poly) : verus!Poly;
axiom [def!example.get_a]: forall tp!A : verus!VerusType :: forall foo?x : (example.t$Foo verus!Poly) ::
  { example.get_a(tp!A, foo?x) }
  has_type!dt!example.t$Foo(tp!A, foo?x) ==> example.get_a(tp!A, foo?x) == example.t$Foo..Foo.a!(foo?x);
```

To call one of these functions, we have to _box_ the field argument (and unbox the return value). So this:

```rust
let foo = Foo::<bool> { i: 0, a: true };
assert(get_a(foo) == true);
```

becomes (emitted):

```rust
foo?s := ctor!example.t$Foo!Foo(0, box!bool(true));
assert [assert] unbox!bool(example.get_a(ty!Bool, foo?s)) == true;
```

# Type invariants

Every Verus type `t` is mapped to a some Core sort `s`, but (depending on `t`)
the valid domain for variables of type `t` may be a subset of valid `s` values.
Thus for each type we also describe a "type invariant" as predicate over `s`:
 * A `nat` becomes Core's `int` and is required to be `>= 0`
 * a `u8` also becomes an `int` and is required to be in the range `[0, 256)`
 * an array `[T; N]` is a `Sequence`, so it needs an invariant that the length is `N`

We also need a way to talk about the type invariant generically, so we have
 a function `has_type : VerusType -> Poly -> Bool` where `has_type(t, x)` means:
 * `x` can unbox to a value in the sort of `t` AND
 * that value satisfies the type invariant for `t`.

Example axioms (emitted, trimmed):

```
// axioms for Poly sorts
axiom [int_bridge!2]: forall p!0 : verus!Poly :: { verus!has_type(ty!U(16), p!0) }
  verus!has_type(ty!U(16), p!0) ==> has_type!u!16(unbox!int(p!0));
axiom [int_bridge!1]: forall p!0 : verus!Poly :: { verus!has_type(ty!Char, p!0) }
  verus!has_type(ty!Char, p!0) ==> has_type!char(unbox!int(p!0));
axiom [has_type_bridge!dt!example.t$Foo]: forall tp!A : verus!VerusType :: forall p!0 : verus!Poly ::
  { verus!has_type(ty!Dt!example.t$Foo(tp!A), p!0) }
  verus!has_type(ty!Dt!example.t$Foo(tp!A), p!0) ==>
    has_type!dt!example.t$Foo(tp!A, unbox!dt!example.t$Foo(tp!A, p!0));

// the predicates at concrete sorts
function has_type!u!16 (x!0 : int) : bool {
  int.le(0, x!0) && int.le(x!0, 65535)
}
function has_type!char (x!0 : int) : bool {
  int.le(0, x!0) && int.le(x!0, 1114111) && !(int.le(55296, x!0) && int.le(x!0, 57343))
}

// datatype type-invariant requires type-invariants of all fields
// For `struct Foo<A> { i: i64, a: A }` we get:
axiom [def!has_type!dt!example.t$Foo]: forall tp!A : verus!VerusType ::
  forall x!0 : (example.t$Foo verus!Poly) :: { has_type!dt!example.t$Foo(tp!A, x!0) }
  has_type!dt!example.t$Foo(tp!A, x!0) <==>
    has_type!i!64(example.t$Foo..Foo.i!(x!0)) && verus!has_type(tp!A, example.t$Foo..Foo.a!(x!0));
```

See [the official Verus docs](https://verus-lang.github.io/verus/guide/reference-types.html)
for more information on sorts and type invariants that can be used in the "official semantics".

### Example

Type invariants are provided as free preconditions (emitted):

```rust
fn test(u: u8) {
    assert(0 <= u && u < 256);
}
```

```
procedure example.test (u?x : int)
spec {
  free requires [has_type!example.test!u?x]: has_type!u!8(u?x);
} {
  var tmp$1 : bool;
  tmp$1 := int.le(0, u?x) && int.lt(u?x, 256);
  assert [assert]: tmp$1;
  assume [assume]: tmp$1;
};
```

If we pass through a function, we learn the type invariant of the return value
from the free post-condition. This works for generic functions, too, which use the generic
`has_type` to ensure the type invariant (emitted):

```rust
fn id<A>(a: A) -> A { a }

fn test_generic(u: u8) {
    let u2 = id(u);
    assert(0 <= u2 && u2 < 256);
}
```

```
procedure example.id (tp!A : VerusType, a?x : Poly, out _?preturn?x : Poly)
spec {
  free requires [has_type!example.id!a?x]: verus!has_type(tp!A, a?x);
  free requires [bound!example.id!0]: verus!sized_bound(tp!A);
  free ensures [ret_has_type!example.id]: verus!has_type(tp!A, _?preturn?x); // <- this postcondition
} {
  _?preturn?x := a?x;
};

procedure example.test_generic (u?x : int)
spec {
  free requires [has_type!example.test_generic!u?x]: has_type!u!8(u?x);
} {
  var tmp$1 : int;
  var tmp$2 : bool;
  var u2?s : int;
  var dest : Poly;
  call example.id(ty!U(8), box!int(u?x), out dest);
  // from the postcondition we get `verus!has_type(ty!U(8), dest)`
  tmp$1 := unbox!int(dest);
  u2?s := tmp$1;
  tmp$2 := int.le(0, u2?s) && int.lt(u2?s, 256);
  assert [assert]: tmp$2;
  assume [assume]: tmp$2;
};
```

# Traits

In Rust, a trait declares several functions which must be filled in by every trait `impl`.
In Verus, a trait can also carry _spec information_, which is used to write complex specifications
about traits. There are two ways for a trait to declare a spec function which must be filled in
by the client.

The straightforward way is to declare a spec function:

```
trait Tr {
    spec fn some_spec_fn(self) -> bool;
}

impl Tr for u8 {
    open spec fn some_spec_fn(self) -> bool { self == 0 }
}
```

The less straightforward way is to declare an executable function, which has an explicit _ensures extension function_. The idea here is the trait declares the signature for the executable function, but every trait impl can extend the postcondition (thus strengthening the claim made about that particular method `impl`). Of course, no `impl` is allowed to _weaken_ the spec, which is why you can only add `ensures` clauses, not `requires` clauses.

```
trait Tr {
    fn some_exec_fn(self) -> (u: u8)
        ensures u < 100; // postcondition applies to all impls
}

impl Tr for u8 {
    fn some_exec_fn(self) -> (u: u8)
        ensures u < 10, // this postcondition applies to just this impl
    {
        if self < 10 { self } else { 0 }
    }
}
```

This extension forms an extra piece of spec data that we need to keep track of.

## Encoding a trait

Given a trait:

```rust
trait Tr {
    spec fn spec_fn(self) -> bool;
    fn exec_fn(self) -> u8;
}
```

We create a "witness" type that provides all the spec information that an `impl` needs to provide.
Conceptually, the witness is a datatype with some spec information on it:

```
datatype Tr_spec {
    Tr_spec (
        spec_fn: Poly -> bool,
        exec_fn_ens: Poly -> u8 -> bool,
                  // ^^^^    ^^
                  // `Poly` is the input type (self: Self)
                  // `u8` is the output type
                  // In general the `ens` function 
                  // has type `InputTypes -> OutputType -> bool`
    )
}
```

But for technical reasons, we can't write this as a datatype; the Core solver rejects a function type here. Thus, for now, we actually emit an opaque type and axiom the field getters as top-level functions.

The blocks from here on are emitted for a crate `example` (`--emit-core`,
trimmed), with one abbreviation: a witness parameter is named after its
bound written out -- `wit!example?c?ct$Tr?u00003ctp?cT?u00003e` for
`T: Tr`, the escape of `example::t%Tr<tp:T>` -- and is written `W_T` here
(`W_Self` for the trait's own `Self: Tr`).

```
type spec!example.t$Tr;                                      // the witness sort
function bound!example.t$Tr (ty!0 : verus!VerusType) : bool;  // "ty!0 implements Tr"

function member!example.t$Tr!spec_fn (ty!0 : verus!VerusType, W_Self : spec!example.t$Tr,
  self?x : verus!Poly) : bool;
function ensures!example.t$Tr!exec_fn (ty!0 : verus!VerusType, W_Self : spec!example.t$Tr,
  self?x : verus!Poly, u?x : int) : bool;
```

We also include a boolean `bound!example.t$Tr`, which says that the bound is satisfied.
It is used to guard axioms.

## Encoding trait signatures

The idea is that the witness `W_Self : spec!example.t$Tr` should contain all the information needed to
compute the signature for the `exec_fn` call.

Let's flesh out the example more:

```rust
pub trait Tr {
    spec fn spec_fn(&self) -> bool;

    fn exec_fn(&self) -> (u: u8)
        ensures u < 100;
}

impl Tr for u8 {
    open spec fn spec_fn(&self) -> bool { *self == 0 }

    fn exec_fn(&self) -> (u: u8)
        ensures u < 10,
    {
        if *self < 10 { *self } else { 0 }
    }
}
```

The `impl` declaration fills in the witness. First we declare a witness as an element
of our `spec!example.t$Tr` sort and then axiomatize the two pieces of spec content, the
`member!example.t$Tr!spec_fn` and the `ensures!example.t$Tr!exec_fn`.

```
function witness!example.impl?a$0 () : spec!example.t$Tr;
axiom [impl_bound!example.impl?a$0]: true ==> bound!example.t$Tr(ty!U(8));

// spec_fn at u8 is `*self == 0`
axiom [member_def!example.impl?a$0!spec_fn]: forall self?x : int ::
  { member!example.t$Tr!spec_fn(ty!U(8), witness!example.impl?a$0, box!int(self?x)) }
  has_type!u!8(self?x) ==>
    member!example.t$Tr!spec_fn(ty!U(8), witness!example.impl?a$0, box!int(self?x)) == (self?x == 0);

// exec_fn's extension at u8 is `u < 10`
axiom [member_def!example.impl?a$0!exec_fn]: forall self?x : int :: forall u?x : int ::
  { ensures!example.t$Tr!exec_fn(ty!U(8), witness!example.impl?a$0, box!int(self?x), u?x) }
  has_type!u!8(self?x) ==> has_type!u!8(u?x) ==>
    (ensures!example.t$Tr!exec_fn(ty!U(8), witness!example.impl?a$0, box!int(self?x), u?x)
      <==> true && int.lt(u?x, 10));
```

## The trait method's procedure

Trait methods are _checked_ at each impl site (i.e., checking the body meets
the postconditions), but we also create a procedure which can be called generically,
when the impl isn't known statically.

The generic function is unchecked;
all the postconditions of this generic function are free.
We know that the postcondition is satisfied because every impl of the method is checked.
Preconditions, as always, are checked by the caller.

(The example below has three 'free requires' clauses; the `has_type` and the
bounds are always free.)

```
procedure example.t$Tr.exec_fn (tp!Self$ : verus!VerusType, W_Self : spec!example.t$Tr,
  self?x : verus!Poly, out u?x : int)
spec {
  free requires [has_type!example.t$Tr.exec_fn!self?x]: verus!has_type(tp!Self$, self?x);
  free requires [bound!example.t$Tr.exec_fn!0]: verus!meta_sized_bound(tp!Self$);
  free requires [bound!example.t$Tr.exec_fn!1]: bound!example.t$Tr(tp!Self$);
  free ensures [ret_has_type!example.t$Tr.exec_fn]: has_type!u!8(u?x);
  // the trait's ensures
  free ensures [ensures!example.t$Tr.exec_fn!0]: int.lt(u?x, 100);
  // whatever the impl added
  free ensures [ensures_impl!example.t$Tr.exec_fn]:
    ensures!example.t$Tr!exec_fn(tp!Self$, W_Self, self?x, u?x);
} { };
```

The two `ensures` are the trait's half and the impl's half. Which impl's
half you get depends on the witness passed in.

The checked impl method looks like this (the type invariants are free as always,
but the user-supplied ensures clauses are not):

```
procedure example.impl?a$0.exec_fn (self?x : int, out u?x : int)
spec {
  free requires [has_type!example.impl?a$0.exec_fn!self?x]: has_type!u!8(self?x);
  free ensures [ret_has_type!example.impl?a$0.exec_fn]: has_type!u!8(u?x);
  ensures [ensures!example.impl?a$0.exec_fn!0]: int.lt(u?x, 100);  // the trait's ensures
  ensures [ensures!example.impl?a$0.exec_fn!1]: int.lt(u?x, 10);   // its own extension
} { … };
```

## Calling a trait method

There are two kinds of call site.

**Through a type parameter.** The caller has a witness *parameter* for
its `T: Tr` bound and passes it along to the trait procedure:

```rust
fn generic_caller<T: Tr>(t: &T) -> (u: u8)
    ensures u < 100,
{
    t.exec_fn()
}
```

```
procedure example.generic_caller (tp!T : verus!VerusType, W_T : spec!example.t$Tr,
  t?x : verus!Poly, out u?x : int)
spec {
  free requires [has_type!example.generic_caller!t?x]: verus!has_type(tp!T, t?x);
  free requires [bound!example.generic_caller!0]: verus!sized_bound(tp!T);
  free requires [bound!example.generic_caller!1]: bound!example.t$Tr(tp!T);
  free ensures [ret_has_type!example.generic_caller]: has_type!u!8(u?x);
  ensures [ensures!example.generic_caller!0]: int.lt(u?x, 100);
} {
  var tmp$1 : int;
  call example.t$Tr.exec_fn(tp!T, W_T, t?x, out tmp$1);
  u?x := tmp$1;
};
```

The postcondition follows from the trait's half alone; the impl's half is
`ensures!example.t$Tr!exec_fn(tp!T, W_T, t?x, u?x)`, which says nothing
about an unknown witness.

**At a concrete type.** Verus has already resolved the call to the impl's
method, so it's an ordinary call, and the impl's `ensures` come with it:

```rust
fn concrete_caller(x: u8) -> (u: u8)
    ensures u < 10,
{
    x.exec_fn()
}
```

```
procedure example.concrete_caller (x?x : int, out u?x : int)
spec { …; ensures [ensures!example.concrete_caller!0]: int.lt(u?x, 10); } {
  var tmp$1 : int;
  call example.impl?a$0.exec_fn(x?x, out tmp$1);
  u?x := tmp$1;
};
```

The interesting case is the mix: a generic function instantiated at a
concrete type. Calling `generic_caller::<u8>` passes `ty!U(8)` and
`witness!example.impl?a$0`, so inside the callee's contract the extension
becomes `ensures!example.t$Tr!exec_fn(ty!U(8), witness!example.impl?a$0, …)`,
which `member_def!example.impl?a$0!exec_fn` unfolds to `u < 10`. Finding
the right witness term at each call site is `witnessIn`'s job.

## `call_ensures`

Verus lets spec code talk about what a function *promises* without calling
it: `call_ensures(f, args, out)`. Every function item `f` gets its own
singleton type (`FnDef`), Verus derives an `FnOnce` impl for it, and
`call_requires`/`call_ensures` are members of `FnOnce`:

```
function verus!call_ensures (tp!F : verus!VerusType, tp!Args : verus!VerusType,
  impl!0 : spec!core.t$ops.t$function.t$FnOnce, f!0 : verus!Poly, args!0 : verus!Poly,
  out!0 : verus!Poly) : bool;
```

For a trait method, the derived impl is generic in `Self` and needs
`Self: Tr` -- so its witness takes the `Tr` witness as an argument:

```
function witness!example.t$Tr.exec_fn.t$impl_fndef?a$FnOnce (ty!0 : verus!VerusType,
  W_Self : spec!example.t$Tr) : spec!core.t$ops.t$function.t$FnOnce;
```

and one axiom, quantified over `Self` and `W_Self`, says what `call_ensures` is
there: the trait's half and the impl's half, exactly the two free
postconditions of the trait procedure. The argument tuple is taken apart
with its selector:

```
axiom [call_ensures_def!example.t$Tr.exec_fn.t$impl_fndef?a$FnOnce]:
  forall tp!Self$ : verus!VerusType :: forall W_Self : spec!example.t$Tr ::
  forall args!0 : (tuple$1 verus!Poly) :: forall out!0 : int ::
    { verus!call_ensures(ty!FnDef!example.t$Tr.exec_fn(tp!Self$), ty!Dt!tuple$1(ty!Ref(tp!Self$)),
        witness!example.t$Tr.exec_fn.t$impl_fndef?a$FnOnce(tp!Self$, W_Self),
        box!fndef!example.t$Tr.exec_fn(tp!Self$, fnval!example.t$Tr.exec_fn),
        box!dt!tuple$1(ty!Ref(tp!Self$), args!0), box!int(out!0)) }
    verus!call_ensures(…same…)
      <==> true && int.lt(out!0, 100)
        && ensures!example.t$Tr!exec_fn(tp!Self$, W_Self, tuple$1..tuple$1.0!(args!0), out!0);
```

So, at `u8`:

```rust
proof fn via_call_ensures(x: u8, u: u8)
    requires call_ensures(<u8 as Tr>::exec_fn, (&x,), u),
    ensures u < 10,
{
}
```

```
procedure example.via_call_ensures (x?x : int, u?x : int)
spec {
  …
  requires [requires!example.via_call_ensures!0]:
    verus!call_ensures(ty!FnDef!example.t$Tr.exec_fn(ty!U(8)), ty!Dt!tuple$1(ty!Ref(ty!U(8))),
      witness!example.t$Tr.exec_fn.t$impl_fndef?a$FnOnce(ty!U(8), witness!example.impl?a$0),
      box!fndef!example.t$Tr.exec_fn(ty!U(8), fnval!example.t$Tr.exec_fn),
      box!dt!tuple$1(ty!Ref(ty!U(8)), ctor!tuple$1!tuple$1(box!int(x?x))), box!int(u?x));
  ensures [ensures!example.via_call_ensures!0]: int.lt(u?x, 10);
} { };
```

The precondition unfolds, by the axiom above, to `u < 100 &&
ensures!example.t$Tr!exec_fn(ty!U(8), witness!example.impl?a$0, box!int(x?x), u?x)`,
and the second conjunct, by `member_def!example.impl?a$0!exec_fn`, to `u < 10`.

`call_requires` works the same way, minus the second half: an impl can't
add `requires`, so what a function demands is settled by the trait.

# Associated types

An associated type is a function on types, one per trait member type:

```rust
pub trait Container {
    type Item;
    spec fn first(&self) -> Self::Item;
    fn get(&self) -> (r: Self::Item)
        ensures r == self.first();
}

pub struct Cell { pub v: u16 }

impl Container for Cell {
    type Item = u16;
    open spec fn first(&self) -> u16 { self.v }
    fn get(&self) -> (r: u16) { self.v }
}
```

```
function assoc!example.t$Container!Item (ty!0 : verus!VerusType) : verus!VerusType;

// each impl says what it is at its own types
axiom [assoc_def!example.impl?a$1!Item]: true ==>
  assoc!example.t$Container!Item(ty!Dt!example.t$Cell) == ty!U(16);

// and `type Item;` carries an implicit `Item: Sized`, which every impl
// has to satisfy
axiom [implied!example.t$Container!1]: forall tp!Self$ : verus!VerusType ::
  { bound!example.t$Container(tp!Self$) }
  bound!example.t$Container(tp!Self$) ==>
    verus!sized_bound(assoc!example.t$Container!Item(tp!Self$));
```

A value whose type is a projection (`Self::Item`, `C::Item`) is erased to
`verus!Poly`, exactly like a type parameter, and its `has_type` is at the
projection:

```
function member!example.t$Container!first (ty!0 : verus!VerusType,
  W_Self : spec!example.t$Container, self?x : verus!Poly) : verus!Poly;

procedure example.t$Container.get (tp!Self$ : verus!VerusType,
  W_Self : spec!example.t$Container, self?x : verus!Poly, out r?x : verus!Poly)
spec {
  free requires [has_type!example.t$Container.get!self?x]: verus!has_type(tp!Self$, self?x);
  …
  free ensures [ret_has_type!example.t$Container.get]:
    verus!has_type(assoc!example.t$Container!Item(tp!Self$), r?x);
  free ensures [ensures!example.t$Container.get!0]:
    r?x == member!example.t$Container!first(tp!Self$, W_Self, self?x);
  free ensures [ensures_impl!example.t$Container.get]:
    ensures!example.t$Container!get(tp!Self$, W_Self, self?x, r?x);
} { };
```

At the impl, `Item` *is* `u16`, so the impl's method returns a native
`int`. Its inherited `ensures` still speaks of the projection, though --
Verus doesn't normalize `<Cell as Container>::Item` there -- so the result
is boxed to compare it with the (erased) projection:

```
procedure example.impl?a$1.get (self?x : example.t$Cell, out return$?x : int)
spec {
  free requires [has_type!example.impl?a$1.get!self?x]: has_type!dt!example.t$Cell(self?x);
  free ensures [ret_has_type!example.impl?a$1.get]: has_type!u!16(return$?x);
  ensures [ensures!example.impl?a$1.get!0]: box!int(return$?x) ==
    member!example.t$Container!first(ty!Dt!example.t$Cell, witness!example.impl?a$1,
      box!dt!example.t$Cell(self?x));
} {
  return$?x := example.t$Cell..Cell.v!(self?x);
};

axiom [member_def!example.impl?a$1!first]: forall self?x : example.t$Cell ::
  { member!example.t$Container!first(ty!Dt!example.t$Cell, witness!example.impl?a$1,
      box!dt!example.t$Cell(self?x)) }
  has_type!dt!example.t$Cell(self?x) ==>
    member!example.t$Container!first(ty!Dt!example.t$Cell, witness!example.impl?a$1,
      box!dt!example.t$Cell(self?x)) == box!int(example.t$Cell..Cell.v!(self?x));
```

A generic caller works entirely at the projection, and a concrete caller
of *that* unboxes the result at `u16`, using the associated-type axiom to
know `assoc!example.t$Container!Item(ty!Dt!example.t$Cell)` is `ty!U(16)`:

```rust
fn get_generic<C: Container>(c: &C) -> (r: C::Item)
    ensures r == c.first(),
{
    c.get()
}

fn get_cell(c: &Cell) -> (r: u16)
    ensures r == c.v,
{
    get_generic(c)
}
```

```
procedure example.get_generic (tp!C : verus!VerusType, W_C : spec!example.t$Container,
  c?x : verus!Poly, out r?x : verus!Poly)
spec {
  …
  free ensures [ret_has_type!example.get_generic]:
    verus!has_type(assoc!example.t$Container!Item(tp!C), r?x);
  ensures [ensures!example.get_generic!0]:
    r?x == member!example.t$Container!first(tp!C, W_C, c?x);
} {
  var tmp$1 : verus!Poly;
  call example.t$Container.get(tp!C, W_C, c?x, out tmp$1);
  r?x := tmp$1;
};

procedure example.get_cell (c?x : example.t$Cell, out r?x : int)
spec {
  …
  free ensures [ret_has_type!example.get_cell]: has_type!u!16(r?x);
  ensures [ensures!example.get_cell!0]: r?x == example.t$Cell..Cell.v!(c?x);
} {
  var tmp$1 : int;
  var dest!2!0!0 : verus!Poly;
  call example.get_generic(ty!Dt!example.t$Cell, witness!example.impl?a$1,
    box!dt!example.t$Cell(c?x), out dest!2!0!0);
  tmp$1 := unbox!int(dest!2!0!0);
  r?x := tmp$1;
};
```

`get_cell`'s postcondition goes: `dest!2!0!0 ==
member!example.t$Container!first(ty!Dt!example.t$Cell, witness!example.impl?a$1,
box!dt!example.t$Cell(c?x))` from `get_generic`'s postcondition, which is
`box!int(example.t$Cell..Cell.v!(c?x))` by `member_def!example.impl?a$1!first`,
and `unbox!int` of that is `example.t$Cell..Cell.v!(c?x)`. (`dest!2!0!0`
is the call's temporary, named by the call's position in the body.)

A bound can also *pin* an associated type -- `T: Container<Item = u16>` --
in which case it becomes an equation,
`assoc!example.t$Container!Item(tp!T) == ty!U(16)`, assumed like any other
bound. And a bound on the associated type itself (`type Item: Foo;`) gets
its own witness coercion out of the `Container` witness, the same way a
supertrait does (`superClosure` in `SstToCore.lean`).

# Witness selection

To call a function that takes a witness, we need to construct the witness from
the caller's environment, which amounts to resolving a trait constraint.

Selection relies on coherence. Verus ran rustc, so every bound at every
call site has a solution, and at most one impl applies at any concrete
type. Selection therefore never compares
solutions or backtracks across goals. It takes the first candidate that
applies, and checks only what rustc's coherence can rest on: header
matching, the impl's trait bounds, and its `Sized` bounds. Const-generic
and undecided type-equality bounds are not decided, since coherence
never rests on them. The lookups that decide whether an axiom is emitted
(coherence edges, inherited defaults, `call_ensures` instances) have no
solution guaranteed, so there an undecided type-equality bound counts as
failing and the axiom is left out.
`witnessOf` (`SstToCore.lean`) follows rustc's candidate preference,
simplified by the fact that every type is known and the program already
type-checked.

The background is in [`TraitSolving.md`](TraitSolving.md): how rustc
relates types and normalizes projections, where its solver backtracks, and
*Simplifications available to witness selection*, which derives the
procedure below from it (*The procedure*).

A goal `Tr<args>`, with `args` normalized, is witnessed by:

1. a bound in scope that mentions a type parameter and is exactly the goal
   -- the caller's witness parameter, or a supertrait or associated-type
   bound coercion of one (`superClosure`);
2. otherwise the first impl that applies (no parameters, then a structured
   pattern, then a bare-parameter blanket), its own bounds witnessed in
   turn: `witness!example.impl?a$0(tys…, ws…)`. Its `Sized` bounds are checked
   too, since coherence may rest on them: `impl<T> Tr for W<T>` (with its
   implicit `T: Sized`) does not apply at `W<[u8]>`;
3. otherwise a bound in scope that mentions no type parameter.

A projection `<X as Tr>::N` is normalized by a type-equality bound in
scope; it stays as written when a bound in scope proves `X: Tr` (rustc
does not normalize through an impl a where-clause shadows); otherwise it
takes the associated type of the impl step 2 selects for `X: Tr`.

When no witness is found:

* at a call, the calling declaration is not translated, and is reported
  as a tool error (exit code 3; the `witness_lookup_fails` fixture);
* for an impl's member axiom, a coherence edge, an inherited-default
  axiom or a `call_ensures` instance axiom, that axiom is not emitted, and
  a note names the impl and the bound that did not resolve (the
  `unresolved_witness_note` fixture);
* for the `requires` an impl method inherits, its precondition is `false`
  (labelled `inherited_requires_unknown!<method>`).
