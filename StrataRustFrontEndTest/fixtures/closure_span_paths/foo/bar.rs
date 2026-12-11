use vstd::prelude::*;

verus! {

pub open spec fn f() -> spec_fn(int) -> int {
    |x: int| x + 2
}

}
