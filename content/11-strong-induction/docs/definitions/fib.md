The `n`-th Fibonacci number, defined by a recursion that looks back two steps.

## Usage
```
fib 0 = 0
fib 1 = 1
fib (n + 2) = fib n + fib (n + 1)
```
Rewrite with `fib_zero`, `fib_one` and `fib_add_two`.
