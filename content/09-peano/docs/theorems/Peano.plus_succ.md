The second defining equation of `plus`: it moves a successor out of the second argument.

## Usage
```
plus_succ m n : plus m (n + 1) = plus m n + 1
rw [plus_succ]
```
