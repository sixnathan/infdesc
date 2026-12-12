Closes the goal with a proof of exactly that goal.

## Usage
```
exact hp       -- hp : P closes the goal P
exact h hp     -- h : P → Q and hp : P close the goal Q
```

## Notes
- Any proof term works, and it only has to match the goal up to unfolding definitions.
