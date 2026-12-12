A surjection from a countable type has a countable codomain.

## Usage

```
Function.Surjective.countable [Countable α] (hf : Function.Surjective f) : Countable β
```

## Example

```
apply Function.Surjective.countable (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
```

names the surjection and leaves you to prove it is surjective.
