Raises both sides of a congruence to a power.

## Usage

```
h.pow k : a ^ k ≡ b ^ k [ZMOD n]     -- h : a ≡ b [ZMOD n]
```

## Example

```
-- h : 7 ^ 4 ≡ 1 [ZMOD 10]
h.pow 25 : (7 ^ 4) ^ 25 ≡ 1 ^ 25 [ZMOD 10]
```
