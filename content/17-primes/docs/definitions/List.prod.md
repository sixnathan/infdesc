The product of the entries of a list of numbers.

## Usage
```
List.prod_nil  : [].prod = 1
List.prod_cons : (a :: l).prod = a * l.prod
```

## Example
`[2, 3, 7].prod = 42`.

## Notes
- A list is empty, `[]`, or `a :: l`: first entry `a`, then the list `l`.
