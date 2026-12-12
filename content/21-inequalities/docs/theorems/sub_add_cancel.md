Subtracting and adding back the same number changes nothing.

## Usage
```
sub_add_cancel a b : a - b + b = a
rw [sub_add_cancel] at h    -- after an add-and-subtract trick
```
