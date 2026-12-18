# Native bindings return `Option`

The `Extern` bindings to the ML-KEM, ML-DSA and Falcon C backends now return `none` when an input
has the wrong length or the backend reports failure. Before, signing returned an empty array on
failure, and the other bindings checked no input length, ignored the backend's return code and
returned their output buffers as they stood.

These bindings now return `Option` of their old result type:

- in `MLKEM.Concrete.FFI`: `mlkemKeypairDerand`, `mlkemEncDerand` and `mlkemDec`, and the same
  three with the prefixes `mlkem512` and `mlkem1024`;
- in `MLDSA.Concrete.FFI`: `mldsa44KeypairInternal` and `mldsa44SignInternal`, and the same two with
  the prefixes `mldsa65` and `mldsa87`;
- in `Falcon.Concrete.FFI`: `falcon512SignSeeded` and `falcon1024SignSeeded`.

For example,

```lean
opaque mlkemDec : @& ByteArray → @& ByteArray → ByteArray
```

becomes

```lean
opaque mlkemDec : @& ByteArray → @& ByteArray → Option ByteArray
```

Match on the result, or turn `none` into an error where a failure means a bug:

```lean
-- before
let ss := MLKEM.Concrete.FFI.mlkemDec ct dk
-- after
let some ss := MLKEM.Concrete.FFI.mlkemDec ct dk
  | throw <| IO.userError "mlkemDec: the native backend rejected the input"
```

A caller that tested for an empty signature as the failure case tests for `none` instead. The
verification bindings and `falcon512KeygenSeeded` / `falcon1024KeygenSeeded` are unchanged.
