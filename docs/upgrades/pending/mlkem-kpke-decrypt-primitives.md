# K-PKE decryption without primitives

`MLKEM.KPKE.decrypt` no longer takes a `Primitives` argument; FIPS 203 Algorithm 15 uses no
hash, PRF or XOF. Its type changes from

```lean
KPKE.decrypt (ring : NTTRingOps) (encoding : Encoding params)
  (_prims : Primitives params encoding) (dk : SecretKey params encoding)
  (c : Ciphertext params encoding) : Message
```

to

```lean
KPKE.decrypt (ring : NTTRingOps) (encoding : Encoding params)
  (dk : SecretKey params encoding) (c : Ciphertext params encoding) : Message
```

Drop the primitives from each call:

```lean
-- before
KPKE.decrypt ring encoding prims dk c
-- after
KPKE.decrypt ring encoding dk c
```

The body and the value are unchanged.
