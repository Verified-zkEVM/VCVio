/*
 * Lean 4 FFI wrapper around mlkem-native (pq-code-package/mlkem-native).
 *
 * Exposes end-to-end ML-KEM deterministic API (keypair_derand, enc_derand, dec).
 * SHA-3 / FIPS 202 primitives are in csrc/hashing/lean_hashing_ffi.c.
 *
 * This file only includes headers for declarations; the implementations
 * come from mlkem_native.c compiled as a separate translation unit.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#include <lean/lean.h>
#include <string.h>

/* ---------------------------------------------------------------------------
 * mlkem-native configuration (before any mlkem-native headers)
 * --------------------------------------------------------------------------- */

#ifndef MLK_CONFIG_NO_RANDOMIZED_API
#define MLK_CONFIG_NO_RANDOMIZED_API
#endif

#ifndef MLK_CONFIG_PARAMETER_SET
#define MLK_CONFIG_PARAMETER_SET 768
#endif

#include "mlkem_native.h"

static lean_obj_res lean_mk_byte_array_copy(const uint8_t *src, size_t n) {
  lean_object *arr = lean_alloc_sarray(1, n, n);
  memcpy(lean_sarray_cptr(arr), src, n);
  return arr;
}

static lean_obj_res lean_mk_pair(lean_obj_res a, lean_obj_res b) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}

/* `Option.none`. */
static lean_obj_res lean_mk_none(void) { return lean_box(0); }

/* `Option.some a`. */
static lean_obj_res lean_mk_some(lean_obj_res a) {
  lean_object *o = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(o, 0, a);
  return o;
}

/*
 * lean_mlkem_keypair_derand(coins : ByteArray) : Option (ByteArray × ByteArray)
 *
 * `coins` is `d ‖ z`, 64 bytes. Returns `(ek, dk)`, or `none` when `coins` has
 * another length or the backend reports failure.
 */
LEAN_EXPORT lean_obj_res lean_mlkem_keypair_derand(b_lean_obj_arg coins) {
  if (lean_sarray_size(coins) != 2 * CRYPTO_SYMBYTES) {
    return lean_mk_none();
  }
  uint8_t pk[CRYPTO_PUBLICKEYBYTES];
  uint8_t sk[CRYPTO_SECRETKEYBYTES];
  if (crypto_kem_keypair_derand(pk, sk, lean_sarray_cptr(coins)) != 0) {
    return lean_mk_none();
  }
  return lean_mk_some(lean_mk_pair(lean_mk_byte_array_copy(pk, sizeof pk),
                                   lean_mk_byte_array_copy(sk, sizeof sk)));
}

/*
 * lean_mlkem_enc_derand(ek : ByteArray, m : ByteArray) : Option (ByteArray × ByteArray)
 *
 * Returns `(ct, ss)`, or `none` when an input has the wrong length or the
 * backend rejects `ek` (the FIPS 203 encapsulation key check).
 */
LEAN_EXPORT lean_obj_res lean_mlkem_enc_derand(b_lean_obj_arg ek,
                                               b_lean_obj_arg m) {
  if (lean_sarray_size(ek) != CRYPTO_PUBLICKEYBYTES ||
      lean_sarray_size(m) != CRYPTO_SYMBYTES) {
    return lean_mk_none();
  }
  uint8_t ct[CRYPTO_CIPHERTEXTBYTES];
  uint8_t ss[CRYPTO_BYTES];
  if (crypto_kem_enc_derand(ct, ss, lean_sarray_cptr(ek), lean_sarray_cptr(m)) != 0) {
    return lean_mk_none();
  }
  return lean_mk_some(lean_mk_pair(lean_mk_byte_array_copy(ct, sizeof ct),
                                   lean_mk_byte_array_copy(ss, sizeof ss)));
}

/*
 * lean_mlkem_dec(dk : ByteArray, ct : ByteArray) : Option ByteArray
 *
 * Returns the shared secret, or `none` when an input has the wrong length or
 * the backend rejects `dk` (the FIPS 203 decapsulation key check). A ciphertext
 * of the right length is never rejected: implicit rejection returns a
 * pseudorandom secret instead.
 */
LEAN_EXPORT lean_obj_res lean_mlkem_dec(b_lean_obj_arg dk,
                                        b_lean_obj_arg ct) {
  if (lean_sarray_size(dk) != CRYPTO_SECRETKEYBYTES ||
      lean_sarray_size(ct) != CRYPTO_CIPHERTEXTBYTES) {
    return lean_mk_none();
  }
  uint8_t ss[CRYPTO_BYTES];
  if (crypto_kem_dec(ss, lean_sarray_cptr(ct), lean_sarray_cptr(dk)) != 0) {
    return lean_mk_none();
  }
  return lean_mk_some(lean_mk_byte_array_copy(ss, sizeof ss));
}
