/*
 * Lean 4 FFI wrapper around mldsa-native (pq-code-package/mldsa-native).
 *
 * Exposes ML-DSA-65 internal APIs:
 *   - keypair_internal  (FIPS 204 Algorithm 6)
 *   - signature_internal (FIPS 204 Algorithm 7)
 *   - verify_internal    (FIPS 204 Algorithm 8)
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#include <lean/lean.h>
#include <string.h>

#ifndef MLD_CONFIG_PARAMETER_SET
#define MLD_CONFIG_PARAMETER_SET 65
#endif

#include "mldsa_native.h"

/* ML-DSA-65 sizes */
#define MLDSA65_PK_BYTES MLDSA_PUBLICKEYBYTES(65)
#define MLDSA65_SK_BYTES MLDSA_SECRETKEYBYTES(65)
#define MLDSA65_SIG_BYTES MLDSA_BYTES(65)
#define MLDSA_SEED_BYTES 32
#define MLDSA_RND_BYTES 32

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
 * lean_mldsa_keypair_internal(seed : ByteArray) : Option (ByteArray × ByteArray)
 *
 * Input: 32-byte seed ξ.
 * Output: the serialized (pk, sk) pair, or `none` when the seed has another
 * length or the backend reports failure.
 */
LEAN_EXPORT lean_obj_res lean_mldsa_keypair_internal(b_lean_obj_arg seed) {
  if (lean_sarray_size(seed) != MLDSA_SEED_BYTES) {
    return lean_mk_none();
  }
  const uint8_t *seed_ptr = lean_sarray_cptr(seed);
  uint8_t pk[MLDSA65_PK_BYTES];
  uint8_t sk[MLDSA65_SK_BYTES];
  if (PQCP_MLDSA_NATIVE_MLDSA65_keypair_internal(pk, sk, seed_ptr) != 0) {
    return lean_mk_none();
  }
  return lean_mk_some(lean_mk_pair(lean_mk_byte_array_copy(pk, sizeof pk),
                                   lean_mk_byte_array_copy(sk, sizeof sk)));
}

/*
 * lean_mldsa_sign_internal(sk : ByteArray, msg : ByteArray, rnd : ByteArray)
 *   : Option ByteArray
 *
 * Deterministic internal signing (FIPS 204 Algorithm 7).
 * Empty prefix, externalmu = 0.
 * Returns the signature bytes, or `none` when an input has the wrong length or
 * the backend reports failure.
 */
LEAN_EXPORT lean_obj_res lean_mldsa_sign_internal(b_lean_obj_arg sk,
                                                   b_lean_obj_arg msg,
                                                   b_lean_obj_arg rnd) {
  if (lean_sarray_size(sk) != MLDSA65_SK_BYTES ||
      lean_sarray_size(rnd) != MLDSA_RND_BYTES) {
    return lean_mk_none();
  }
  const uint8_t *sk_ptr = lean_sarray_cptr(sk);
  const uint8_t *msg_ptr = lean_sarray_cptr(msg);
  size_t msg_len = lean_sarray_size(msg);
  const uint8_t *rnd_ptr = lean_sarray_cptr(rnd);

  uint8_t sig[MLDSA65_SIG_BYTES];

  int rc = PQCP_MLDSA_NATIVE_MLDSA65_signature_internal(
      sig, msg_ptr, msg_len, NULL, 0, rnd_ptr, sk_ptr, 0);
  if (rc != 0) {
    return lean_mk_none();
  }
  return lean_mk_some(lean_mk_byte_array_copy(sig, sizeof sig));
}

/*
 * lean_mldsa_verify_internal(pk : ByteArray, msg : ByteArray,
 *                            sig : ByteArray) : UInt8
 *
 * Internal verification (FIPS 204 Algorithm 8).
 * Empty prefix, externalmu = 0.
 * Returns 1 on success, 0 on failure.
 */
LEAN_EXPORT uint8_t lean_mldsa_verify_internal(b_lean_obj_arg pk,
                                                b_lean_obj_arg msg,
                                                b_lean_obj_arg sig) {
  if (lean_sarray_size(pk) != MLDSA65_PK_BYTES ||
      lean_sarray_size(sig) != MLDSA65_SIG_BYTES) {
    return 0;
  }
  const uint8_t *pk_ptr = lean_sarray_cptr(pk);
  const uint8_t *msg_ptr = lean_sarray_cptr(msg);
  size_t msg_len = lean_sarray_size(msg);
  const uint8_t *sig_ptr = lean_sarray_cptr(sig);

  int rc = PQCP_MLDSA_NATIVE_MLDSA65_verify_internal(
      sig_ptr, msg_ptr, msg_len, NULL, 0, pk_ptr, 0);
  return (rc == 0) ? 1 : 0;
}
