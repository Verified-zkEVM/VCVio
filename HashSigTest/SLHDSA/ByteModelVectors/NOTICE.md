# Byte-model vector provenance and notice

The five fixtures contain 25 SLH-DSA test records from NIST ACVP-Server release v1.1.0.43.
Each file records the SHA-256 digests of its upstream inputs and the vector-set, test-group
and test-case IDs. The table gives the test-case IDs. Signing and verification use the
internal interface. [Pinned NIST source](https://github.com/usnistgov/ACVP-Server/tree/975de31eb83d87039ec88934fdc47d8c312b892d) · [Executable checks](../ByteModel.lean) · [Provenance check](../../../scripts/check-slh-dsa-byte-vectors.py)

| Parameter set and fixture | Key generation | Deterministic signing | Hedged signing | Accepting verification | Rejecting verification |
| --- | ---: | ---: | ---: | ---: | ---: |
| [SHAKE-128f](vectors.json) | 31 | 137 | 448 | 223 | 219 |
| [SHAKE-192f](vectors-192f.json) | 71 | 148 | 461 | 232 | 225 |
| [SHAKE-256f](vectors-256f.json) | 111 | 154 | 462 | 239 | 241 |
| [SHA2-128f](vectors-sha2-128f.json) | 21 | 115 | 433 | 174 | 169 |
| [SHA2-192f](vectors-sha2-192f.json) | 61 | 122 | 437 | 183 | 184 |

The National Institute of Standards and Technology is the source of these vectors. NIST-developed
software and data are provided by NIST as a public service, "AS IS", without warranty of any kind;
the software developed by NIST employees is not subject to copyright protection within the United
States. Their appearance here does not imply NIST endorsement of this project, and these records
are conformance evidence only, not an implementation-validation certificate.

Modification notice (2026-10-17): VCVio selected the five SHAKE-128f records from the upstream
keyGen, sigGen and sigVer prompt and expected-result files. Each record merges the vector-set and
test-group IDs, the test case's prompt and expected-result fields and, for signing, its group's
`deterministic` flag. The byte strings are unchanged upstream values, in upstream upper-case
hexadecimal.

The SHAKE-192f, SHAKE-256f, SHA2-128f and SHA2-192f fixtures project selected records from the
pinned sample suites. Each uses the first key-generation case, the shortest-message
deterministic and hedged signing cases, and the first accepting and first full-length rejecting
verification cases of the internal-interface group.

Modification notice (2026-10-24): VCVio selected the ten SHAKE-192f and SHAKE-256f records from
the same six upstream files. Each record merges the vector-set and test-group IDs, the test
case's prompt and expected-result fields and, for signing, its group's `deterministic` flag. The
byte strings are unchanged upstream values, in upstream upper-case hexadecimal.

Modification notice (2026-11-28): VCVio selected the ten SHA2-128f and SHA2-192f records from the
same six upstream files. Each record merges the vector-set and test-group IDs and the test case's
prompt and expected-result fields. Each signing record also carries its group's `deterministic`
flag, and each signing and verification record its group's `signatureInterface` value. The byte
strings are unchanged upstream values, in upstream upper-case hexadecimal.

`scripts/check-slh-dsa-byte-vectors.py` checks every fixture in this directory against a local
copy of the pinned corpus: the source digests, each record field against the upstream case it
names, the selection rule and each fixture's statement of it, and that each fixture has a row in
the table above and an entry in the executable's `acvpFixtures` table. It also requires the
supported `schema_version` and each field's exact JSON type. The executable fails unless that
table lists each fixture in this directory exactly once, and it rejects a `schema_version` other
than 1 and a byte field that is not an even number of hexadecimal digits.

## Upstream license notice

The ACVP-Server README at the pinned revision (SHA-256
`d5a569884ee83bd1c4737042d0a2cc7d68c6950690f75a73ef14f505a9aa3555`) states the following
license, reproduced unchanged:

> NIST-developed software is provided by NIST as a public service. You may use, copy, and distribute copies of the software in any medium, provided that you keep intact this entire notice. You may improve, modify, and create derivative works of the software or any portion of the software, and you may copy and distribute such modifications or works. Modified works should carry a notice stating that you changed the software and should note the date and nature of any such change. Please explicitly acknowledge the National Institute of Standards and Technology as the source of the software.

> NIST-developed software is expressly provided "AS IS." NIST MAKES NO WARRANTY OF ANY KIND, EXPRESS, IMPLIED, IN FACT, OR ARISING BY OPERATION OF LAW, INCLUDING, WITHOUT LIMITATION, THE IMPLIED WARRANTY OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, NON-INFRINGEMENT, AND DATA ACCURACY. NIST NEITHER REPRESENTS NOR WARRANTS THAT THE OPERATION OF THE SOFTWARE WILL BE UNINTERRUPTED OR ERROR-FREE, OR THAT ANY DEFECTS WILL BE CORRECTED. NIST DOES NOT WARRANT OR MAKE ANY REPRESENTATIONS REGARDING THE USE OF THE SOFTWARE OR THE RESULTS THEREOF, INCLUDING BUT NOT LIMITED TO THE CORRECTNESS, ACCURACY, RELIABILITY, OR USEFULNESS OF THE SOFTWARE.

> You are solely responsible for determining the appropriateness of using and distributing the software and you assume all risks associated with its use, including but not limited to the risks and costs of program errors, compliance with applicable laws, damage to or loss of data, programs or equipment, and the unavailability or interruption of operation. This software is not intended to be used in any situation where a failure could cause risk of injury or damage to property. The software developed by NIST employees is not subject to copyright protection within the United States.
