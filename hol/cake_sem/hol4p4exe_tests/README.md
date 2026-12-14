Tests of HOL4P4.EXE that are not among the petr4 tests. `validate_cake_sem.sh` validates them together with the petr4 tests.

- `register-persistence-bmv2`: a register counts the packets, so the outputs show whether the contents of registers persist from one packet to the next.
- `hash-algorithms-bmv2`: the deterministic algorithms of `hash` (CRC-32, CRC-16, csum16, xor16 and identity), and the offset and range of the result. The expected outputs are the standard CRC-32, CRC-16/ARC, Internet checksum, XOR and identity of the data, computed independently of HOL4P4.
- `truncate-bmv2`: `truncate` cuts the output packet, and the length applies only to the packet that set it.
- `checksum-algorithms-bmv2`: `update_checksum` with CRC-32, CRC-16 and csum16, over data that is not a multiple of 16 bits and over data that includes an invalid header; `update_checksum_with_payload`; and `verify_checksum` and `verify_checksum_with_payload`, with right and wrong checksums. The expected outputs are computed independently of HOL4P4.
