/* A test of HOL4P4.EXE, not from petr4: the deterministic hash algorithms of
 * v1model.p4 over the same data, and an offset and range (base + h mod max).
 * The expected outputs are the standard CRC-32, CRC-16/ARC, Internet checksum,
 * 16-bit XOR and identity of the data. */

#include <core.p4>
#include <v1model.p4>

header myhdr_t {
    bit<32> data;
    bit<32> crc32;
    bit<16> crc16;
    bit<16> csum16;
    bit<16> xor16;
    bit<32> identity;
    bit<16> ranged;
}

struct Headers {
    myhdr_t myhdr;
}

struct Meta {}

parser p(packet_in b,
    out Headers h,
    inout Meta m,
    inout standard_metadata_t sm)
{
    state start {
        b.extract(h.myhdr);
        transition accept;
    }
}

control ingress(inout Headers h,
    inout Meta m,
    inout standard_metadata_t sm)
{
    apply {
        hash(h.myhdr.crc32, HashAlgorithm.crc32, 32w0, { h.myhdr.data }, 64w4294967296);
        hash(h.myhdr.crc16, HashAlgorithm.crc16, 16w0, { h.myhdr.data }, 32w65536);
        hash(h.myhdr.csum16, HashAlgorithm.csum16, 16w0, { h.myhdr.data }, 32w65536);
        hash(h.myhdr.xor16, HashAlgorithm.xor16, 16w0, { h.myhdr.data }, 32w65536);
        hash(h.myhdr.identity, HashAlgorithm.identity, 32w0, { h.myhdr.data }, 64w4294967296);
        hash(h.myhdr.ranged, HashAlgorithm.crc16, 16w100, { h.myhdr.data }, 16w10);
    }
}

control egress(inout Headers h,
    inout Meta m,
    inout standard_metadata_t sm)
{
    apply { }
}

control deparser(packet_out b,
    in Headers h)
{
    apply {
        b.emit(h.myhdr);
    }
}

control vrfy(inout Headers h, inout Meta m) { apply {} }
control update(inout Headers h, inout Meta m) { apply {} }

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
