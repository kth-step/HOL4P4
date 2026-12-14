/* A test of HOL4P4.EXE, not from petr4: update_checksum with CRC-32, CRC-16 and
 * csum16, over data that is not a multiple of 16 bits (zero-padded) and over data
 * with an invalid header, which contributes no bits as in BMv2 (CRC-16, since
 * csum16 does not tell no bits from zeros here); update_checksum_with_payload; and
 * verify_checksum and verify_checksum_with_payload, whose result ingress copies
 * from standard_metadata.checksum_error to err. The expected outputs are the
 * standard CRC-32, CRC-16/ARC and Internet checksum of the data, and BMv2
 * (simple_switch 1.15.2) gives the same outputs. */

#include <core.p4>
#include <v1model.p4>

header myhdr_t {
    bit<24> d;
    bit<8>  sel;
    bit<32> crc32;
    bit<16> crc16;
    bit<16> csum_odd;
    bit<16> crc16_inv;
    bit<16> csum_pay;
    bit<16> given;
    bit<16> given_pay;
    bit<8>  err;
}

header opt_t {
    bit<16> x;
}

struct Headers {
    myhdr_t myhdr;
    opt_t   opt;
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

control vrfy(inout Headers h, inout Meta m) {
    apply {
        verify_checksum(true, { h.myhdr.d, h.myhdr.sel }, h.myhdr.given, HashAlgorithm.csum16);
        verify_checksum_with_payload(true, { h.myhdr.d }, h.myhdr.given_pay, HashAlgorithm.csum16);
    }
}

control ingress(inout Headers h,
    inout Meta m,
    inout standard_metadata_t sm)
{
    apply {
        h.myhdr.err = (bit<8>) sm.checksum_error;
    }
}

control egress(inout Headers h,
    inout Meta m,
    inout standard_metadata_t sm)
{
    apply { }
}

control update(inout Headers h, inout Meta m) {
    apply {
        update_checksum(true, { h.myhdr.d }, h.myhdr.crc32, HashAlgorithm.crc32);
        update_checksum(true, { h.myhdr.d }, h.myhdr.crc16, HashAlgorithm.crc16);
        update_checksum(true, { h.myhdr.d }, h.myhdr.csum_odd, HashAlgorithm.csum16);
        update_checksum(true, { h.myhdr.d, h.opt, h.myhdr.sel }, h.myhdr.crc16_inv, HashAlgorithm.crc16);
        update_checksum_with_payload(true, { h.myhdr.d }, h.myhdr.csum_pay, HashAlgorithm.csum16);
    }
}

control deparser(packet_out b,
    in Headers h)
{
    apply {
        b.emit(h.myhdr);
    }
}

V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;
