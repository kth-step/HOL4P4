/* A test of HOL4P4.EXE, not from petr4: the register counts the packets, so the
 * outputs are 1, 2, 3 only if its contents persist from one packet to the next. */

#include <core.p4>
#include <v1model.p4>

header myhdr_t {
    bit<8> count;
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

register<bit<8>>(1) packet_count;

control ingress(inout Headers h,
    inout Meta m,
    inout standard_metadata_t sm)
{
    apply {
        bit<8> c;
        packet_count.read(c, 0);
        c = c + 1;
        packet_count.write(0, c);
        h.myhdr.count = c;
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
