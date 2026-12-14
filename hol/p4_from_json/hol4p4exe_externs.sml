(* The externs that HOL4P4.EXE, the CakeML-translated semantics of hol/cake_sem,
 * implements: for each architecture, the extern objects ("" for the externs
 * that are not methods of an object) and their methods.
 *
 * Two places rely on this list:
 *  - the hol4p4exe modes of the import tool (petr4_to_hol4p4.sml) exclude the
 *    programs that use any other extern, and
 *  - cake_sem/p4_cake_transformScript.sml checks, when it is built, that its
 *    extern maps (transform_ext_map and transform_ebpf_ext_map) implement
 *    exactly these externs.
 * The list has no dependencies, so that the import tool can use it without CakeML. *)
structure hol4p4exe_externs =
struct

val implemented_externs =
 [("v1model",
   [("header", ["isValid", "setValid", "setInvalid"]),
    ("", ["mark_to_drop", "verify", "verify_checksum", "update_checksum", "verify_checksum_with_payload", "update_checksum_with_payload", "hash", "truncate", "assert", "assume"]),
    ("packet_in", ["extract", "lookahead", "advance"]),
    ("packet_out", ["emit"]),
    ("direct_counter", ["count"]),
    ("direct_meter", []),
    ("action_selector", []),
    ("register", ["read", "write"]),
    ("counter", ["count"])]),
  ("ebpf",
   [("header", ["isValid", "setValid", "setInvalid"]),
    ("", ["verify"]),
    ("packet_in", ["extract", "lookahead", "advance"]),
    ("packet_out", ["emit"]),
    ("CounterArray", ["increment", "add"])])];

(* The implemented externs of an architecture; none for an architecture that
 * HOL4P4.EXE does not support *)
fun implemented_externs_of arch_name =
 case List.find (fn (arch_name', _) => arch_name' = arch_name) implemented_externs of
   SOME (_, exts) => exts
 | NONE => [];

end
