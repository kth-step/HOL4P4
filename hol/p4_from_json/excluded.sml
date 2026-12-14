structure excluded = struct

(* Missing features: description, substrings of their import errors, tests excluded by name *)
val exclude_descs =
 [("adding header unions to HOL4P4",
   ["Unknown declaration element type: HeaderUnion"],
   []),
  ("adding header stacks to HOL4P4",
   ["[\"header_stack\","],
   []),
  ("adding signed integers to HOL4P4",
   ["type: [\"int\",", "[\"Left\",[\"int\","],
   []),
  ("adding if-expressions to HOL4P4",
   ["expression: [\"ternary\","],
   []),
  ("adding exit statement to HOL4P4",
   ["unknown statement name: exit"],
   []),
  ("adding varbit to HOL4P4.EXE (the hol4p4exe modes only)",
   ["HOL4P4.EXE does not support varbit"],
   []),
  ("adding these externs to HOL4P4.EXE (the hol4p4exe modes only)",
   ["HOL4P4.EXE does not implement the externs"],
   [])
 ];

(* Tests that need what v1model.p4 leaves unspecified, excluded by name in the modes for
 * HOL4P4's semantics only: HOL4P4.EXE (the hol4p4exe modes) zeroes these values, as BMv2 *)
val exclude_descs_not_hol4p4exe =
 [("BMv2's zeroed initial register contents, which v1model.p4 leaves unspecified",
   [],
   ["issue1814-1-bmv2"])
 ];

fun excluded_test_desc for_hol4p4exe testname =
 Option.map #1 (List.find (fn (_, _, tests) => List.exists (fn t => t = testname) tests)
                          (exclude_descs@(if for_hol4p4exe then [] else exclude_descs_not_hol4p4exe)));

fun excluded_error_desc msg =
 Option.map #1 (List.find (fn (_, msgs, _) => List.exists (fn m => String.isSubstring m msg) msgs) exclude_descs);

end
