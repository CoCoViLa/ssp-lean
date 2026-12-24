import SSP

/-!
# Axioms used by the main theorems

Only the standard axioms of Lean are allowed: no `sorryAx`, and no trust in
compiled code. The build fails if this changes.
-/

/-- info: 'SSP.accepts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.accepts_sound

/-- info: 'SSP.accepts_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.accepts_runs

/-- info: 'SSP.accepts_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.accepts_correct

/-- info: 'SSP.accepts_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.accepts_agree

/-- info: 'SSP.solve_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.solve_accepts

/-- info: 'SSP.solve_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.solve_complete

/-- info: 'SSP.derivable_iff_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.derivable_iff_accepted

/-- info: 'SSP.Refutes.not_derives' depends on axioms: [propext] -/
#guard_msgs in #print axioms SSP.Refutes.not_derives

/-- info: 'SSP.exists_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.exists_refutes

/-- info: 'SSP.derives_iff_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.derives_iff_entails

/-- info: 'SSP.entails_iff_derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.entails_iff_derives

/-- info: 'SSP.ok_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.ok_sound

/-- info: 'SSP.ok_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.ok_runs

/-- info: 'SSP.ok_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.ok_correct

/-- info: 'SSP.ok_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.ok_agree

/-- info: 'SSP.System.solve_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.System.solve_ok

/-- info: 'SSP.System.solve_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.System.solve_complete

/-- info: 'SSP.solvable_iff_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.solvable_iff_ok

/-- info: 'SSP.System.solve_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.System.solve_nodup

/-- info: 'SSP.solvable_iff_s4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.solvable_iff_s4

/-- info: 'SSP.solvable_iff_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.solvable_iff_total

/-- info: 'SSP.Fast.accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SSP.Fast.accepts_eq
