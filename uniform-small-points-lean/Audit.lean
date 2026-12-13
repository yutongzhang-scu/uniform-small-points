import UniformSmallPoints
import Lean.Util.CollectAxioms

/-! Report the transitive axiom dependencies and fail on any unexpected axiom. -/
open Lean
open UniformSmallPoints

#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
#print axioms UniformSmallPoints.openAI_sharp
#print axioms UniformSmallPoints.arithmetic_input
#print axioms UniformSmallPoints.proposition_3_1
#print axioms UniformSmallPoints.uniform
#print axioms UniformSmallPoints.uniform_small_points
#print axioms UniformSmallPoints.theorem_1_1_and_corollary_1_2
#print axioms UniformSmallPoints.ratFunc_small_points
#print axioms UniformSmallPoints.corollary_6_1
#print axioms UniformSmallPoints.relative_degree
#print axioms UniformSmallPoints.relative_degree_lang
#print axioms UniformSmallPoints.fixed_field_algebraic
#print axioms UniformSmallPoints.proposition_6_2

#print axioms UniformSmallPoints.RatMap.primitive_minimum
#print axioms UniformSmallPoints.Cubic.not_conjugate
#print axioms UniformSmallPoints.Cubic.conjugate_over

#print axioms UniformSmallPoints.projective_conclusions
#print axioms UniformSmallPoints.projective_scale_eq

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (`UniformSmallPoints).isPrefixOf name && info.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
  if count == 0 then throwError "No theorems found"
  logInfo m!"PASS. Checked {count} named theorems under UniformSmallPoints. Allowed axioms {allowed}."

