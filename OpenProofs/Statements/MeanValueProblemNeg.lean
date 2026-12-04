import FormalConjectures.Wikipedia.MeanValueProblem

/-! Exact negation of the upstream constant-one mean value statement. -/

namespace OpenProofs.Statements.MeanValueProblemNeg

/-- Smale's constant-one mean value conjecture has a polynomial counterexample. -/
theorem mean_value_problem_false : ¬ (type_of% @MeanValueProblem.mean_value_problem) := by sorry

end OpenProofs.Statements.MeanValueProblemNeg
