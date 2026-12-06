package duraflow.generic.runtime

enum WorkflowResult[Val[_], A] {
  case Success(value: Value[Val, A])
}
