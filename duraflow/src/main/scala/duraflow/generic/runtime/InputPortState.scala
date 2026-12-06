package duraflow.generic.runtime

enum InputPortState[Val[_], A]:
  case Empty()
  case Completed(value: Value[Val, A])
