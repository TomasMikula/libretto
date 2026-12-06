package duraflow.subdomains.backgroundcheck

import duraflow.generic.runtime

object TestApp extends runtime.TestApp[Action, Val, EmailAddress, Report](
  DummyActionExecutor(_),
  emailAddress("john.doe@example.com"),
  backgroundCheck,
)
