package duraflow.subdomains.equipmentRequest

import duraflow.generic.vis.{Approximates, Color, Visualization, Visualizer, Wire}
import duraflow.generic.vis.Approximates.lump
import libretto.lambda.util.Exists

given Visualizer[Activity, Approximates] = {
  val COLOR = Color.rgb(251, 159, 251)

  Visualizer.labeledBoxes(
    [A, B] => (appr: A Approximates B) =>
      appr.inDesc,
    [A, B] => (a: Activity[A, B]) => a match
        case Activity.RequestApproval =>
          ("RequestApproval", Exists(lump), Exists(lump), COLOR)
        case Activity.RequestMonitorFromIT =>
          ("RequestMonitorFromIT", Exists(lump), Exists(lump), COLOR)
        case Activity.RequestChairFromOfficeMgmt =>
          ("RequestChairFromOfficeMgmt", Exists(lump), Exists(lump), COLOR)
        case Activity.OrderFromSupplier =>
          ("OrderFromSupplier", Exists(lump), Exists(lump), COLOR)
  )
}
