package duraflow.generic.vis

trait ToSVG[A] {
  extension (a: A)
    def toSVG: SVGElem
}
