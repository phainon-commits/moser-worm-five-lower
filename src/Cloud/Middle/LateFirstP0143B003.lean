import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0143B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RLL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RLRL : Box := [(4716158501352293,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RLRLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RLRLLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RLRLLLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,225491328345906533),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLRLLLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLLLL : EfficientHigh.check ruleR00RLRLLLL boxR00RLRLLLL = true := by decide +kernel

theorem areaR00RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLL boxR00RLRLLLL).symm.trans geometryR00RLRLLLL) hit

def boxR00RLRLLLR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RLRLLLRL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,5872038189985381),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLRLLLRL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLLLRL : EfficientHigh.check ruleR00RLRLLLRL boxR00RLRLLLRL = true := by decide +kernel

theorem areaR00RLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLRL boxR00RLRLLLRL).symm.trans geometryR00RLRLLLRL) hit

def boxR00RLRLLLRR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5872038189985381,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 12, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00RLRLLLRR : EfficientHigh.check ruleR00RLRLLLRR boxR00RLRLLLRR = true := by decide +kernel

theorem areaR00RLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLLRR boxR00RLRLLLRR).symm.trans geometryR00RLRLLLRR) hit

theorem areaR00RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLLR 4 hit with left | right
  · exact areaR00RLRLLLRL p w left
  · exact areaR00RLRLLLRR p w right

theorem areaR00RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLLL 2 hit with left | right
  · exact areaR00RLRLLLL p w left
  · exact areaR00RLRLLLR p w right

def boxR00RLRLLR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR00RLRLLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLLR : EfficientHigh.check ruleR00RLRLLR boxR00RLRLLR = true := by decide +kernel

theorem areaR00RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLLR boxR00RLRLLR).symm.trans geometryR00RLRLLR) hit

theorem areaR00RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRLL 8 hit with left | right
  · exact areaR00RLRLLL p w left
  · exact areaR00RLRLLR p w right

def boxR00RLRLR : Box := [(5895198126690366,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RLRLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRLR : EfficientHigh.check ruleR00RLRLR boxR00RLRLR = true := by decide +kernel

theorem areaR00RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRLR boxR00RLRLR).symm.trans geometryR00RLRLR) hit

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRL 0 hit with left | right
  · exact areaR00RLRLL p w left
  · exact areaR00RLRLR p w right

def boxR00RLRR : Box := [(4716158501352293,7074237752028440),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RLRRL : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RLRRLL : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RLRRLLL : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,225491328345906533),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLRRLLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLLL : EfficientHigh.check ruleR00RLRRLLL boxR00RLRRLLL = true := by decide +kernel

theorem areaR00RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLLL boxR00RLRRLLL).symm.trans geometryR00RLRRLLL) hit

def boxR00RLRRLLR : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RLRRLLRL : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,5872038189985381),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLRRLLRL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLLRL : EfficientHigh.check ruleR00RLRRLLRL boxR00RLRRLLRL = true := by decide +kernel

theorem areaR00RLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLLRL boxR00RLRRLLRL).symm.trans geometryR00RLRRLLRL) hit

def boxR00RLRRLLRR : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5872038189985381,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 6, 4, 7, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RLRRLLRR : EfficientHigh.check ruleR00RLRRLLRR boxR00RLRRLLRR = true := by decide +kernel

theorem areaR00RLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLLRR boxR00RLRRLLRR).symm.trans geometryR00RLRRLLRR) hit

theorem areaR00RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLLR 4 hit with left | right
  · exact areaR00RLRRLLRL p w left
  · exact areaR00RLRRLLRR p w right

theorem areaR00RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLL 2 hit with left | right
  · exact areaR00RLRRLLL p w left
  · exact areaR00RLRRLLR p w right

def boxR00RLRRLR : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR00RLRRLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLR : EfficientHigh.check ruleR00RLRRLR boxR00RLRRLR = true := by decide +kernel

theorem areaR00RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLR boxR00RLRRLR).symm.trans geometryR00RLRRLR) hit

theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRL 8 hit with left | right
  · exact areaR00RLRRLL p w left
  · exact areaR00RLRRLR p w right

def boxR00RLRRR : Box := [(5895198126690366,7074237752028440),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RLRRR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRR : EfficientHigh.check ruleR00RLRRR boxR00RLRRR = true := by decide +kernel

theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRR boxR00RLRRR).symm.trans geometryR00RLRRR) hit

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 0 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 1 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(7074237752028440,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(3133193892438374,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (143,1895,8,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RLL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01RLRL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done) .done)

theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := by decide +kernel

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit

def boxR01RLRR : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 6, 4, 7, 11, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 4 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(7074237752028440,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (143,1895,9,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLRL : Box := [(4716158501352293,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLRLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLRLLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 6, 7, 11, 0]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR02RLRLLL : EfficientHigh.check ruleR02RLRLLL boxR02RLRLLL = true := by decide +kernel

theorem areaR02RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLL boxR02RLRLLL).symm.trans geometryR02RLRLLL) hit

def boxR02RLRLLR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR02RLRLLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLR : EfficientHigh.check ruleR02RLRLLR boxR02RLRLLR = true := by decide +kernel

theorem areaR02RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLR boxR02RLRLLR).symm.trans geometryR02RLRLLR) hit

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLL 8 hit with left | right
  · exact areaR02RLRLLL p w left
  · exact areaR02RLRLLR p w right

def boxR02RLRLR : Box := [(5895198126690366,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RLRLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLR : EfficientHigh.check ruleR02RLRLR boxR02RLRLR = true := by decide +kernel

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLR boxR02RLRLR).symm.trans geometryR02RLRLR) hit

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 0 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(4716158501352293,7074237752028440),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLRRL : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02RLRRLL : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR02RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 6, 7, 11, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLL : EfficientHigh.check ruleR02RLRRLL boxR02RLRRLL = true := by decide +kernel

theorem areaR02RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLL boxR02RLRRLL).symm.trans geometryR02RLRRLL) hit

def boxR02RLRRLR : Box := [(4716158501352293,5895198126690366),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR02RLRRLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLR : EfficientHigh.check ruleR02RLRRLR boxR02RLRRLR = true := by decide +kernel

theorem areaR02RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLR boxR02RLRRLR).symm.trans geometryR02RLRRLR) hit

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRL 8 hit with left | right
  · exact areaR02RLRRLL p w left
  · exact areaR02RLRRLR p w right

def boxR02RLRRR : Box := [(5895198126690366,7074237752028440),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RLRRR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRR : EfficientHigh.check ruleR02RLRRR boxR02RLRRR = true := by decide +kernel

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRR boxR02RLRRR).symm.trans geometryR02RLRRR) hit

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 0 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 1 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(7074237752028440,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(3592347043375872,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (143,1895,10,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (143,1895,11,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RLL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RLRL : Box := [(4716158501352293,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RLRLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04RLRLLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR04RLRLLLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,225491328345906533),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR04RLRLLLL : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLLLL : EfficientHigh.check ruleR04RLRLLLL boxR04RLRLLLL = true := by decide +kernel

theorem areaR04RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLLL boxR04RLRLLLL).symm.trans geometryR04RLRLLLL) hit

def boxR04RLRLLLR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR04RLRLLLRL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR04RLRLLLRLL : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,5381801554707742)]

def ruleR04RLRLLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 11, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLRLLLRLL : EfficientHigh.check ruleR04RLRLLLRLL boxR04RLRLLLRLL = true := by decide +kernel

theorem areaR04RLRLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLLRLL boxR04RLRLLLRLL).symm.trans geometryR04RLRLLLRLL) hit

def boxR04RLRLLLRLR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,16652896931445130),(-5439393586742557,0),(5381801554707742,6458161865649291)]

def ruleR04RLRLLLRLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLLLRLR : EfficientHigh.check ruleR04RLRLLLRLR boxR04RLRLLLRLR = true := by decide +kernel

theorem areaR04RLRLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLLRLR boxR04RLRLLLRLR).symm.trans geometryR04RLRLLLRLR) hit

theorem areaR04RLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLLLRL 8 hit with left | right
  · exact areaR04RLRLLLRLL p w left
  · exact areaR04RLRLLLRLR p w right

def boxR04RLRLLLRR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(225491328345906533,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR04RLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 7, 4, 10, 11, 0]⟩,(.cut 1 6 true (.side 1 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RLRLLLRR : EfficientHigh.check ruleR04RLRLLLRR boxR04RLRLLLRR = true := by decide +kernel

theorem areaR04RLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLLRR boxR04RLRLLLRR).symm.trans geometryR04RLRLLLRR) hit

theorem areaR04RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLLLR 5 hit with left | right
  · exact areaR04RLRLLLRL p w left
  · exact areaR04RLRLLLRR p w right

theorem areaR04RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLLL 2 hit with left | right
  · exact areaR04RLRLLLL p w left
  · exact areaR04RLRLLLR p w right

def boxR04RLRLLR : Box := [(4716158501352293,5895198126690366),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR04RLRLLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLLR : EfficientHigh.check ruleR04RLRLLR boxR04RLRLLR = true := by decide +kernel

theorem areaR04RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLR boxR04RLRLLR).symm.trans geometryR04RLRLLR) hit

theorem areaR04RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLL 8 hit with left | right
  · exact areaR04RLRLLL p w left
  · exact areaR04RLRLLR p w right

def boxR04RLRLR : Box := [(5895198126690366,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RLRLR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLR : EfficientHigh.check ruleR04RLRLR boxR04RLRLR = true := by decide +kernel

theorem areaR04RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLR boxR04RLRLR).symm.trans geometryR04RLRLR) hit

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRL 0 hit with left | right
  · exact areaR04RLRLL p w left
  · exact areaR04RLRLR p w right

def boxR04RLRR : Box := [(4716158501352293,7074237752028440),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 0]⟩,.terminal⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 1 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(7074237752028440,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(5676932886640466,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,16652896931445130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨30878185747496448,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11708169916727296,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2343549159393280,[3, 1, 9, 4, 10, 11, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27127689214310912,[9, 4, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (143,1895,12,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(91965090776369723,99039328528398163),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(91965090776369723,99039328528398163),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(4716158501352293,7074237752028440),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RLL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RLRL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05RLRLL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05RLRLLL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,225491328345906533),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLLL : EfficientHigh.check ruleR05RLRLLL boxR05RLRLLL = true := by decide +kernel

theorem areaR05RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLL boxR05RLRLLL).symm.trans geometryR05RLRLLL) hit

def boxR05RLRLLR : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(225491328345906533,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05RLRLLRL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(225491328345906533,226375608064910089),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLLRL : EfficientHigh.check ruleR05RLRLLRL boxR05RLRLLRL = true := by decide +kernel

theorem areaR05RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLRL boxR05RLRLLRL).symm.trans geometryR05RLRLLRL) hit

def boxR05RLRLLRR : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(225491328345906533,226375608064910089),(-16998104958570491,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05RLRLLRRL : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(225491328345906533,226375608064910089),(-16998104958570491,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLRLLRRL : EfficientHigh.check ruleR05RLRLLRRL boxR05RLRLLRRL = true := by decide +kernel

theorem areaR05RLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLRRL boxR05RLRLLRRL).symm.trans geometryR05RLRLLRRL) hit

def boxR05RLRLLRRR : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(225491328345906533,226375608064910089),(-16998104958570491,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RLRLLRRR : FullHigh.Rule := .corner [⟨⟨41640319018648320,[8, 0, 2, 1, 9, 4, 7]⟩,.terminal⟩,⟨⟨30417275019279616,[8, 0, 2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLRLLRRR : EfficientHigh.check ruleR05RLRLLRRR boxR05RLRLLRRR = true := by decide +kernel

theorem areaR05RLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLRRR boxR05RLRLLRRR).symm.trans geometryR05RLRLLRRR) hit

theorem areaR05RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLLRR 5 hit with left | right
  · exact areaR05RLRLLRRL p w left
  · exact areaR05RLRLLRRR p w right

theorem areaR05RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLLR 3 hit with left | right
  · exact areaR05RLRLLRL p w left
  · exact areaR05RLRLLRR p w right

theorem areaR05RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLL 2 hit with left | right
  · exact areaR05RLRLLL p w left
  · exact areaR05RLRLLR p w right

def boxR05RLRLR : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRLR : EfficientHigh.check ruleR05RLRLR boxR05RLRLR = true := by decide +kernel

theorem areaR05RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLR boxR05RLRLR).symm.trans geometryR05RLRLR) hit

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRL 4 hit with left | right
  · exact areaR05RLRLL p w left
  · exact areaR05RLRLR p w right

def boxR05RLRR : Box := [(4716158501352293,5895198126690366),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 5, 12, 1, 9, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 7 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(5895198126690366,7074237752028440),(91965090776369723,99039328528398163),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (143,1896,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(84890853024341283,91965090776369723),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(84890853024341283,91965090776369723),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(4716158501352293,7074237752028440),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR06RLL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR06RLRL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06RLRLL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,225491328345906533),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLL : EfficientHigh.check ruleR06RLRLL boxR06RLRLL = true := by decide +kernel

theorem areaR06RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLL boxR06RLRLL).symm.trans geometryR06RLRLL) hit

def boxR06RLRLR : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(225491328345906533,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06RLRLRL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(225491328345906533,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,10577486270350862),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06RLRLRLL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(225491328345906533,226375608064910089),(-17678029156913310,-16998104958570491),(8610882487532388,10577486270350862),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06RLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLL : EfficientHigh.check ruleR06RLRLRLL boxR06RLRLRLL = true := by decide +kernel

theorem areaR06RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLL boxR06RLRLRLL).symm.trans geometryR06RLRLRLL) hit

def boxR06RLRLRLR : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(225491328345906533,226375608064910089),(-16998104958570491,-16318180760227671),(8610882487532388,10577486270350862),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06RLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRLR : EfficientHigh.check ruleR06RLRLRLR boxR06RLRLRLR = true := by decide +kernel

theorem areaR06RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRLR boxR06RLRLRLR).symm.trans geometryR06RLRLRLR) hit

theorem areaR06RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLRL 3 hit with left | right
  · exact areaR06RLRLRLL p w left
  · exact areaR06RLRLRLR p w right

def boxR06RLRLRR : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(225491328345906533,226375608064910089),(-17678029156913310,-16318180760227671),(10577486270350862,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06RLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRLRR : EfficientHigh.check ruleR06RLRLRR boxR06RLRLRR = true := by decide +kernel

theorem areaR06RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRLRR boxR06RLRLRR).symm.trans geometryR06RLRLRR) hit

theorem areaR06RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRLR 4 hit with left | right
  · exact areaR06RLRLRL p w left
  · exact areaR06RLRLRR p w right

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRL 2 hit with left | right
  · exact areaR06RLRLL p w left
  · exact areaR06RLRLR p w right

def boxR06RLRR : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR06RLRRL : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(224607048626902978,225491328345906533),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR06RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRRL : EfficientHigh.check ruleR06RLRRL boxR06RLRRL = true := by decide +kernel

theorem areaR06RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRL boxR06RLRRL).symm.trans geometryR06RLRRL) hit

def boxR06RLRRR : Box := [(4716158501352293,5895198126690366),(84890853024341283,91965090776369723),(225491328345906533,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR06RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 5, 1, 9, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done .done)) .done))

theorem geometryR06RLRRR : EfficientHigh.check ruleR06RLRRR boxR06RLRRR = true := by decide +kernel

theorem areaR06RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRRR boxR06RLRRR).symm.trans geometryR06RLRRR) hit

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLRR 2 hit with left | right
  · exact areaR06RLRRL p w left
  · exact areaR06RLRRR p w right

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 7 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(5895198126690366,7074237752028440),(84890853024341283,91965090776369723),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12544090053169336),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 0 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (143,1896,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (143,1896,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(4716158501352293,7074237752028440),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RLRL : Box := [(4716158501352293,7074237752028440),(99039328528398163,106113566280426603),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RLRLL : Box := [(4716158501352293,7074237752028440),(99039328528398163,106113566280426603),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLL : EfficientHigh.check ruleR08RLRLL boxR08RLRLL = true := by decide +kernel

theorem areaR08RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLL boxR08RLRLL).symm.trans geometryR08RLRLL) hit

def boxR08RLRLR : Box := [(4716158501352293,7074237752028440),(99039328528398163,106113566280426603),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRLR : EfficientHigh.check ruleR08RLRLR boxR08RLRLR = true := by decide +kernel

theorem areaR08RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRLR boxR08RLRLR).symm.trans geometryR08RLRLR) hit

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRL 2 hit with left | right
  · exact areaR08RLRLL p w left
  · exact areaR08RLRLR p w right

def boxR08RLRR : Box := [(4716158501352293,7074237752028440),(106113566280426603,113187804032455044),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RLRRL : Box := [(4716158501352293,7074237752028440),(106113566280426603,113187804032455044),(222838489188895868,224607048626902978),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRL : EfficientHigh.check ruleR08RLRRL boxR08RLRRL = true := by decide +kernel

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRL boxR08RLRRL).symm.trans geometryR08RLRRL) hit

def boxR08RLRRR : Box := [(4716158501352293,7074237752028440),(106113566280426603,113187804032455044),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRR : EfficientHigh.check ruleR08RLRRR boxR08RLRRR = true := by decide +kernel

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRR boxR08RLRRR).symm.trans geometryR08RLRRR) hit

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 2 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 1 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(7074237752028440,9432317002704587),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 1, 9, 4, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (143,1896,3,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0143B003
