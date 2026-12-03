import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0143B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR00L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR00LL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 5, 1, 9, 4, 7]⟩,(.cut 4 7 true (.side 9 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR00LRL : Box := [(0,4716158501352293),(84890853024341283,91965090776369723),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 5, 1, 9, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,4716158501352293),(91965090776369723,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR00LRR : native3View.lookup (143,2345,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2345,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR00RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR00RRL : Box := [(0,4716158501352293),(84890853024341283,91965090776369723),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR00RRL : native3View.lookup (143,2345,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2345,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(91965090776369723,99039328528398163),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 7, 11]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (143,2345,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01LRL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR01LRL : native3View.lookup (143,2345,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2345,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR01LRR : native3View.lookup (143,2345,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2345,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01RLL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR01RLR : native3View.lookup (143,2345,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2345,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def boxR01RRL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 7, 11]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(8610882487532388,10763603109415485)]

theorem exactR01RRR : native3View.lookup (143,2345,5,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2345,5,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (143,2345,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 9, 7]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 1, 9, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,3) .done .done) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (143,2357,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 9, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR03RRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR03RRR : native3View.lookup (143,2357,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2357,0,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (143,2357,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR04RLR : native3View.lookup (143,2357,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2357,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR04RRL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR04RRR : native3View.lookup (143,2357,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2357,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (143,2357,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR05RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR05RLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR05RLR : native3View.lookup (143,2357,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2357,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR05RRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR05RRR : native3View.lookup (143,2357,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2357,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (143,2357,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR06RL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR06RLL : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

theorem exactR06RLR : native3View.lookup (143,2357,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2357,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,18864634005409174),(56593902016227522,84890853024341283),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 9, 7, 11]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (143,2357,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨43165502183185664,[2, 12, 9, 4, 11]⟩,.terminal⟩,⟨⟨17533417136458752,[11, 0, 2, 1, 9, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11254011239976448,[0, 2, 1, 4, 11]⟩,.terminal⟩,⟨⟨104663478307072,[0, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def boxR07RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 7, 8]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(17221764975064777,34443529950129554),(-2719696793371279,0),(8610882487532388,12916323731298582)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 9, 6, 7, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (143,2357,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(0,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

def boxR08LLL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR08LLL : native3View.lookup (143,2425,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR08LLR : native3View.lookup (143,2425,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

def boxR08LRL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-32636361520455340),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR08LRL : native3View.lookup (143,2425,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR08LRR : native3View.lookup (143,2425,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-43515148693940453,-21757574346970227),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (143,2425,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(0,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR09LL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR09LLL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR09LLL : native3View.lookup (143,2425,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR09LLR : native3View.lookup (143,2425,5,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,5,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR09LRL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR09LRL : native3View.lookup (143,2425,6,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,6,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR09LRR : native3View.lookup (143,2425,7,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,7,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR09RL : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def boxR09RLL : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]

theorem exactR09RLL : native3View.lookup (143,2425,8,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,8,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]

theorem exactR09RLR : native3View.lookup (143,2425,9,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(143,2425,9,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,0),(0,17221764975064777)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (143,2425,1,0) = some boxR09 := by native_decide
end FifthStrict.CloudMiddle.Native3P0143B005
