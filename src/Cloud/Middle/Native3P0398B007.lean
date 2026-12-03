import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0398B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00LLL : native3View.lookup (398,1794,14,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,1794,14,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (398,1794,15,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,1794,15,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00LRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 4, 11]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) .done .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00RLL : native3View.lookup (398,1794,16,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,1794,16,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 4, 11]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR00RRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨1062535190376704,[1, 4, 10, 11, 0, 2, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4250048803810816,[0, 2, 12, 1, 4]⟩,.terminal⟩,⟨⟨65203461391902976,[12, 1, 9, 4, 10, 11, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1541548651837440,[3, 1, 4, 11, 0, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 6, 4, 11]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (398,1794,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 4, 7, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 4, 11]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (398,1824,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 4, 7, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 7, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 4, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (398,1824,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR03LLL : Box := [(0,2358079250676146),(113187804032455044,116724922908469264),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR03LLR : native3View.lookup (398,1878,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,1878,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (398,1878,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def boxR04RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-679924198342820,0),(3229080932824645,4305441243766194)]

def boxR04RLL : Box := [(0,2358079250676146),(113187804032455044,116724922908469264),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (398,1885,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (398,1885,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06LLL : Box := [(0,2358079250676146),(113187804032455044,116724922908469264),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR06LLR : native3View.lookup (398,1886,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,1886,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (398,1886,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 4, 7, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 4, 7, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 7, 11]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (398,1956,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,1956,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (398,1956,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 7, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨11373639247862272,[2, 12, 1, 9, 6, 4, 7, 11, 0]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨60319654732506880,[12, 1, 4, 10, 11, 0, 2]⟩,.terminal⟩,⟨⟨364300057558784,[12, 1, 4, 7, 11, 0, 2]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (398,1978,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 4, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

theorem exactR09LRL : native3View.lookup (398,2031,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2031,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 10, 11, 0, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (398,2031,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 4, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 10, 11, 0, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (398,2031,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 12, 1, 6, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 10, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (398,2097,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 6, 4, 7, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 10, 11, 0, 2, 12, 1]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (398,2097,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (398,2126,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2126,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (398,2126,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (398,2126,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2126,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (398,2126,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,2126,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (398,2126,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨59298921294602752,[12, 1, 9, 4, 10, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7533871621828096,[10, 0, 2, 5, 12, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2858189047152896,[1, 4, 7, 10, 0, 8, 12]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2366612074344192,[12, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨59298921294602752,[12, 1, 9, 4, 10, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7533871621828096,[10, 0, 2, 5, 12, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2858189047152896,[1, 4, 7, 10, 0, 8, 12]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2366612074344192,[12, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (398,2288,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0398B007
