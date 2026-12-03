import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B111
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR00RRL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00RRL : native3View.lookup (625,5287,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,5287,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)))) .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,5287,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR02RLL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (625,5287,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (625,5287,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,5287,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR03RLL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (625,5287,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (625,5287,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (625,5287,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (625,5287,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,5287,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR04RLL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (625,5287,8,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,8,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (625,5287,9,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,9,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (625,5287,10,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,10,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (625,5287,11,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5287,11,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,5287,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (625,5288,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05RRL : native3View.lookup (625,5288,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (625,5288,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,5288,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06RLL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (625,5288,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (625,5288,4,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,4,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (625,5288,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(68384298269608258,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (625,5288,6,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5288,6,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,5288,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (625,5290,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (625,5290,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,5290,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,1) .done .done)) .done)) .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,5290,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (625,5290,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (625,5290,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (625,5290,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (625,5290,5,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,5,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,5290,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,0) .done .done))) .done)) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) (.branch (0,3) (.branch (0,1) .done .done) .done))) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (625,5290,10,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,10,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,5290,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR11RLL : native3View.lookup (625,5290,11,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,11,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done .done) .done))) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,5290,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (625,5290,12,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,12,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (625,5290,13,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5290,13,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨25648700623652864,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9532705289027584,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7919133506168576,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨17309223270466304,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨8618946288241408,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3028885060371200,[10, 11, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) (.branch (0,2) (.branch (0,1) .done (.branch (1,1) .done (.branch (2,2) (.branch (1,2) .done .done) .done))) .done) .done) .done)) .done)) .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,5290,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨27422198491446528,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3640503110331648,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7541946914670848,[3, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10348773648253696,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨23104171873225216,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (625,5291,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5291,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,5291,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨27422198491446528,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3640503110331648,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7541946914670848,[3, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10348773648253696,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨23104171873225216,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RRL : native3View.lookup (625,5291,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5291,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (625,5291,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5291,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,5291,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨27422198491446528,[3, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3640503110331648,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨7541946914670848,[3, 5, 12, 0, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10348773648253696,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨23104171873225216,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,70742377520284405),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10198862975142293,10878787173485113),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,5291,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B111
