import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B094
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LLL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (369,4969,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4969,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,61310060517579817),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 5, 4, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 5, 6, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00RLR : native3View.lookup (369,4969,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4969,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,4969,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,4969,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,61310060517579817),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨40827107687275264,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨23853000736884736,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨7377485613767936,[0, 2, 8, 1, 5, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,4975,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LLL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6, 12]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (369,4975,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4975,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,61310060517579817),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨40827107687275264,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨23853000736884736,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨7377485613767936,[0, 2, 8, 1, 5, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,4975,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨40827107687275264,[0, 2, 1, 5, 6]⟩,.terminal⟩,⟨⟨23853000736884736,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨7377485613767936,[0, 2, 8, 1, 5, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,4975,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (369,4983,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4983,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (369,4983,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4983,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)))

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨45880450581851136,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9849667945781504,[0, 7, 2, 1, 4]⟩,.terminal⟩,⟨⟨5978966961069824,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨10348508549225472,[0, 7, 2, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,4983,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (369,4983,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4983,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done)))

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (369,4983,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4983,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (369,4983,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4983,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨45880450581851136,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9849667945781504,[0, 7, 2, 1, 4]⟩,.terminal⟩,⟨⟨5978966961069824,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨10348508549225472,[0, 7, 2, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,4983,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (369,4983,5,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4983,5,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨45880450581851136,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9849667945781504,[0, 7, 2, 1, 4]⟩,.terminal⟩,⟨⟨5978966961069824,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨10348508549225472,[0, 7, 2, 1, 3, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,4983,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 5, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (369,4991,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 5, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (369,4991,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨40927476207241216,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15594057819942656,[3, 6, 12, 0, 9, 7, 2, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7776610118674944,[0, 2, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6260088913641728,[0, 2, 8, 1, 3, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1499360978427392,[5, 6, 0, 9, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) (.branch (1,1) .done .done) .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (369,4991,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (369,4991,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,4991,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (369,4991,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨40927476207241216,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15594057819942656,[3, 6, 12, 0, 9, 7, 2, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7776610118674944,[0, 2, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6260088913641728,[0, 2, 8, 1, 3, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1499360978427392,[5, 6, 0, 9, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LRL : native3View.lookup (369,4991,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (369,4991,6,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,6,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨40927476207241216,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15594057819942656,[3, 6, 12, 0, 9, 7, 2, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7776610118674944,[0, 2, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6260088913641728,[0, 2, 8, 1, 3, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1499360978427392,[5, 6, 0, 9, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (369,4991,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (369,4991,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4991,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,4991,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (369,4997,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (369,4997,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,4997,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (369,4997,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (369,4997,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,4997,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (369,4997,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (369,4997,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,4997,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (369,4997,6,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,6,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,4997,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (369,4997,7,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,7,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (369,4997,8,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,8,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,4997,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRL : native3View.lookup (369,4997,9,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4997,9,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨13181820543121920,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13792617769686528,[4, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28705695785841408,[2, 1, 3, 4, 6, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7915888227521280,[0, 2, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8461571711756800,[6, 0, 7, 2, 8, 1, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,4997,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B094
