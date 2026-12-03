import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B090
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 2, 8, 1, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 5, 4, 6]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 2, 8, 1, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,4861,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 2, 8, 1, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (369,4861,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4861,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 2, 8, 1, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,4861,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LL : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 2, 8, 1, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,4861,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (369,4863,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4863,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨41228112809401344,[2, 8, 1, 3, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨904734636212480,[0, 2, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨2517857735623424,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨6474627328752384,[8, 1, 5, 6, 12, 0, 7, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20932261527938304,[1, 3, 4, 12, 0, 9, 2, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨41228112809401344,[2, 8, 1, 3, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨904734636212480,[0, 2, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨2517857735623424,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨6474627328752384,[8, 1, 5, 6, 12, 0, 7, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20932261527938304,[1, 3, 4, 12, 0, 9, 2, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨41228112809401344,[2, 8, 1, 3, 6, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨904734636212480,[0, 2, 8, 1, 5, 6]⟩,.terminal⟩,⟨⟨2517857735623424,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨6474627328752384,[8, 1, 5, 6, 12, 0, 7, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20932261527938304,[1, 3, 4, 12, 0, 9, 2, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,4863,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨40664347939630592,[6, 0, 7, 2, 8, 1]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12836570434531328,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨18556675663766016,[0, 7, 2, 1, 6]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6, 12]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (369,4864,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4864,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨40664347939630592,[6, 0, 7, 2, 8, 1]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12836570434531328,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨18556675663766016,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (369,4864,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨40664347939630592,[6, 0, 7, 2, 8, 1]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12836570434531328,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨18556675663766016,[0, 7, 2, 1, 6]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨40664347939630592,[6, 0, 7, 2, 8, 1]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12836570434531328,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨18556675663766016,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,4864,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 6, 12]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨57882292186945280,[6, 0, 7, 2, 8, 1]⟩,.terminal⟩,⟨⟨6743548390612736,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨4663051062318080,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2768702398051840,[0, 2, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06LRR : native3View.lookup (369,4865,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4865,0,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(56593902016227524,61310060517579817),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨57882292186945280,[6, 0, 7, 2, 8, 1]⟩,.terminal⟩,⟨⟨6743548390612736,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨4663051062318080,[6, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2768702398051840,[0, 2, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,4865,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (369,4866,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4866,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(61310060517579817,62489100142917890),(212227132560853208,213995691998860318),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,4866,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (369,4867,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4867,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,62489100142917890),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6459279884256785),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,4867,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 6, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(61310060517579817,62489100142917890),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6459279884256785,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (369,4869,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4869,0,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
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

theorem source_R09 : hybridView.lookup (369,4869,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (369,4870,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4870,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6119317785085375,6799241983428195),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (369,4870,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4870,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,4870,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(0,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (369,4875,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4875,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(0,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,4875,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (369,4877,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4877,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(215764251436867428,219301370312881648),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,58951981266903670),(215764251436867428,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,4877,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(56593902016227524,58951981266903670),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (369,4877,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4877,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(215764251436867428,219301370312881648),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,4877,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨12491647920799232,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31178651361749248,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24489673097502976,[12, 0, 7, 2, 8, 10, 1, 5, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨3897621657876480,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(58951981266903670,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,4878,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(215764251436867428,219301370312881648),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,4887,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B090
