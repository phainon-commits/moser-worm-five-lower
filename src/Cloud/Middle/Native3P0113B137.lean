import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B137
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(90196531338362613,91080811057366168),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00LRL : Box := [(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (113,4375,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4375,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,61310060517579817),(90196531338362613,91080811057366168),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (113,4375,5,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4375,5,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(90196531338362613,91080811057366168),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,4375,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01LLL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (113,4378,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4378,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 3 9 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (113,4378,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4378,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,4378,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (113,4378,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (113,4379,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4379,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR03LLR : native3View.lookup (113,4379,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4379,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RLL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (113,4379,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4379,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (113,4379,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4379,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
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

theorem source_R03 : hybridView.lookup (113,4379,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (113,4379,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4379,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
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

theorem source_R04 : hybridView.lookup (113,4379,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05LLL : native3View.lookup (113,4382,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4382,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05LLR : native3View.lookup (113,4382,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4382,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (113,4382,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4382,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (113,4382,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4382,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (113,4382,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4382,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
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

theorem source_R05 : hybridView.lookup (113,4382,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,4382,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR07LLL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (113,4383,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4383,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (113,4383,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4383,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨5559077540164608,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨15902225374068480,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨18429346906244608,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨13553096593558784,[2, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18613847623891456,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,4383,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,4386,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,4387,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (113,4387,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4387,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (113,4387,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4387,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR10LRR : native3View.lookup (113,4387,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4387,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,4387,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (113,4388,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4388,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (113,4388,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4388,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11LRR : native3View.lookup (113,4388,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4388,2,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,4388,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (2,0) (.branch (0,1) .done .done) .done) .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR12LRL : native3View.lookup (113,4389,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4389,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LRR : native3View.lookup (113,4389,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4389,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,60131020892241743),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,4389,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (113,4392,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4392,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,4392,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,4392,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (113,4393,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4393,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (113,4393,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4393,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,4393,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B137
