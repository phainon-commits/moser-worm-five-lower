import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B138
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (113,4393,3,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4393,3,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,4393,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (113,4394,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4394,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,4394,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR02RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 11, 4, 7]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,4394,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (113,4394,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4394,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,4394,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (113,4394,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4394,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (113,4394,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4394,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,4394,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (113,4394,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4394,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05RLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (113,4394,5,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4394,5,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,85775132743344838),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 7]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,4394,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done)) .done))

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (113,4396,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (113,4396,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (113,4396,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,4396,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (113,4396,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (113,4396,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (113,4396,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,4396,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR08R : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (113,4396,6,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,6,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (113,4396,7,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,7,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨4713442238496000,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨21332341462220288,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3879056087957248,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2854483373787392,[0, 8, 2, 1, 7]⟩,.terminal⟩,⟨⟨6182753714225920,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨17861886599699968,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨15233630561541120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (2,3) .done .done)) .done))) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (113,4396,8,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,8,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (113,4396,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 3, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (113,4396,9,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,9,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨4713442238496000,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨21332341462220288,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3879056087957248,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2854483373787392,[0, 8, 2, 1, 7]⟩,.terminal⟩,⟨⟨6182753714225920,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨17861886599699968,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨15233630561541120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,2) (.branch (0,0) .done .done) .done))) .done)) .done))

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (113,4396,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LLL : native3View.lookup (113,4396,10,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,10,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (113,4396,11,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,11,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (113,4396,12,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,12,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (113,4396,13,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,13,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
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

theorem source_R10 : hybridView.lookup (113,4396,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RLL : native3View.lookup (113,4396,14,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,14,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (113,4396,15,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,15,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (113,4396,16,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4396,16,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,4396,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (113,4397,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4397,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 3, 7]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,4397,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨18410149578373888,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16043654386917120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10443046401287168,[0, 2, 10, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10031638308082176,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨9637979592571648,[1, 7, 12, 0, 9, 8, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7491125770695936,[0, 2, 5, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨18410149578373888,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16043654386917120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10443046401287168,[0, 2, 10, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10031638308082176,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨9637979592571648,[1, 7, 12, 0, 9, 8, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7491125770695936,[0, 2, 5, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (113,4398,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4398,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨18410149578373888,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16043654386917120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10443046401287168,[0, 2, 10, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10031638308082176,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨9637979592571648,[1, 7, 12, 0, 9, 8, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7491125770695936,[0, 2, 5, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,4398,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨18410149578373888,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16043654386917120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10443046401287168,[0, 2, 10, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10031638308082176,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨9637979592571648,[1, 7, 12, 0, 9, 8, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7491125770695936,[0, 2, 5, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RLL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (113,4398,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4398,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨18410149578373888,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16043654386917120,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10443046401287168,[0, 2, 10, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10031638308082176,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨9637979592571648,[1, 7, 12, 0, 9, 8, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7491125770695936,[0, 2, 5, 1, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done .done)) .done))) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (113,4398,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4398,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,4398,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LRL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(0,3537118876014220),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLL : native3View.lookup (113,4398,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4398,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (113,4398,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4398,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RRL : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(56593902016227524,61310060517579817),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (113,4398,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4398,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,4398,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B138
