import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (113,960,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,960,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 1, 3, 4]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (113,960,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,960,5,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (113,960,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR01RLL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (113,960,6,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,960,6,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (113,960,7,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,960,7,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R01 : hybridView.lookup (113,960,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨4530897964785920,[5, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨31682973020740096,[5, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11347858366257408,[0, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨24495864686144512,[4, 0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,961,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨4530897964785920,[5, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨31682973020740096,[5, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11347858366257408,[0, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨24495864686144512,[4, 0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,961,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨4530897964785920,[5, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨31682973020740096,[5, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11347858366257408,[0, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨24495864686144512,[4, 0, 9, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,961,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,962,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (113,962,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,962,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,962,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,962,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,962,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,962,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08LL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (113,962,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,962,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(60131020892241743,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,962,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨30108280678749696,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨10765673123057664,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨2261934973548800,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨21363803392149248,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨2537230619047168,[7, 0, 9, 5, 10, 3]⟩,.terminal⟩,⟨⟨4060878786576384,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨959792464798976,[5, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,965,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(60131020892241743,61310060517579817),(83122293586334172,84006573305337727),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨30108280678749696,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨10765673123057664,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨2261934973548800,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨21363803392149248,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨2537230619047168,[7, 0, 9, 5, 10, 3]⟩,.terminal⟩,⟨⟨4060878786576384,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨959792464798976,[5, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,965,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done))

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

theorem source_R11 : hybridView.lookup (113,971,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (113,971,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,971,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (113,971,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (113,971,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,3537118876014220),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR14RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (113,971,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,971,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (113,971,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15RLL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (113,974,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,974,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (113,974,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,974,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RRL : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (113,974,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,974,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (113,974,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,974,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,974,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B037
