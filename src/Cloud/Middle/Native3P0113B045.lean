import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,1061,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (113,1061,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1061,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (113,1061,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1061,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (113,1061,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1061,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,1061,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02LRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR02LRL : native3View.lookup (113,1061,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1061,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,1061,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (113,1063,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1063,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (113,1063,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1063,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,0) .done .done))

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (113,1063,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1063,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,1063,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (113,1063,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1063,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,1063,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (113,1065,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (113,1065,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,1065,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (113,1065,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (113,1065,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,3,0),boxR06LRR,exactR06LRR,hit⟩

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

def boxR06R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (113,1065,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (113,1065,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,1065,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (113,1065,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (113,1065,7,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,7,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (113,1065,8,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,8,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (113,1065,9,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1065,9,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,1065,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,1066,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR09LL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (113,1066,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1066,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (113,1066,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1066,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (113,1066,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1066,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,1066,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,1066,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 3, 7, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (113,1066,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1066,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (113,1066,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1066,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,1066,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (113,1073,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1073,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,1073,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13RLL : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (113,1073,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1073,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (113,1073,5,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1073,5,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(10611356628042660,14148475504056880),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4079545190056917,4759469388399736),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,1073,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) .done .done)))) .done)) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨8306343626152704,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨38935714777063424,[12, 0, 9, 5, 10, 1, 3, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7400017420928512,[0, 5, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨17415518213783296,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,1074,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (113,1074,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1074,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (113,1074,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,1074,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨8306343626152704,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨38935714777063424,[12, 0, 9, 5, 10, 1, 3, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7400017420928512,[0, 5, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨17415518213783296,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,3537118876014220),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨8306343626152704,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨38935714777063424,[12, 0, 9, 5, 10, 1, 3, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7400017420928512,[0, 5, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨17415518213783296,[5, 1, 11, 7, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,1074,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B045
