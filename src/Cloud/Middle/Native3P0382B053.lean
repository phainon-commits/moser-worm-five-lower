import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B053
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR00L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨2325975627232512,[11, 4, 12, 0, 5, 1]⟩,(.cut 1 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3409604068883456,[11, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨54553534635317504,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨8006812863805184,[0, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3761666842689280,[12, 0, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,6143,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨2325975627232512,[11, 4, 12, 0, 5, 1]⟩,(.cut 1 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3409604068883456,[11, 4, 7, 12, 0, 8, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨54553534635317504,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨8006812863805184,[0, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3761666842689280,[12, 0, 8, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR01RL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,17221764975064777),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,17221764975064777),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR01RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,15069044353181679),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 11, 6, 4, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(15069044353181679,17221764975064777),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,6143,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR02RLL : native3View.lookup (382,6221,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6221,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR02RLR : native3View.lookup (382,6221,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6221,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR02RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(8842797190035550,10611356628042660),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR02RRR : native3View.lookup (382,6221,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6221,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (382,6221,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(8842797190035550,10611356628042660),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,6231,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,6269,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR05LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR05LRL : native3View.lookup (382,6269,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6269,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR05LRR : native3View.lookup (382,6269,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6269,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,6269,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR06LLR : native3View.lookup (382,6269,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6269,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,5439393586742556),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,6269,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR07LLR : native3View.lookup (382,6269,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6269,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR07LRR : native3View.lookup (382,6269,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6269,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,6269,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨25986245023436288,[11, 4, 12, 0, 8, 5, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨45318226000537856,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨753123013953792,[12, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨25986245023436288,[11, 4, 12, 0, 8, 5, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨45318226000537856,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨753123013953792,[12, 0, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)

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

theorem source_R08 : hybridView.lookup (382,6270,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR09LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR09RRL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR09RRL : native3View.lookup (382,6295,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6295,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,6295,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR10LL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR10LRL : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR10LRL : native3View.lookup (382,6295,3,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6295,3,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

theorem exactR10LRR : native3View.lookup (382,6295,4,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6295,4,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def boxR10RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,5381801554707742)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,6295,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR11LLR : native3View.lookup (382,6416,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6416,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR11LRR : native3View.lookup (382,6416,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6416,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR11RLR : native3View.lookup (382,6416,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6416,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,6416,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

theorem exactR12LRR : native3View.lookup (382,6416,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6416,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(10763603109415485,12916323731298582),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 6, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,6416,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR13RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

theorem exactR13RLL : native3View.lookup (382,6449,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6449,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

theorem exactR13RRL : native3View.lookup (382,6449,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6449,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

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

theorem source_R13 : hybridView.lookup (382,6449,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

theorem exactR14LLL : native3View.lookup (382,6449,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6449,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

theorem exactR14LLR : native3View.lookup (382,6449,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6449,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

theorem exactR14RLR : native3View.lookup (382,6449,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6449,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR14RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

theorem exactR14RRR : native3View.lookup (382,6449,5,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,6449,5,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (382,6449,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR15LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 5, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done .done)) .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(0,2719696793371278),(5381801554707742,6458161865649291)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,6449,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B053
