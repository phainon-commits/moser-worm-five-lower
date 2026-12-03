import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 0 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-5381801554707744,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,1200,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR01LRL : native3View.lookup (369,1201,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (369,1201,1,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,1,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (369,1201,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR01RRR : native3View.lookup (369,1201,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,1201,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (369,1201,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨50079247641815040,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6278503783677696,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3738722482549504,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1667618939105024,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10293501190780672,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,3) .done .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (369,1201,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨50079247641815040,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6278503783677696,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3738722482549504,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1667618939105024,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10293501190780672,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (369,1201,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨50079247641815040,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6278503783677696,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3738722482549504,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1667618939105024,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10293501190780672,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,1201,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (369,1201,7,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,7,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (369,1201,8,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,8,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (369,1201,9,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,9,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨50079247641815040,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6278503783677696,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3738722482549504,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1667618939105024,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10293501190780672,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,1201,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (369,1201,10,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,10,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (369,1201,11,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,11,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14278408165199210),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (369,1201,12,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,12,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,1201,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (369,1201,13,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1201,13,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨50079247641815040,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨6278503783677696,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3738722482549504,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨1667618939105024,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨10293501190780672,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,1201,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (369,1205,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1205,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR06LRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (1,1) (.branch (0,0) .done (.branch (2,1) .done .done)) .done) .done))

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR06LRR : native3View.lookup (369,1205,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1205,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR06RRR : native3View.lookup (369,1205,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1205,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,1205,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (369,1205,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1205,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨51342586530125056,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨10523555316189440,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6369171305084160,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3822280886529280,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨51342586530125056,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨10523555316189440,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6369171305084160,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3822280886529280,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (369,1205,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,1205,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨51342586530125056,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨10523555316189440,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6369171305084160,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3822280886529280,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,1205,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,1205,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨51342586530125056,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨10523555316189440,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6369171305084160,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨3822280886529280,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 0 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5779355685913965,6119317785085375),(-5381801554707744,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,1205,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) .done .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 0 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,1206,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,1) .done .done))

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 0 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,1206,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done .done) .done)) .done)))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,1206,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨49039428843441408,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨5690398483790336,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5952180754376192,[0, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨4498214912818432,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2718671295148032,[0, 2, 8, 1, 4]⟩,.terminal⟩,⟨⟨4158699748353536,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) .done .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,1206,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6119317785085375,6799241983428195),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-6458161865649292,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-6458161865649292,-5381801554707744),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6119317785085375,6799241983428195),(-5381801554707744,-4305441243766195),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,1206,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,1207,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B037
