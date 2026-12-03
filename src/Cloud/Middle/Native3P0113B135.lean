import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B135
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨40375251247082240,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨11409003770374144,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨1669015219431424,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨18604323801040128,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,4326,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨40375251247082240,[3, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨11409003770374144,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨1669015219431424,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨18604323801040128,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,4326,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60720540704910780,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR02L : Box := [(60720540704910780,61310060517579817),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(60720540704910780,61310060517579817),(90196531338362613,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,4328,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (113,4329,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4329,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03LLR : native3View.lookup (113,4329,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4329,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨35480338535341824,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36577255502586112,[0, 2, 5, 3, 4]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR03RL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR03RLL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 7, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (113,4329,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4329,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨35480338535341824,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36577255502586112,[0, 2, 5, 3, 4]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,4329,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (113,4330,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4330,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (113,4330,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4330,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(60131020892241743,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨35381080830806016,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36676513207121920,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04RL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR04RLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (113,4330,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4330,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(60131020892241743,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨35381080830806016,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36676513207121920,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,4330,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,60720540704910780),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR05L : Box := [(60131020892241743,60720540704910780),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (113,4333,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4333,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (113,4333,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4333,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(60131020892241743,60720540704910780),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨35464987619131136,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36592606418796800,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(60131020892241743,60720540704910780),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR05RL : Box := [(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR05RLL : Box := [(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR05RLL : native3View.lookup (113,4333,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4333,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (113,4333,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4333,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(60131020892241743,60720540704910780),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨35464987619131136,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36592606418796800,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,4333,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06L : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (113,4334,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (113,4334,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR06LRL : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06LRL : native3View.lookup (113,4334,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR06LRR : native3View.lookup (113,4334,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RLL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06RLL : native3View.lookup (113,4334,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06RLR : native3View.lookup (113,4334,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR06RRL : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR06RRR : native3View.lookup (113,4334,6,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,6,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,4334,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR07L : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(60720540704910780,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (113,4334,7,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,7,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (113,4334,8,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,8,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(60720540704910780,61310060517579817),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (113,4334,9,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,9,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60720540704910780,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,4334,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60720540704910780,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR08L : Box := [(60720540704910780,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(60720540704910780,61310060517579817),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(60720540704910780,61310060517579817),(88427971900355503,90196531338362613),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(60720540704910780,61310060517579817),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (113,4334,10,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,10,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(60720540704910780,61310060517579817),(90196531338362613,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(60720540704910780,61310060517579817),(90196531338362613,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(60720540704910780,61310060517579817),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08LRR : native3View.lookup (113,4334,11,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4334,11,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(60720540704910780,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,4334,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (113,4335,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4335,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (113,4335,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4335,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(60131020892241743,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨35381080830806016,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36676513207121920,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR09RLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR09RLR : native3View.lookup (113,4335,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4335,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(60131020892241743,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨35381080830806016,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36676513207121920,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,4335,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (113,4335,3,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4335,3,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(60131020892241743,61310060517579817),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨35381080830806016,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨36676513207121920,[0, 2, 5, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(60131020892241743,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 11, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,4335,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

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

def boxR11R : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 11, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR11RRR : native3View.lookup (113,4342,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4342,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,4342,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (113,4343,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4343,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR12RRR : native3View.lookup (113,4343,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4343,1,0),boxR12RRR,exactR12RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,4343,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (113,4344,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4344,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (113,4344,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4344,1,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR13RRL : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (113,4344,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4344,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR13RRR : native3View.lookup (113,4344,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4344,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,4344,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,62489100142917890),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,62489100142917890),(90196531338362613,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-6189071787913905),(5439393586742556,5779355685913965),(-8610882487532389,-8341792409797002),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,4344,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (113,4347,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4347,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (113,4347,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4347,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done) .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (113,4347,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4347,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,6119317785085375),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR15RRR : native3View.lookup (113,4347,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,4347,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,4347,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B135
