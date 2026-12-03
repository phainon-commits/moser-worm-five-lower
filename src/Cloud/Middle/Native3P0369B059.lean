import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR00LLL : native3View.lookup (369,2657,21,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2657,21,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR00LLR : native3View.lookup (369,2657,22,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2657,22,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR00RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR00RLL : native3View.lookup (369,2657,23,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2657,23,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR00RLR : native3View.lookup (369,2657,24,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2657,24,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,2657,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨29043711803910912,[10, 1, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11121918376859136,[6, 12, 0, 7, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9527735456242432,[12, 0, 9, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8320518388235264,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7138509303151872,[10, 3, 6, 4, 12, 0, 2, 8]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6905200709528320,[6, 12, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR01RLL : native3View.lookup (369,2659,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2659,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨29043711803910912,[10, 1, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11121918376859136,[6, 12, 0, 7, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9527735456242432,[12, 0, 9, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8320518388235264,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7138509303151872,[10, 3, 6, 4, 12, 0, 2, 8]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6905200709528320,[6, 12, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR01RRL : native3View.lookup (369,2659,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2659,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨29043711803910912,[10, 1, 11, 6, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11121918376859136,[6, 12, 0, 7, 8, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9527735456242432,[12, 0, 9, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8320518388235264,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨7138509303151872,[10, 3, 6, 4, 12, 0, 2, 8]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6905200709528320,[6, 12, 0, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,2659,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (369,2660,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR03LLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (369,2660,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2660,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def boxR03RLL : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (369,2660,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2660,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 11, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (369,2660,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (369,2664,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2664,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,2664,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,58951981266903670),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,2664,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 3, 1, 11, 4, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,2665,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 3, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (369,2665,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (369,2665,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07LRR : native3View.lookup (369,2665,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (369,2665,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07RRL : native3View.lookup (369,2665,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR07RRR : native3View.lookup (369,2665,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,2665,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (369,2665,6,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,6,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (369,2665,7,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,7,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (369,2665,8,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,8,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (369,2665,9,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,9,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,2665,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (369,2665,10,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,10,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (369,2665,11,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,11,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09LRR : native3View.lookup (369,2665,12,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,12,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (369,2665,13,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,13,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,2665,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (369,2665,14,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,14,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (369,2665,15,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,15,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (369,2665,16,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2665,16,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,2665,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR11LRL : native3View.lookup (369,2672,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR11LRR : native3View.lookup (369,2672,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 3, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 0 2 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 3, 11, 4, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR11RRL : native3View.lookup (369,2672,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR11RRR : native3View.lookup (369,2672,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,2672,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,2672,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR13LLL : native3View.lookup (369,2672,4,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,4,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR13LRL : native3View.lookup (369,2672,5,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,5,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR13RLL : native3View.lookup (369,2672,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR13RLR : native3View.lookup (369,2672,7,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,7,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR13RRL : native3View.lookup (369,2672,8,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,8,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR13RRR : native3View.lookup (369,2672,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,2672,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14LLL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR14LLL : native3View.lookup (369,2672,10,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,10,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR14LLR : native3View.lookup (369,2672,11,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,11,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14LRL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR14LRL : native3View.lookup (369,2672,12,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,12,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR14LRR : native3View.lookup (369,2672,13,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,13,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14RLL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR14RLL : native3View.lookup (369,2672,14,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,14,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR14RLR : native3View.lookup (369,2672,15,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,15,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR14RRL : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR14RRL : native3View.lookup (369,2672,16,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,16,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR14RRR : native3View.lookup (369,2672,17,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,17,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,2672,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR15LLL : native3View.lookup (369,2672,18,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,18,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR15LLR : native3View.lookup (369,2672,19,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,19,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR15LRL : native3View.lookup (369,2672,20,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,20,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR15LRR : native3View.lookup (369,2672,21,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,21,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR15RLL : native3View.lookup (369,2672,22,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,22,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR15RLR : native3View.lookup (369,2672,23,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,23,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1883630544147711)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]

theorem exactR15RRL : native3View.lookup (369,2672,24,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,24,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1883630544147711)]

theorem exactR15RRR : native3View.lookup (369,2672,25,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,2672,25,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,2672,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B059
