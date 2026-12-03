import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B085
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨7783753993816576,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨31614657180152320,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32659182863959040,[8, 10, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,4182,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨7783753993816576,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨31614657180152320,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32659182863959040,[8, 10, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR01LRL : native3View.lookup (369,4182,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4182,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 3, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨7783753993816576,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨31614657180152320,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32659182863959040,[8, 10, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (369,4182,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4182,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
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

theorem source_R01 : hybridView.lookup (369,4182,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 3, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨31266668335283712,[6, 0, 9, 8, 10, 11]⟩,.terminal⟩,⟨⟨40790925702644224,[10, 11, 6, 12, 0, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 3, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (369,4203,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨31266668335283712,[6, 0, 9, 8, 10, 11]⟩,.terminal⟩,⟨⟨40790925702644224,[10, 11, 6, 12, 0, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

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

theorem source_R03 : hybridView.lookup (369,4203,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨31266668335283712,[6, 0, 9, 8, 10, 11]⟩,.terminal⟩,⟨⟨40790925702644224,[10, 11, 6, 12, 0, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (369,4203,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4203,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (369,4203,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4203,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 4 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨31266668335283712,[6, 0, 9, 8, 10, 11]⟩,.terminal⟩,⟨⟨40790925702644224,[10, 11, 6, 12, 0, 8]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR04RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (369,4203,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4203,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR04RRR : native3View.lookup (369,4203,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4203,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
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

theorem source_R04 : hybridView.lookup (369,4203,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨5943299668437504,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨54227695032615424,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5943299668437504,[0, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨5943299668437504,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR05RRL : native3View.lookup (369,4241,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4241,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(212227132560853208,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨5943299668437504,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨54227695032615424,[10, 1, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5943299668437504,[0, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨5943299668437504,[0, 7, 2, 8, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done .done)))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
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

theorem source_R05 : hybridView.lookup (369,4241,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨54943756307528704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[6, 0, 9, 2, 10, 1]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 11, 1, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨54943756307528704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[6, 0, 9, 2, 10, 1]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,4244,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(0,5439393586742556),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨54943756307528704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[6, 0, 9, 2, 10, 1]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 11, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨54943756307528704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[6, 0, 9, 2, 10, 1]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-6458161865649292)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨54943756307528704,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[6, 0, 9, 2, 10, 1]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8556918865199616,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,4244,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(212227132560853208,219301370312881648),(0,3537118876014220),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(219301370312881648,226375608064910089),(0,3537118876014220),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,4258,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 5, 6, 12, 0, 7]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRR : native3View.lookup (369,4298,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4298,0,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,4298,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 5, 6, 12, 0, 7]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 0 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,4302,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 5, 6, 12, 0, 7]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(56593902016227524,61310060517579817),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,66026219018932111),(212227132560853208,213995691998860318),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,4302,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(1768559438007110,3537118876014220),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(1768559438007110,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 5, 6, 12, 0, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,75458536021636699),(213995691998860318,215764251436867428),(1768559438007110,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,4304,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨11383263177635840,[0, 2, 8, 1, 3, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49020773592589312,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨8150905596272384,[1, 4, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨3502651671430400,[0, 2, 8, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 5, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,4331,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨64760667981906944,[1, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7155869372649728,[7, 8, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨141056683371264,[1, 4, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨64760667981906944,[1, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7155869372649728,[7, 8, 1, 5, 6, 0]⟩,.terminal⟩,⟨⟨141056683371264,[1, 4, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (369,4380,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4380,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (369,4380,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4380,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,4380,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨6698199500679936,[1, 3, 4, 0, 7, 2, 8]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨9472984212684288,[7, 8, 1, 3, 6, 4, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨55886410324563712,[1, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨6698199500679936,[1, 3, 4, 0, 7, 2, 8]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨9472984212684288,[7, 8, 1, 3, 6, 4, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨55886410324563712,[1, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (369,4381,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4381,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (369,4381,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4381,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,4381,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B085
