import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B077
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,3578,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 3, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 3, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,3578,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨34556008813762304,[11, 6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨1311020158095872,[0, 7, 8, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8874377614332672,[1, 11, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1761364894476544,[3, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12245304180653824,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3268844424898048,[4, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10040673951708672,[3, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (369,3590,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3590,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨34556008813762304,[11, 6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨1311020158095872,[0, 7, 8, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8874377614332672,[1, 11, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1761364894476544,[3, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12245304180653824,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3268844424898048,[4, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10040673951708672,[3, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨34556008813762304,[11, 6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨1311020158095872,[0, 7, 8, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨8874377614332672,[1, 11, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1761364894476544,[3, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12245304180653824,[6, 0, 9, 7, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3268844424898048,[4, 0, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10040673951708672,[3, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (369,3590,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨16141593528134400,[6, 0, 9, 7, 2, 8, 1, 11]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9015469625657856,[11, 6, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16368931624704256,[6, 0, 7, 2, 8, 10, 1, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3390402870149376,[6, 0, 9, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨2928984615645696,[0, 2, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1422654468194816,[6, 0, 9, 2, 8, 10, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14314886615834624,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8474670689606912,[3, 4, 0, 9, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨16141593528134400,[6, 0, 9, 7, 2, 8, 1, 11]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9015469625657856,[11, 6, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16368931624704256,[6, 0, 7, 2, 8, 10, 1, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3390402870149376,[6, 0, 9, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨2928984615645696,[0, 2, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1422654468194816,[6, 0, 9, 2, 8, 10, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14314886615834624,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8474670689606912,[3, 4, 0, 9, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

theorem exactR03LRR : native3View.lookup (369,3594,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3594,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨16141593528134400,[6, 0, 9, 7, 2, 8, 1, 11]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9015469625657856,[11, 6, 12, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16368931624704256,[6, 0, 7, 2, 8, 10, 1, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3390402870149376,[6, 0, 9, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨2928984615645696,[0, 2, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1422654468194816,[6, 0, 9, 2, 8, 10, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14314886615834624,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8474670689606912,[3, 4, 0, 9, 8, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done)))) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,3594,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨14076726764510720,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6610221679390976,[6, 0, 9, 2, 8, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17177971924480768,[6, 0, 9, 7, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨5221503939112448,[11, 6, 12, 0, 7, 8, 1]⟩,.terminal⟩,⟨⟨11477730733093120,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11228818786667520,[11, 6, 12, 0, 9, 2, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6264620210672384,[4, 0, 9, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 6]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨14076726764510720,[1, 3, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6610221679390976,[6, 0, 9, 2, 8, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17177971924480768,[6, 0, 9, 7, 8, 10, 1, 11]⟩,.terminal⟩,⟨⟨5221503939112448,[11, 6, 12, 0, 7, 8, 1]⟩,.terminal⟩,⟨⟨11477730733093120,[6, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11228818786667520,[11, 6, 12, 0, 9, 2, 8, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6264620210672384,[4, 0, 9, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,3595,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 3, 11, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,3624,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR06RRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR06RRL : native3View.lookup (369,3624,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR06RRR : native3View.lookup (369,3624,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,3624,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 3, 4, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-5381801554707744,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 10, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,3624,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR08LLR : native3View.lookup (369,3624,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR08LRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(6799241983428195,7479166181771014),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR08LRL : native3View.lookup (369,3624,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR08LRR : native3View.lookup (369,3624,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,3624,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR09RRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR09RRL : native3View.lookup (369,3624,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,3624,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR10LLL : native3View.lookup (369,3624,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR10LLR : native3View.lookup (369,3624,7,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,7,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR10LRL : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR10LRL : native3View.lookup (369,3624,8,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,8,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR10LRR : native3View.lookup (369,3624,9,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3624,9,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,3624,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-5381801554707744,-4305441243766195),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,3624,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR12LLL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR12LLL : native3View.lookup (369,3626,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3626,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR12LRL : native3View.lookup (369,3626,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3626,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(7074237752028440,7958517471031995),(17678029156913308,18357953355256127),(-5381801554707744,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,3626,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR13LRL : Box := [(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR13LRL : native3View.lookup (369,3629,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3629,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR13RL : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6996342021120067),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR13RRL : Box := [(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,3629,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14LLL : Box := [(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR14LLL : native3View.lookup (369,3629,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3629,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR14LLR : native3View.lookup (369,3629,2,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3629,2,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14LRL : Box := [(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 0 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14RLL : Box := [(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR14RLL : native3View.lookup (369,3629,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3629,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR14RRL : Box := [(63668139768255964,64847179393594037),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(64847179393594037,66026219018932111),(210458573122846097,211342852841849652),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-5919981710178518,-5381801554707744),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR14RRR : native3View.lookup (369,3629,4,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3629,4,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,3629,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR15LRL : Box := [(63668139768255964,64847179393594037),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR15LRL : native3View.lookup (369,3630,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3630,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR15LRR : native3View.lookup (369,3630,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3630,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 0 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7534522176590841,-6996342021120067),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def boxR15RRL : Box := [(63668139768255964,64847179393594037),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(64847179393594037,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-8610882487532389,-8072702332061615),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]

theorem exactR15RRR : native3View.lookup (369,3630,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,3630,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,3630,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B077
