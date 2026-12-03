import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(69563337894946331,70742377520284405),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨929121208874496,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨12190031711660032,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨27777364539231488,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨13190880109890560,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17970196468271360,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(69563337894946331,70742377520284405),(309497901651244261,310382181370247816),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,1) .done .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,1548,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨11179605513106176,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨1347817756056064,[10, 1, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18445852547034112,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨17706272704836608,[1, 5, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23378045516894976,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,1554,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨11179605513106176,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨1347817756056064,[10, 1, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18445852547034112,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨17706272704836608,[1, 5, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23378045516894976,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(69563337894946331,70742377520284405),(310382181370247816,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,1) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,1554,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨8121276946233856,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10522489658080000,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9500021441809664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21758304400768000,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19219832740092928,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2935668850943488,[2, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨8121276946233856,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10522489658080000,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9500021441809664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21758304400768000,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19219832740092928,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2935668850943488,[2, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨8121276946233856,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10522489658080000,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9500021441809664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21758304400768000,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19219832740092928,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2935668850943488,[2, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,1563,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨8121276946233856,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10522489658080000,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9500021441809664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21758304400768000,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19219832740092928,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2935668850943488,[2, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨8121276946233856,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10522489658080000,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9500021441809664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21758304400768000,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19219832740092928,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2935668850943488,[2, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,71921417145622478),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨8121276946233856,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨10522489658080000,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨9500021441809664,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21758304400768000,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19219832740092928,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨2935668850943488,[2, 10, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) .done .done)))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,1563,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (625,1565,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1565,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (625,1565,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1565,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (625,1565,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1565,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (625,1565,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(71921417145622478,73100456770960552),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (625,1565,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (625,1570,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1570,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨27951959113224192,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22215166359831552,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨17786381288019968,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4104087276852224,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨27951959113224192,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22215166359831552,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨17786381288019968,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4104087276852224,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨27951959113224192,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22215166359831552,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨17786381288019968,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4104087276852224,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,68384298269608258),(309497901651244261,310382181370247816),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨27951959113224192,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22215166359831552,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨17786381288019968,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4104087276852224,[0, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,1570,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨1821899946173440,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28861743568686336,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9139138934897920,[12, 0, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21604748701925376,[11, 5, 12, 0, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10630062886244864,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨1821899946173440,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28861743568686336,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9139138934897920,[12, 0, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21604748701925376,[11, 5, 12, 0, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10630062886244864,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,1571,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨1821899946173440,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28861743568686336,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9139138934897920,[12, 0, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21604748701925376,[11, 5, 12, 0, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10630062886244864,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨1821899946173440,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28861743568686336,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9139138934897920,[12, 0, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21604748701925376,[11, 5, 12, 0, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10630062886244864,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (625,1571,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1571,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,67205258644270184),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨1821899946173440,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28861743568686336,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9139138934897920,[12, 0, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21604748701925376,[11, 5, 12, 0, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10630062886244864,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,1571,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨25612817364612096,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23214966113187072,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21627248483007744,[1, 5, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1602562077121024,[1, 5, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨25612817364612096,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23214966113187072,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21627248483007744,[1, 5, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1602562077121024,[1, 5, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨25612817364612096,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23214966113187072,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21627248483007744,[1, 5, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1602562077121024,[1, 5, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,1573,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨25612817364612096,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23214966113187072,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21627248483007744,[1, 5, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1602562077121024,[1, 5, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨25612817364612096,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23214966113187072,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21627248483007744,[1, 5, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1602562077121024,[1, 5, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (625,1573,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1573,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(67205258644270184,68384298269608258),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨25612817364612096,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23214966113187072,[10, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21627248483007744,[1, 5, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1602562077121024,[1, 5, 12, 0, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,1573,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨511363892377856,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34855282204875776,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10457692549326336,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨2835515349014528,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨19834745432511488,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3562994609821952,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done))) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (625,1579,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1579,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (625,1579,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨511363892377856,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34855282204875776,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10457692549326336,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨2835515349014528,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨19834745432511488,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3562994609821952,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 11, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (0,0) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def boxR13RRL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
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

theorem source_R13 : hybridView.lookup (625,1579,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨511363892377856,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34855282204875776,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10457692549326336,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨2835515349014528,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨19834745432511488,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3562994609821952,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done))) .done))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (625,1579,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1579,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (625,1579,2,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1579,2,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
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

theorem source_R14 : hybridView.lookup (625,1579,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15L : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(0,3537118876014220),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨511363892377856,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34855282204875776,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10457692549326336,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨2835515349014528,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨19834745432511488,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3562994609821952,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RLL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨511363892377856,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34855282204875776,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨10457692549326336,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨2835515349014528,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨19834745432511488,[5, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3562994609821952,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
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

theorem source_R15 : hybridView.lookup (625,1579,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B006
