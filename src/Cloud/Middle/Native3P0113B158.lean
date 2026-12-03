import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B158
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00L : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR00LL : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR00LLL : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (113,6626,3,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6626,3,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨2458468519245824,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩,⟨⟨47379500594459904,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨21790035933363456,[0, 5, 10, 11, 7, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨429588990858752,[4, 0, 9, 2, 5, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(71921417145622478,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8072702332061615,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,6626,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 11, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (113,6652,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 11, 3, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,6652,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) (.branch (0,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done) .done) .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,6652,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04LL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) (.branch (0,1) .done .done) .done) .done) .done))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04LRL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (113,6652,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6652,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR04RRL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (113,6652,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6652,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,6652,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done) .done) .done) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 11, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,6652,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LLL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (113,6652,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6652,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06LRL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (113,6652,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6652,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RLL : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR06RLL : native3View.lookup (113,6652,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6652,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨56495400576746240,[3, 7, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7240230745547008,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6675991587309824,[0, 5, 11, 3, 7]⟩,.terminal⟩,⟨⟨1645971128324864,[0, 5, 11, 7, 12]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73100456770960552,74279496396298625),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(14278408165199210,14958332363542030),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (113,6652,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(74279496396298625,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 11, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,6655,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR08L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR08RL : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 12]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,6655,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR09L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR09LL : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR09LRL : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (113,6655,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6655,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,6655,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,6655,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11LL : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11LRL : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (113,6655,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6655,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (113,6655,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6655,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(74279496396298625,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14278408165199210),(-13992684042240132,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨5517319233736960,[11, 3, 7, 12, 0, 8, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23656447596461824,[11, 7, 12, 0, 8, 2, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1965350951025152,[3, 7, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4295603281031680,[11, 7, 12, 0, 9, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24979154527558912,[7, 0, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5923445522300160,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5720272925813248,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,6655,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (113,6663,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6663,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,6663,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,6663,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (113,6663,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6663,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,6663,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 11, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(74279496396298625,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(74279496396298625,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (113,6663,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,6663,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(74279496396298625,75458536021636699),(86659412462348393,88427971900355503),(8842797190035550,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-8072702332061615),(14278408165199210,14958332363542030),(-14530864197710906,-13992684042240132),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨39847975422104064,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨32209618615823872,[4, 0, 9, 5, 10, 1, 3]⟩,.terminal⟩] (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,6663,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B158
