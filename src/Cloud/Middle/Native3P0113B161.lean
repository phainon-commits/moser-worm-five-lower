import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B161
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR00LLL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨45248126782058496,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23921493528268800,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨45248126782058496,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23921493528268800,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨45248126782058496,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23921493528268800,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2887973727600640,[0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,6870,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨62041832441276928,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8646846685936384,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨1368914910714624,[10, 11, 4, 0, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨62041832441276928,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8646846685936384,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨1368914910714624,[10, 11, 4, 0, 8, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,6900,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,15917034942063990),(19037877553598947,20397725950284586),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,15917034942063990),(19037877553598947,20397725950284586),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,15917034942063990),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,15917034942063990),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,15917034942063990),(19037877553598947,20397725950284586),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,7007,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 11]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 11, 7, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,7048,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 11]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 11, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,7048,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

theorem exactR05RLL : native3View.lookup (113,7048,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,7048,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

theorem exactR05RLR : native3View.lookup (113,7048,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,7048,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,7048,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 11, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,7120,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR07RLL : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR07RLL : native3View.lookup (113,7120,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,7120,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

theorem exactR07RLR : native3View.lookup (113,7120,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,7120,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(14148475504056880,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(14148475504056880,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 11, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(14148475504056880,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 11]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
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

theorem source_R07 : hybridView.lookup (113,7120,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(14148475504056880,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def boxR08RLL : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0)]

theorem exactR08RLL : native3View.lookup (113,7120,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,7120,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(0,14148475504056880),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0)]

theorem exactR08RLR : native3View.lookup (113,7120,3,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,7120,3,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(88427971900355503,91965090776369723),(14148475504056880,28296951008113761),(21757574346970226,24477271140341504),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-8610882487532389,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,7120,3,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B161
