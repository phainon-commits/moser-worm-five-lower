import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0115B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR00LLL : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (115,354,10,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,354,10,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(66026219018932111,70742377520284405),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (115,354,11,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,354,11,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (115,354,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(84890853024341283,99039328528398163),(0,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01LRL : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (115,395,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,395,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(0,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01RLL : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def boxR01RRL : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(70742377520284405,73100456770960552),(91965090776369723,99039328528398163),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-4305441243766195,-3229080932824647),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]

theorem exactR01RRR : native3View.lookup (115,395,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,395,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (115,395,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (115,457,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,457,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (115,457,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 11]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (115,457,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,457,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(91965090776369723,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (115,457,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (115,457,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,457,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (115,457,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,457,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (115,457,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (115,457,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (115,457,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(84890853024341283,99039328528398163),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (115,457,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR08LLL : Box := [(70742377520284405,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(70742377520284405,75458536021636699),(106113566280426603,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (115,457,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,457,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (115,457,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨49317773837121536,[1, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨11536526168387328,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6481660168087040,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨4721633864332032,[0, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (115,457,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (115,470,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR11LLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (115,470,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,470,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (115,470,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (115,470,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (115,471,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,471,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (115,471,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,471,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (115,471,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (115,471,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(115,471,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (115,471,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (115,471,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0115B002
