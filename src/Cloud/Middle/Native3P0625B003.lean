import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLL : native3View.lookup (625,1428,8,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,8,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LLR : native3View.lookup (625,1428,9,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,9,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRL : native3View.lookup (625,1428,10,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,10,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (625,1428,11,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,11,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLL : native3View.lookup (625,1428,12,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,12,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (625,1428,13,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,13,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRL : native3View.lookup (625,1428,14,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,14,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (625,1428,15,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,15,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,1428,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LLL : native3View.lookup (625,1428,16,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,16,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (625,1428,17,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,17,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLL : native3View.lookup (625,1428,18,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,18,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (625,1428,19,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,19,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (625,1428,20,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,20,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (625,1428,21,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1428,21,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,1428,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,1433,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (625,1433,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (625,1433,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (625,1433,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (625,1433,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (625,1433,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (625,1433,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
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

theorem source_R03 : hybridView.lookup (625,1433,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))))) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (625,1433,6,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,6,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (625,1433,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,7,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (625,1433,8,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,8,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (625,1433,9,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,9,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,1433,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5, 4]⟩,(.cut 0 2 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,1433,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,1433,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,1433,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (625,1433,10,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,10,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (625,1433,11,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1433,11,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(5439393586742556,8159090380113834),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (625,1433,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (625,1434,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1434,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨20670692416993536,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7653658408108288,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨8899761049740032,[6, 7, 3, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9085140034866176,[5, 0, 9, 7, 10, 11]⟩,.terminal⟩,⟨⟨4842281861752064,[8, 1, 5, 4, 0, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19073219973593344,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1832840292874496,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨20670692416993536,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7653658408108288,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨8899761049740032,[6, 7, 3, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9085140034866176,[5, 0, 9, 7, 10, 11]⟩,.terminal⟩,⟨⟨4842281861752064,[8, 1, 5, 4, 0, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19073219973593344,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1832840292874496,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,1434,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(9518938776799473,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨20670692416993536,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7653658408108288,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨8899761049740032,[6, 7, 3, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9085140034866176,[5, 0, 9, 7, 10, 11]⟩,.terminal⟩,⟨⟨4842281861752064,[8, 1, 5, 4, 0, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19073219973593344,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1832840292874496,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨20670692416993536,[5, 12, 0, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7653658408108288,[0, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨8899761049740032,[6, 7, 3, 1, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9085140034866176,[5, 0, 9, 7, 10, 11]⟩,.terminal⟩,⟨⟨4842281861752064,[8, 1, 5, 4, 0, 2, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19073219973593344,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1832840292874496,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,1434,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (625,1435,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1435,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,1435,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 8, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done) .done)))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)))) .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (625,1435,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1435,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,1435,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,1435,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,1435,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def boxR15LL : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨7715570258278144,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27600584936104448,[5, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11236517855646208,[8, 1, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18805364478268928,[8, 1, 11, 5, 12, 0, 6, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6699556509630208,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LRL : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨7715570258278144,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27600584936104448,[5, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11236517855646208,[8, 1, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18805364478268928,[8, 1, 11, 5, 12, 0, 6, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6699556509630208,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨7715570258278144,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27600584936104448,[5, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11236517855646208,[8, 1, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18805364478268928,[8, 1, 11, 5, 12, 0, 6, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6699556509630208,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨7715570258278144,[5, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27600584936104448,[5, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11236517855646208,[8, 1, 5, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18805364478268928,[8, 1, 11, 5, 12, 0, 6, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6699556509630208,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,1437,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B003
