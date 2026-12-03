import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B070
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LLL : native3View.lookup (527,4736,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00LLR : native3View.lookup (527,4736,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (527,4736,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (527,4736,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (527,4736,4,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,4,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (527,4736,5,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,5,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (527,4736,6,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,6,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,4736,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LLL : native3View.lookup (527,4736,7,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,7,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (527,4736,8,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,8,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (527,4736,9,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,9,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (527,4736,10,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,10,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (527,4736,11,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,11,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (527,4736,12,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,12,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (527,4736,13,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,13,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (527,4736,14,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,14,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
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

theorem source_R01 : hybridView.lookup (527,4736,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (527,4736,15,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,15,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (527,4736,16,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,16,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,4736,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (527,4736,17,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,17,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,4736,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LLL : native3View.lookup (527,4736,18,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,18,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (527,4736,19,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,19,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RLL : native3View.lookup (527,4736,20,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,20,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (527,4736,21,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,21,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,4736,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (527,4736,22,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,22,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (527,4736,23,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,23,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (527,4736,24,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,24,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (527,4736,25,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,25,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (527,4736,26,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,26,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (527,4736,27,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,27,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (527,4736,28,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,28,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,14148475504056880),(307729342213237151,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (527,4736,29,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4736,29,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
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

theorem source_R05 : hybridView.lookup (527,4736,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (527,4749,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRL : native3View.lookup (527,4749,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (527,4749,2,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,2,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨29762064326100992,[12, 9, 2, 10, 1, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6621997212568064,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨35673532499258880,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,4749,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (527,4749,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (527,4749,4,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,4,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRR : native3View.lookup (527,4749,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,5,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨29762064326100992,[12, 9, 2, 10, 1, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6621997212568064,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨35673532499258880,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,4749,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LLL : native3View.lookup (527,4749,6,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,6,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LLR : native3View.lookup (527,4749,7,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,7,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (527,4749,8,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,8,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨29762064326100992,[12, 9, 2, 10, 1, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6621997212568064,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨35673532499258880,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,4749,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LLL : native3View.lookup (527,4749,9,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,9,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (527,4749,10,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,10,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (527,4749,11,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,11,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (527,4749,12,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4749,12,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨29762064326100992,[12, 9, 2, 10, 1, 4]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6621997212568064,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨35673532499258880,[0, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,4749,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (527,4751,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,4751,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (527,4751,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,4751,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(282969510081137611,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (527,4751,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(14148475504056880,18864634005409174),(282969510081137611,297117985585194491),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (527,4751,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (527,4751,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(14148475504056880,18864634005409174),(297117985585194491,311266461089251372),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (527,4751,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,4751,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done) .done)) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,4751,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (2,1) (.branch (2,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done) .done) (.branch (2,1) .done .done)))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,4751,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (527,4751,6,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,6,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (527,4751,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨27752695986216192,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4958465013992192,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨39346433037719552,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (527,4751,8,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,8,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (527,4751,9,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,4751,9,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,4751,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B070
