import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨5772378363519488,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨48995124069056768,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17290091605351680,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00LRL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR00LRL : native3View.lookup (527,2925,12,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2925,12,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR00LRR : native3View.lookup (527,2925,13,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2925,13,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨5772378363519488,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨48995124069056768,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17290091605351680,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00RRL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR00RRL : native3View.lookup (527,2925,14,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2925,14,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR00RRR : native3View.lookup (527,2925,15,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2925,15,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2925,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨5772378363519488,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨48995124069056768,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17290091605351680,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR01LRL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR01LRL : native3View.lookup (527,2925,16,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2925,16,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 8, 5, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨5772378363519488,[0, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨48995124069056768,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17290091605351680,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2925,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LLL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02LLR : native3View.lookup (527,2927,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02LRL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (527,2927,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (527,2927,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RLL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (527,2927,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RRL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRL : native3View.lookup (527,2927,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR02RRR : native3View.lookup (527,2927,5,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,5,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2927,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (527,2927,6,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,6,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (527,2927,7,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,7,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (527,2927,8,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,8,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RLL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (527,2927,9,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,9,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRL : native3View.lookup (527,2927,10,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,10,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (527,2927,11,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,11,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2927,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 8, 5, 4, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 8, 5, 4, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RLL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR04RLL : native3View.lookup (527,2927,12,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,12,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR04RLR : native3View.lookup (527,2927,13,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,13,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RRL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR04RRL : native3View.lookup (527,2927,14,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,14,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR04RRR : native3View.lookup (527,2927,15,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,15,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,2927,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LLL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR05LLR : native3View.lookup (527,2927,16,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,16,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LRL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR05LRR : native3View.lookup (527,2927,17,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2927,17,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-9518938776799475,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2927,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 8, 4, 5, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2938,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR07RLL : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,3537118876014220),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16998104958570491,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2938,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨64213887829323520,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨7843706208604416,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,2963,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨64213887829323520,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨7843706208604416,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2963,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (527,2963,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2963,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (527,2963,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2963,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,2963,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨64213887829323520,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨7843706208604416,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,2963,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨64213887829323520,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨7843706208604416,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2963,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2963,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR14LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2963,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR15LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)))

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR15RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2984,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B054
