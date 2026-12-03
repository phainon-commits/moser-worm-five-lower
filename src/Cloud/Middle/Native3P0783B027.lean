import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 7, 8, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (783,2235,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2235,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (783,2235,7,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2235,7,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,2235,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 7, 8, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 6, 1, 11, 7, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,2235,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 7, 8, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 7, 8, 4, 12, 9]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,2235,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03LLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03LLL : native3View.lookup (783,2235,8,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2235,8,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03RLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLL : native3View.lookup (783,2235,9,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2235,9,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,2235,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,2235,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17287722202628864,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,2235,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 7, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (783,2236,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2236,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,2236,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,2236,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (0,0) .done .done))

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (783,2236,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2236,1,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,2236,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (783,2236,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2236,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,2236,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10RRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR10RRL : native3View.lookup (783,2236,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2236,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,2236,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨27595838772789248,[6, 1, 7, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12882915616738816,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨31578839648399872,[0, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11RRL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR11RRL : native3View.lookup (783,2236,4,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2236,4,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,2236,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 7, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (783,2237,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2237,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (783,2237,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2237,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (783,2237,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2237,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,2237,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 7, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (783,2237,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2237,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 7, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,2237,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 7, 8, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14RLL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (783,2237,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2237,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (783,2237,5,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2237,5,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,2237,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 7, 8, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 6, 1, 11, 7, 8]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨54769871835299072,[6, 1, 7, 8, 0]⟩,.terminal⟩,⟨⟨17287722202628864,[6, 1, 8, 0]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,2237,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B027
