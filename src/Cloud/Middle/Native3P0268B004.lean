import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0268B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def boxR00RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (268,1904,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1904,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨41082047930159616,[2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12526903919463936,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨2391164315616000,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨13019568513156864,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3037909359531520,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR00RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (268,1904,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1904,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨41082047930159616,[2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12526903919463936,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨2391164315616000,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨13019568513156864,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3037909359531520,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (268,1904,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,0),(-2152720621883098,0)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (268,1904,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

theorem exactR02LLL : native3View.lookup (268,1904,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1904,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨41082047930159616,[2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12526903919463936,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨2391164315616000,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨13019568513156864,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3037909359531520,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR02LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR02LRL : native3View.lookup (268,1904,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1904,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨41082047930159616,[2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12526903919463936,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨2391164315616000,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨13019568513156864,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3037909359531520,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (268,1904,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03LLL : native3View.lookup (268,1904,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1904,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨41082047930159616,[2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12526903919463936,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨2391164315616000,[2, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨13019568513156864,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3037909359531520,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 9, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (268,1904,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(0,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

theorem exactR04RLL : native3View.lookup (268,1917,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1917,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨41231492758134528,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18177603291545088,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659598200754688,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9988899787493632,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR04RRL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (268,1917,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1917,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨41231492758134528,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18177603291545088,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659598200754688,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9988899787493632,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (268,1917,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(0,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (268,1917,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,28296951008113761),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR06LL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def boxR06LLL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (268,1917,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1917,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨41231492758134528,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18177603291545088,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659598200754688,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9988899787493632,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR06LRL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (268,1917,3,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1917,3,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨41231492758134528,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18177603291545088,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659598200754688,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9988899787493632,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (268,1917,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,28296951008113761),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def boxR07LL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LLL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR07LLL : native3View.lookup (268,1917,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1917,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨41231492758134528,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18177603291545088,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659598200754688,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9988899787493632,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LRL : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (268,1917,5,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1917,5,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨41231492758134528,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18177603291545088,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659598200754688,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9988899787493632,[2, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,18864634005409174),(130873398412526144,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(4305441243766194,5381801554707742),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (268,1917,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨41318867759803136,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4030231615063808,[10, 1, 4, 7, 0, 9]⟩,.terminal⟩,⟨⟨870839462487552,[9, 8, 1, 4]⟩,.terminal⟩,⟨⟨7182015034437888,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨18655640166135552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨41318867759803136,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4030231615063808,[10, 1, 4, 7, 0, 9]⟩,.terminal⟩,⟨⟨870839462487552,[9, 8, 1, 4]⟩,.terminal⟩,⟨⟨7182015034437888,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨18655640166135552,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-19037877553598949,-16318180760227671),(6458161865649291,7534522176590839),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(12379916066049770,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,7534522176590839),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨41318867759803136,[9, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨4030231615063808,[10, 1, 4, 7, 0, 9]⟩,.terminal⟩,⟨⟨870839462487552,[9, 8, 1, 4]⟩,.terminal⟩,⟨⟨7182015034437888,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨18655640166135552,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (268,1933,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR09L : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR09LL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def boxR09LLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (268,1940,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1940,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR09RL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def boxR09RLL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (268,1940,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1940,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (268,1940,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR10LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def boxR10LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (268,1941,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1941,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (268,1941,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1941,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR10LRL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (268,1941,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1941,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

theorem exactR10LRR : native3View.lookup (268,1941,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1941,3,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549)]

def boxR10RL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def boxR10RLL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-20397725950284588),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(-1614540466412324,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (268,1941,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1941,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(6458161865649291,7534522176590839),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (268,1941,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨56429720912732160,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6821744848113408,[9, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨6619792456991488,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨2186335820090880,[9, 5, 1, 4, 7]⟩,.terminal⟩] (.branch (1,3) (.branch (0,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done) .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨56429720912732160,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6821744848113408,[9, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨6619792456991488,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨2186335820090880,[9, 5, 1, 4, 7]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR11RRL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR11RRL : native3View.lookup (268,1961,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,1961,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(14148475504056880,15917034942063990),(-21757574346970227,-19037877553598949),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨56429720912732160,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6821744848113408,[9, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨6619792456991488,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨2186335820090880,[9, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (268,1961,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (268,2009,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (268,2009,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (268,2009,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195)]

theorem exactR13LLR : native3View.lookup (268,2009,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR13LRR : native3View.lookup (268,2009,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,3,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195)]

theorem exactR13RLR : native3View.lookup (268,2009,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR13RRR : native3View.lookup (268,2009,5,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,5,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (268,2009,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

theorem exactR14LLR : native3View.lookup (268,2009,6,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,6,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR14LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR14LRR : native3View.lookup (268,2009,7,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,7,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

theorem exactR14RLR : native3View.lookup (268,2009,8,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,8,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def boxR14RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR14RRR : native3View.lookup (268,2009,9,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2009,9,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (268,2009,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR15L : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR15RL : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR15RLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

theorem exactR15RLL : native3View.lookup (268,2013,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2013,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR15RLR : native3View.lookup (268,2013,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2013,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR15RRL : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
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

theorem source_R15 : hybridView.lookup (268,2013,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0268B004
