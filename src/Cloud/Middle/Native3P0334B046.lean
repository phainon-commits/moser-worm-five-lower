import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(14148475504056880,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (334,1794,3,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1794,3,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(0,7074237752028440),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,1794,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (334,1794,7,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1794,7,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,1794,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LLL : Box := [(9432317002704587,14148475504056880),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨32201786492892160,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨10944178317275392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨19405501629751552,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9506127598008832,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(14148475504056880,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (334,1794,8,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1794,8,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,18864634005409174),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(0,1359848396685639),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,1794,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (334,1796,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (334,1796,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (334,1796,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (334,1796,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,1796,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (334,1796,4,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,4,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (334,1796,5,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,5,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RLR : native3View.lookup (334,1796,6,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,6,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (334,1796,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (334,1796,8,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,8,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,1796,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (334,1796,9,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,9,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (334,1796,10,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,10,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (334,1796,11,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,11,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (334,1796,12,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,12,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,1796,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (334,1796,13,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,13,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (334,1796,14,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,14,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (334,1796,15,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,15,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194),(-6799241983428197,-5439393586742557),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (334,1796,16,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1796,16,0),boxR06RRR,exactR06RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,1796,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,2719696793371278),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (334,1802,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (334,1802,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(2719696793371278,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(2719696793371278,5439393586742556),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LRL : native3View.lookup (334,1802,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (334,1802,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,2719696793371278),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RLL : native3View.lookup (334,1802,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (334,1802,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(2719696793371278,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(2719696793371278,5439393586742556),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RRL : native3View.lookup (334,1802,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR07RRR : native3View.lookup (334,1802,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,1802,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,2719696793371278),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (334,1802,8,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,8,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (334,1802,9,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,9,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (334,1802,10,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,10,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (334,1802,11,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,11,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,2719696793371278),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RLL : native3View.lookup (334,1802,12,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,12,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (334,1802,13,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,13,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(0,2152720621883097),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (334,1802,14,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,14,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (334,1802,15,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1802,15,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,1802,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (334,1804,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done))

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (334,1804,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (334,1804,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (334,1804,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,1804,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (334,1804,4,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,4,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (334,1804,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,5,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10RRL : native3View.lookup (334,1804,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR10RRR : native3View.lookup (334,1804,7,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,7,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,1804,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (334,1804,8,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,8,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (334,1804,9,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,9,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RLL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11RLL : native3View.lookup (334,1804,10,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,10,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,2152720621883097),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11RRL : native3View.lookup (334,1804,11,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,11,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨18916197687032064,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨7626695493460736,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12789525891544320,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15445469821952768,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14483578804951552,[0, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨2796126338986496,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,3) .done .done))

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,1804,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (334,1804,12,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,12,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,2152720621883097),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RRL : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (334,1804,13,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,13,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR12RRR : native3View.lookup (334,1804,14,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1804,14,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,1804,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(0,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (334,1806,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1806,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (334,1806,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1806,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,1806,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,1806,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(0,2152720621883097),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (334,1806,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1806,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (334,1806,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,1806,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,18864634005409174),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,1806,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B046
