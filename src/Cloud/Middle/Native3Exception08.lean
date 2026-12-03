import Dec03.DirectRoute
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3Exception08
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxWhole : Box := [(9432317002704587,14148475504056880),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-11558711371827934,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxWholeL : Box := [(9432317002704587,14148475504056880),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-11558711371827934,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxWholeLL : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11558711371827934,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxWholeLLL : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11558711371827934,-11218749272656524),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxWholeLLLL : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11558711371827934,-11218749272656524),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleWholeLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLLL : EfficientHigh.check ruleWholeLLLL boxWholeLLLL = true := by decide +kernel

theorem areaWholeLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLL boxWholeLLLL).symm.trans geometryWholeLLLL) hit

def boxWholeLLLR : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11558711371827934,-11218749272656524),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleWholeLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLLR : EfficientHigh.check ruleWholeLLLR boxWholeLLLR = true := by decide +kernel

theorem areaWholeLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLLR boxWholeLLLR).symm.trans geometryWholeLLLR) hit

theorem areaWholeLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLL 8 hit with left | right
  · exact areaWholeLLLL p w left
  · exact areaWholeLLLR p w right

def boxWholeLLR : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11218749272656524,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxWholeLLRL : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11218749272656524,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleWholeLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLRL : EfficientHigh.check ruleWholeLLRL boxWholeLLRL = true := by decide +kernel

theorem areaWholeLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRL boxWholeLLRL).symm.trans geometryWholeLLRL) hit

def boxWholeLLRR : Box := [(9432317002704587,14148475504056880),(139716195602561694,140600475321565249),(21222713256085320,28296951008113761),(-11218749272656524,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleWholeLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryWholeLLRR : EfficientHigh.check ruleWholeLLRR boxWholeLLRR = true := by decide +kernel

theorem areaWholeLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLLRR boxWholeLLRR).symm.trans geometryWholeLLRR) hit

theorem areaWholeLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLLR 8 hit with left | right
  · exact areaWholeLLRL p w left
  · exact areaWholeLLRR p w right

theorem areaWholeLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeLL 3 hit with left | right
  · exact areaWholeLLL p w left
  · exact areaWholeLLR p w right

def boxWholeLR : Box := [(9432317002704587,14148475504056880),(140600475321565249,141484755040568805),(21222713256085320,28296951008113761),(-11558711371827934,-10878787173485114),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleWholeLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryWholeLR : EfficientHigh.check ruleWholeLR boxWholeLR = true := by decide +kernel

theorem areaWholeLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeLR boxWholeLR).symm.trans geometryWholeLR) hit

theorem areaWholeL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWholeL 1 hit with left | right
  · exact areaWholeLL p w left
  · exact areaWholeLR p w right

def boxWholeR : Box := [(9432317002704587,14148475504056880),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-11558711371827934,-10878787173485114),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleWholeR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryWholeR : EfficientHigh.check ruleWholeR boxWholeR = true := by decide +kernel

theorem areaWholeR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWholeR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleWholeR boxWholeR).symm.trans geometryWholeR) hit

theorem areaWhole (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxWhole) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxWhole 4 hit with left | right
  · exact areaWholeL p w left
  · exact areaWholeR p w right

theorem source_Whole : native3View.lookup (268,2272,1,0) = some boxWhole := by native_decide

#print axioms areaWhole
end FifthStrict.CloudMiddle.Native3Exception08
