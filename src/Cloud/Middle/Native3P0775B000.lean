import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0775B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def boxR00L : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR01L : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR01LL : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01LLL : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def boxR01LLR : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01LR : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR01LRL : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR01LRR : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01R : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)
def boxR02 : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def boxR02L : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done
def boxR02R : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR03L : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LL : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR03LLL : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 7, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03LLR : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03LR : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LRL : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR03LRR : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03R : Box := [(0,4716158501352293),(449214097253805957,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def boxR04 : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR04L : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR04LL : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)
def boxR04LR : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done
def boxR05 : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05L : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LL : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 7, 8]⟩,.terminal⟩] .done
def boxR05LR : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LRL : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]
def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 7, 8]⟩,.terminal⟩] .done
def boxR05LRR : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8]⟩,.terminal⟩] .done
def boxR05R : Box := [(4716158501352293,9432317002704587),(449214097253805957,452751216129820178),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8]⟩,.terminal⟩] (.branch (2,1) .done .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLR,boxR01LLR),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03LLL,boxR03LLL),(ruleR03LLR,boxR03LLR),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LRL,boxR05LRL),(ruleR05LRR,boxR05LRR),(ruleR05R,boxR05R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((775,43,0,0),boxR00),((775,43,1,0),boxR01),((775,48,0,0),boxR02),((775,48,1,0),boxR03),((775,49,0,0),boxR04),((775,79,0,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((775,43,0,0),boxR01LLL),((775,43,1,0),boxR01LRL),((775,48,0,0),boxR03LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 775 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 775 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 775 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 775 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (775,43,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem exactR01LLL : native3View.lookup (775,43,0,0) = some boxR01LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(775,43,0,0),boxR01LLL,exactR01LLL,hit⟩
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem exactR01LRL : native3View.lookup (775,43,1,0) = some boxR01LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(775,43,1,0),boxR01LRL,exactR01LRL,hit⟩
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (775,43,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (775,48,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem exactR03LRL : native3View.lookup (775,48,0,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(775,48,0,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (775,48,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (775,49,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)
theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (775,79,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0775B000
