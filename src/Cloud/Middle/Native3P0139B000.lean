import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0139B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR00LLL : native3View.lookup (139,353,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (139,353,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00LRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR00LRL : native3View.lookup (139,353,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 12, 1, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00RLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR00RLL : native3View.lookup (139,353,3,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,3,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00RLR : native3View.lookup (139,353,4,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,4,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR00RRL : native3View.lookup (139,353,5,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,5,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR00RRR : native3View.lookup (139,353,6,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,6,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (139,353,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR01LLL : native3View.lookup (139,353,7,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,7,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 12, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 12, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done .done)) .done))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR01RLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR01RLL : native3View.lookup (139,353,8,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,8,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR01RLR : native3View.lookup (139,353,9,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,353,9,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 3, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (139,353,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR02L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR02LL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 12, 1, 3, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) .done)))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR02LRL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR02LRL : native3View.lookup (139,354,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,354,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(198078657056796327,212227132560853208),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 12, 1, 3, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)))

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR02RL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1, 3]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]

def boxR02RRL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR02RRL : native3View.lookup (139,354,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,354,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR02RRR : native3View.lookup (139,354,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,354,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (139,354,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03LLR : native3View.lookup (139,372,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,372,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LRL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03LRR : native3View.lookup (139,372,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,372,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03RLL : native3View.lookup (139,372,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,372,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03RLR : native3View.lookup (139,372,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,372,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 11, 0, 2, 5, 6, 1, 3]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

theorem exactR03RRR : native3View.lookup (139,372,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,372,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (139,372,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04LLR : native3View.lookup (139,443,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,443,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04LRR : native3View.lookup (139,443,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,443,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04RLL : native3View.lookup (139,443,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,443,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04RLR : native3View.lookup (139,443,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,443,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR04RRR : native3View.lookup (139,443,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,443,4,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (139,443,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (139,598,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 5, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (139,598,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 3, 4, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (139,598,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 7, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (139,598,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 12, 1, 3, 4, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal (.cut 3 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (139,598,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LL : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (139,598,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(139,598,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 12, 1, 3, 7, 10, 11]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (139,598,5,0) = some boxR10 := by native_decide
end FifthStrict.CloudMiddle.Native3P0139B000
