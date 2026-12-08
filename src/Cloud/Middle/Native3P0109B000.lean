import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0109B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00L : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00LL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def boxR00LRL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR00LRR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00RL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done
def boxR00RR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def boxR00RRL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 7]⟩,.terminal⟩] .done
def boxR00RRR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]
def boxR01 : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR01L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR01LL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨21519037036415488,[5, 1, 7, 0]⟩,.terminal⟩,⟨⟨1904425157236480,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9670891904653312,[5, 1, 4, 0]⟩,.terminal⟩,⟨⟨38963239939622656,[5, 1, 6, 7, 0]⟩,.terminal⟩] .done
def boxR01LR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR01LRL : Box := [(0,18864634005409174),(56593902016227522,70742377520284402),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 7, 0]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨21519037036415488,[5, 1, 7, 0]⟩,.terminal⟩,⟨⟨1904425157236480,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9670891904653312,[5, 1, 4, 0]⟩,.terminal⟩,⟨⟨38963239939622656,[5, 1, 6, 7, 0]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(0,10878787173485113),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨21519037036415488,[5, 1, 7, 0]⟩,.terminal⟩,⟨⟨1904425157236480,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9670891904653312,[5, 1, 4, 0]⟩,.terminal⟩,⟨⟨38963239939622656,[5, 1, 6, 7, 0]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR02L : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR02LL : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨21519037036415488,[5, 1, 7, 0]⟩,.terminal⟩,⟨⟨1904425157236480,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9670891904653312,[5, 1, 4, 0]⟩,.terminal⟩,⟨⟨38963239939622656,[5, 1, 6, 7, 0]⟩,.terminal⟩] .done
def boxR02LR : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def boxR02LRL : Box := [(0,18864634005409174),(56593902016227522,70742377520284402),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 7, 0]⟩,.terminal⟩] .done
def boxR02LRR : Box := [(0,18864634005409174),(70742377520284402,84890853024341283),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(0,10878787173485113),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨21519037036415488,[5, 1, 7, 0]⟩,.terminal⟩,⟨⟨1904425157236480,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9670891904653312,[5, 1, 4, 0]⟩,.terminal⟩,⟨⟨38963239939622656,[5, 1, 6, 7, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,18864634005409174),(56593902016227522,84890853024341283),(0,28296951008113761),(10878787173485113,21757574346970226),(10763603109415485,12916323731298582),(10878787173485113,21757574346970226),(0,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨21519037036415488,[5, 1, 7, 0]⟩,.terminal⟩,⟨⟨1904425157236480,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨9670891904653312,[5, 1, 4, 0]⟩,.terminal⟩,⟨⟨38963239939622656,[5, 1, 6, 7, 0]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00RL,boxR00RL),(ruleR00RRL,boxR00RRL),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02LRR,boxR02LRR),(ruleR02R,boxR02R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((109,17,0,0),boxR00),((109,215,0,0),boxR01),((109,215,1,0),boxR02)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((109,17,0,0),boxR00RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 109 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 109 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 109 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 109 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem exactR00RRR : native3View.lookup (109,17,0,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(109,17,0,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (109,17,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (109,215,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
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
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (109,215,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
end FifthStrict.CloudMiddle.Native3P0109B000
