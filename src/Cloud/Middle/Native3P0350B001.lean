import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0350B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨35599225267827200,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36458368770100736,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,0) (.branch (0,3) .done .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-1359848396685640,-679924198342820),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (350,71,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR01LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR01LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (350,72,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,72,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (350,72,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,72,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR01LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (350,72,2,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,72,2,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (350,72,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR02LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (350,72,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,72,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(-679924198342820,0),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (350,72,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨14027608973301248,[2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43278392581948928,[8, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14751592482677760,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR03LRL : native3View.lookup (350,82,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,82,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (350,82,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,82,1,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨14027608973301248,[2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨43278392581948928,[8, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14751592482677760,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR03RRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (350,82,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,5895198126690366),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,6119317785085375),(3767261088295419,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,5895198126690366),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,6119317785085375),(3767261088295419,4305441243766194),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,5895198126690366),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,6119317785085375),(3767261088295419,4305441243766194),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨46384936111308032,[1, 6, 7, 0, 2, 3]⟩,.terminal⟩,⟨⟨25672657926619904,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (350,116,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(5895198126690366,7074237752028440),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,6119317785085375),(3767261088295419,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(5895198126690366,7074237752028440),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,6119317785085375),(3767261088295419,4305441243766194),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(5895198126690366,7074237752028440),(155633230544625685,162707468296654125),(0,7074237752028440),(5439393586742556,6119317785085375),(3767261088295419,4305441243766194),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨46384936111308032,[1, 6, 7, 0, 2, 3]⟩,.terminal⟩,⟨⟨25672657926619904,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (350,118,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(5895198126690366,7074237752028440),(155633230544625685,162707468296654125),(0,7074237752028440),(6119317785085375,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(5895198126690366,7074237752028440),(155633230544625685,162707468296654125),(0,7074237752028440),(6119317785085375,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(5895198126690366,7074237752028440),(155633230544625685,162707468296654125),(0,7074237752028440),(6119317785085375,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 7, 0]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (350,123,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR07L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def boxR07LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨65301186281597440,[11, 4, 12, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨6756407756330496,[4, 0, 2, 3, 1, 11]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (350,348,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨69755586872198912,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨2302007165729024,[0, 5, 1, 4, 7]⟩,.terminal⟩] (.branch (0,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (350,401,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,401,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (350,401,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (350,401,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨69755586872198912,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨2302007165729024,[0, 5, 1, 4, 7]⟩,.terminal⟩] (.branch (0,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(-1359848396685640,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (350,402,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,402,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (350,402,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (350,406,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (350,406,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,406,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (350,406,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,406,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (350,406,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (350,406,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,406,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(10611356628042660,14148475504056880),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (350,406,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR14LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(4305441243766194,6458161865649291)]

def boxR14LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(4305441243766194,6458161865649291)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def boxR14RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def boxR14RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (350,406,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (350,407,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(350,407,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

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

def boxR15R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (350,407,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0350B001
