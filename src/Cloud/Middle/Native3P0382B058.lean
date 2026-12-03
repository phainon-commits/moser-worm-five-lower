import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B058
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (382,7534,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (382,7534,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (382,7534,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00LRR : native3View.lookup (382,7534,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (382,7534,4,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,4,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (382,7534,5,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,5,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00RRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00RRL : native3View.lookup (382,7534,6,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,6,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (382,7534,7,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7534,7,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,7534,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,7534,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,7550,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR03RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR03RRL : native3View.lookup (382,7553,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7553,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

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

theorem source_R03 : hybridView.lookup (382,7553,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04LRL : native3View.lookup (382,7553,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7553,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04LRR : native3View.lookup (382,7553,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7553,2,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done .done)))) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04RRL : native3View.lookup (382,7553,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7553,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04RRR : native3View.lookup (382,7553,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7553,4,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (382,7553,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,7553,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06LRL : native3View.lookup (382,7554,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7554,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06RRL : native3View.lookup (382,7554,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7554,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06RRR : native3View.lookup (382,7554,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7554,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,7554,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR07LLL : native3View.lookup (382,7554,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7554,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,7554,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR08LRL : native3View.lookup (382,7564,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7564,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,7564,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR09LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR09LRL : native3View.lookup (382,7564,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7564,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,7564,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR10LLL : native3View.lookup (382,7564,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7564,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,7564,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR11RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (382,7578,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7578,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (382,7578,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7578,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,7578,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (382,7578,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7578,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done))

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (382,7578,3,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7578,3,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (382,7578,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7578,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,7578,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,7578,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,7578,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR15LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR15LRL : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR15LRL : native3View.lookup (382,7581,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,7581,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B058
