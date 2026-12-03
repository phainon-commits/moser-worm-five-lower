import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR00LLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (366,26,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,26,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,26,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR01LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR01LLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (366,26,3,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,26,3,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,26,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR02LRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR02LRR : native3View.lookup (366,27,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,27,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,27,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR03LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR03LLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (366,27,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,27,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,27,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR04LLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (366,27,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,27,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,27,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR05L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (366,27,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,27,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,27,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 3 5 true (.side 9 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,33,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (366,33,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,33,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,33,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨38867487623797760,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2664508126382080,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨30525598287748096,[9, 3, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,49,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR09L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR09LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR09LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (366,52,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,52,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) (.branch (1,0) (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (0,3) .done .done)))) .done) .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,52,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR10L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR10LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR10LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (366,52,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,52,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR10RL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def boxR10RLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,52,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

theorem exactR11LLL : native3View.lookup (366,55,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,55,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,55,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done)) .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,55,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,17221764975064777),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR13L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR13LLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

theorem exactR13LLL : native3View.lookup (366,56,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,56,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def boxR13RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(12916323731298582,17221764975064777),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,56,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR14LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR14LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (366,88,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,88,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨40400745255711744,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨29494944993916672,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨2161903788299520,[9, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,88,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR15LL : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨40400745255711744,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨29494944993916672,[9, 3, 1, 4, 12]⟩,.terminal⟩,⟨⟨2161903788299520,[9, 1, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(14148475504056880,21222713256085320),(1359848396685639,2719696793371278),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,88,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B000
