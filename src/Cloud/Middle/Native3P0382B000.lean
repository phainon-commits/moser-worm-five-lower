import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (382,45,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,45,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(0,1359848396685639),(3229080932824645,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨23966037423733504,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨48091556614194432,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR00RLL : native3View.lookup (382,45,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,45,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨23966037423733504,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨48091556614194432,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,45,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR01LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def boxR01LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (382,54,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,54,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (382,54,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,54,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,54,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(0,4305441243766194)]

def boxR02LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(0,679924198342819),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,54,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR03LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR03LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (382,58,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,58,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (382,58,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,58,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR03LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (382,58,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,58,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,58,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR04LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (382,58,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,58,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,58,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (382,73,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,73,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done) .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,73,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR06L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (1,0) (.branch (0,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done) .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,73,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR07LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR07LLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (382,73,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,73,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR07RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,73,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done .done)) .done) .done) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(3229080932824645,3767261088295419),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,73,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (382,74,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,74,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨18022896943488512,[3, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨5813694705227264,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20871179154121216,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨27349823235090944,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (382,74,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,74,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨18022896943488512,[3, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨5813694705227264,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20871179154121216,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨27349823235090944,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09RLL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (382,74,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,74,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨18022896943488512,[3, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨5813694705227264,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20871179154121216,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨27349823235090944,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR09RRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (382,74,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,74,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨18022896943488512,[3, 1, 6, 4, 7, 0, 8]⟩,.terminal⟩,⟨⟨5813694705227264,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨20871179154121216,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨27349823235090944,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,74,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR10LRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (382,75,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,75,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(7074237752028440,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(2719696793371278,4079545190056917),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,75,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (382,85,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,85,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR11LLR : native3View.lookup (382,85,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,85,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨48405015234237696,[8, 3, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨19364887075449344,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨4287691728240896,[8, 3, 1, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR11RLL : native3View.lookup (382,85,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,85,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR11RLR : native3View.lookup (382,85,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,85,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(3229080932824645,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨48405015234237696,[8, 3, 1, 6, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨19364887075449344,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨4287691728240896,[8, 3, 1, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,85,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR12LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR12LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (382,92,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,92,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR12RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,92,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR13LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR13LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (382,92,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,92,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (382,92,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,92,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(4759469388399736,5439393586742556),(3767261088295419,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,92,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14LLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (382,117,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,117,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (382,117,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,117,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨36756198113099776,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7682151584568064,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨4696627136138752,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨22922617204121344,[4, 0, 2, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR14RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14RLL : native3View.lookup (382,117,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,117,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(3229080932824645,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨36756198113099776,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨7682151584568064,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨4696627136138752,[2, 3, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨22922617204121344,[4, 0, 2, 5, 3, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,117,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR15LL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def boxR15LLL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (382,123,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,123,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR15RLL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (382,123,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,123,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 3 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,123,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B000
