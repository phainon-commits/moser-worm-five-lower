import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B087
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,10105,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (382,10127,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10127,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,10127,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (2,1) .done .done) .done) .done))) .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR02RRL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (382,10127,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10127,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,10127,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,2719696793371278),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR03RRL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (382,10127,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10127,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(15069044353181679,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,10127,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (382,10127,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10127,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,10127,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨33016806111778816,[1, 6, 12, 0, 9, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31590065167485184,[0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7450722758663936,[8, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,15069044353181679),(0,1359848396685639),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (382,10127,4,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10127,4,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(15069044353181679,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,10127,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (382,10132,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (382,10132,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR06RRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (382,10132,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (382,10132,3,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,3,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,10132,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,10132,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (382,10132,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (382,10132,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,10132,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,10132,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (382,10132,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (382,10132,7,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,7,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (382,10132,8,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10132,8,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,10132,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,10132,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,10132,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (382,10134,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (382,10134,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (382,10134,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (382,10134,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,10134,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14RLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR14RLL : native3View.lookup (382,10134,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,10134,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15RLL : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (382,10134,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (382,10134,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,10134,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,10134,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B087
